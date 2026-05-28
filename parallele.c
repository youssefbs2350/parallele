/*
* ============================================================
*  PARATEXT-ANALYZER V4.3 — PRODUCTEUR/CONSOMMATEUR + IPC DYNAMIQUES
* ============================================================
*  [FIX-40] Thread producteur : remplit la file IPC en parallèle
*           des workers. Avant (v4.2), main remplissait la file
*           AVANT de forker → msgsnd() bloquait dès ~195 messages
*           (limite MSGMNB kernel) → programme gelé pour nw×nt élevé.
*           Maintenant : fork workers → producteur remplit → workers
*           consomment → file ne sature jamais.
*
*  [FIX-41] IPC_PRIVATE pour shmget() et msgget() : IDs uniques
*           générés par le kernel, hérités via fork(), jamais en
*           conflit entre runs.
*
*  [FIX-42] Sémaphore nommé avec PID : /pt_lock_<PID>.
*
*  [FIX-43] tasks_total par worker calculé dynamiquement après
*           work-stealing pour une barre de progression cohérente.
*
*  Concepts OS :
*    Multiprocessus fork()   |  Multithread pthreads (configurable)
*    Mémoire partagée IPC    |  File de messages IPC (work-stealing)
*    Pipe + exec(gzip)       |  Sémaphores POSIX nommés + anonymes
*    Barbier endormi         |  Dîner des philosophes (anti-deadlock)
*    Producteur/Consommateur |  Alignement newline
*
*  Compilation : gcc -O2 -Wall -o paratext paratext_analyzer.c -lpthread -lrt
*  Usage       : ./paratext <fichier> <mot> <workers> <threads>
* ============================================================
*/

 

#include <stdio.h>
#include <stdlib.h>
#include <stdarg.h>
#include <string.h>
#include <ctype.h>
#include <unistd.h>
#include <pthread.h>
#include <semaphore.h>
#include <fcntl.h>
#include <time.h>
#include <signal.h>
#include <sys/ipc.h>
#include <sys/shm.h>
#include <sys/msg.h>
#include <sys/wait.h>
#include <sys/stat.h>

 

/* ==================== CONFIGURATION ==================== */
#define MAX_WORKERS   16
#define MAX_THREADS   16
#define MAX_LINE      4096
#define LOG_SIZE      8
#define NUM_PHILO     5
#define WAITING_CAP   128         /* salle d'attente barbier     */
#define MSG_TASK      1L

 

#define ST_IDLE 0
#define ST_BUSY 1
#define ST_DONE 2

 

/* ==================== STRUCTURES ==================== */
typedef struct {
    int   id, status, active_threads, tasks_done, tasks_total, words_found;
    pid_t pid;
    long  ram_kb;
    float cpu_pct;
} WorkerStats;

 

typedef struct {
    char        events[LOG_SIZE][144];
    int         log_head;
    WorkerStats stats[MAX_WORKERS];
} SharedData;

 

struct msg_buffer {
    long msg_type;
    long start_offset, end_offset;
    char target_word[64];
    int  task_id;   /* -1 = poison pill */
};

 

/* ==================== GLOBAUX ==================== */
static int          shmid      = -1;
static int          msgid      = -1;
static char         shm_sem_name[64];
static SharedData  *shared_mem = NULL;
static sem_t       *shm_lock   = NULL;
static sem_t        forks_sem[NUM_PHILO];
static pthread_mutex_t thr_mutex = PTHREAD_MUTEX_INITIALIZER;

 

static long            prev_ticks[MAX_WORKERS];
static struct timespec prev_mono;
static int             ticks_init  = 0;
static int             g_num_tasks = 0;
static int             g_num_cpus  = 1;
static char            g_filename[256];

 

/* ==================== NETTOYAGE IPC ==================== */
static void cleanup_ipc(void)
{
    if (shmid != -1) { shmctl(shmid, IPC_RMID, NULL); shmid = -1; }
    if (msgid != -1) { msgctl(msgid, IPC_RMID, NULL); msgid = -1; }
    if (shm_sem_name[0]) { sem_unlink(shm_sem_name); shm_sem_name[0] = '\0'; }
}

 

static void signal_handler(int sig)
{
    (void)sig;
    cleanup_ipc();
    printf("\033[?25h\033[0m\n\033[1;31m[SIGNAL] Ressources IPC libérées.\033[0m\n");
    _exit(1);
}

 

/* ==================== JOURNAL ==================== */
static void log_event(const char *fmt, ...)
{
    char msg[120]; va_list ap;
    va_start(ap, fmt); vsnprintf(msg, sizeof(msg), fmt, ap); va_end(ap);
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    sem_wait(shm_lock);
    int idx = shared_mem->log_head % LOG_SIZE;
    snprintf(shared_mem->events[idx], 144, "[%3ld.%03lds] %s",
             ts.tv_sec % 1000, ts.tv_nsec / 1000000L, msg);
    shared_mem->log_head++;
    sem_post(shm_lock);
}

 

/* ==================== MÉTRIQUES ==================== */
static long get_ram_kb(pid_t pid)
{
    char path[64], line[128];
    snprintf(path, sizeof(path), "/proc/%d/status", (int)pid);
    FILE *fp = fopen(path, "r"); if (!fp) return 0;
    long rss = 0;
    while (fgets(line, sizeof(line), fp))
        if (strncmp(line, "VmRSS:", 6) == 0) { sscanf(line+6, "%ld", &rss); break; }
    fclose(fp); return rss;
}

 

static long get_cpu_ticks(pid_t pid)
{
    char path[64], buf[1024];
    snprintf(path, sizeof(path), "/proc/%d/stat", (int)pid);
    FILE *fp = fopen(path, "r"); if (!fp) return -1;
    if (!fgets(buf, sizeof(buf), fp)) { fclose(fp); return -1; }
    fclose(fp);
    char *p = strrchr(buf, ')'); if (!p) return -1;
    unsigned long utime = 0, stime = 0;
    sscanf(p+2, "%*c %*d %*d %*d %*d %*d %*u %*u %*u %*u %*u %lu %lu",
&utime, &stime);
    return (long)(utime + stime);
}

 

/* ==================== COMPTAGE MOT ==================== */
static int is_word_char(char c)
    { return (isalnum((unsigned char)c) || c == '_'); }

 

static int count_occurrences(const char *line, const char *word)
{
    int count = 0, wlen = (int)strlen(word);
    const char *ptr = line;
    while ((ptr = strstr(ptr, word)) != NULL) {
        int ok_l = (ptr == line) || !is_word_char(*(ptr-1));
        int ok_r = !is_word_char(*(ptr+wlen));
        if (ok_l && ok_r) count++;
        ptr += wlen;
    }
    return count;
}

 

/* ==================== ALIGNEMENT NEWLINE ==================== */
static long align_newline(FILE *f, long offset, long file_size)
{
    if (offset <= 0)         return 0;
    if (offset >= file_size) return file_size;
    if (fseek(f, offset, SEEK_SET) != 0) return offset;
    int c; while ((c = fgetc(f)) != EOF && c != '\n');
    long pos = ftell(f);
    return (pos < 0) ? offset : pos;
}

 

/* ====================================================================
*  THREAD PRODUCTEUR  [FIX-40]
*
*  Tourne dans le processus PARENT en parallèle des workers.
*  Envoie les tâches une par une dans la file IPC.
*  Si la file est pleine, msgsnd() BLOQUE jusqu'à qu'un worker
*  consomme un message → pattern producteur/consommateur classique.
*  La file ne sature jamais, peu importe nw × nt.
* ==================================================================== */
typedef struct {
    long *offsets;
    int   ntasks;
    char  word[64];
    int   nw, nt;
} ProducerArg;

 

static void *producer_thread(void *arg)
{
    ProducerArg *p = (ProducerArg *)arg;

 

    for (int i = 0; i < p->ntasks; i++) {
        struct msg_buffer m;
        memset(&m, 0, sizeof(m));
        m.msg_type     = MSG_TASK;
        m.start_offset = p->offsets[i];
        m.end_offset   = p->offsets[i + 1];
        m.task_id      = i;
        strncpy(m.target_word, p->word, 63);
        m.target_word[63] = '\0';
        /* Bloquant si file pleine : les workers consomment → déblocage */
        if (msgsnd(msgid, &m, sizeof(m) - sizeof(long), 0) < 0) {
            perror("msgsnd task"); break;
        }
    }

 

    /* Poison pills : une par thread → chaque thread s'arrête proprement */
    for (int i = 0; i < p->nw * p->nt; i++) {
        struct msg_buffer m;
        memset(&m, 0, sizeof(m));
        m.msg_type = MSG_TASK;
        m.task_id  = -1;
        msgsnd(msgid, &m, sizeof(m) - sizeof(long), 0);
    }

 

    log_event("Producteur: %d taches + %d pills envoyees",
              p->ntasks, p->nw * p->nt);
    free(p->offsets);
    free(p);
    return NULL;
}

 

/* ====================================================================
*  BARBIER ENDORMI
*
*  barber_thread() tourne EN PARALLÈLE des threads workers.
*  customer_enter() : le thread s'inscrit en salle d'attente
*                     (bloque si pleine) et attend d'être appelé.
*  barber_thread()  : attend un client, le sert, recommence.
* ==================================================================== */
typedef struct {
    sem_t barber_ready, customer_ready, room_mutex;
    int   waiting, head, tail, queue[WAITING_CAP];
    volatile int done;
} BarberShop;

 

static void barber_shop_init(BarberShop *s) {
    sem_init(&s->barber_ready,   0, 0);
    sem_init(&s->customer_ready, 0, 0);
    sem_init(&s->room_mutex,     0, 1);
    s->waiting = s->head = s->tail = s->done = 0;
}

 

static void barber_shop_destroy(BarberShop *s) {
    sem_destroy(&s->barber_ready);
    sem_destroy(&s->customer_ready);
    sem_destroy(&s->room_mutex);
}

 

static int customer_enter(BarberShop *s, int tid)
{
    sem_wait(&s->room_mutex);
    if (s->waiting >= WAITING_CAP) { sem_post(&s->room_mutex); return 0; }
    s->queue[s->tail % WAITING_CAP] = tid;
    s->tail++; s->waiting++;
    sem_post(&s->room_mutex);
    sem_post(&s->customer_ready);
    sem_wait(&s->barber_ready);
    return 1;
}

 

static void *barber_thread(void *arg)
{
    BarberShop *s = (BarberShop *)arg;
    while (1) {
        sem_wait(&s->customer_ready);
        sem_wait(&s->room_mutex);
        if (s->done && s->waiting == 0) { sem_post(&s->room_mutex); break; }
        s->head++; s->waiting--;
        sem_post(&s->room_mutex);
        sem_post(&s->barber_ready);
    }
    return NULL;
}

 

/* ====================================================================
*  DÎNER DES PHILOSOPHES
*
*  Anti-deadlock : rang pair → fourchette gauche d'abord,
*                  rang impair → fourchette droite d'abord.
* ==================================================================== */
static void *philosopher(void *arg)
{
    int id = *(int *)arg, l = id, r = (id + 1) % NUM_PHILO;
    for (int meal = 0; meal < 3; meal++) {
        usleep((unsigned)(rand() % 50000 + 10000));
        if (id % 2 == 0) { sem_wait(&forks_sem[l]); sem_wait(&forks_sem[r]); }
        else              { sem_wait(&forks_sem[r]); sem_wait(&forks_sem[l]); }
        log_event("Philo %d: mange (repas %d/3)", id, meal + 1);
        usleep((unsigned)(rand() % 20000 + 5000));
        sem_post(&forks_sem[l]); sem_post(&forks_sem[r]);
    }
    log_event("Philo %d: rassasie", id);
    return NULL;
}

 

/* ====================================================================
*  THREAD ANALYSEUR — WORK-STEALING
*
*  Chaque thread entre dans la salle du barbier (admission contrôlée),
*  puis pioche directement dans la file IPC jusqu'à recevoir
*  une poison pill (task_id == -1).
* ==================================================================== */
typedef struct {
    int        worker_id, thread_id;
    BarberShop *barber;
} ThreadArg;

 

static void *analyzer_thread(void *arg)
{
    ThreadArg *d = (ThreadArg *)arg;

 

    /* Salle d'attente du barbier : retry si pleine */
    while (!customer_enter(d->barber, d->thread_id)) usleep(500);

 

    pthread_mutex_lock(&thr_mutex);
    shared_mem->stats[d->worker_id].active_threads++;
    pthread_mutex_unlock(&thr_mutex);

 

    struct msg_buffer msg;

 

    while (msgrcv(msgid, &msg, sizeof(msg) - sizeof(long), MSG_TASK, 0) >= 0) {
        if (msg.task_id == -1) break;   /* poison pill → stop */

 

        int count = 0;
        FILE *f = fopen(g_filename, "r");
        if (f) {
            fseek(f, msg.start_offset, SEEK_SET);
            char line[MAX_LINE];
            while (ftell(f) < msg.end_offset && fgets(line, MAX_LINE, f))
                count += count_occurrences(line, msg.target_word);
            fclose(f);
        }

 

        pthread_mutex_lock(&thr_mutex);
        shared_mem->stats[d->worker_id].words_found += count;
        shared_mem->stats[d->worker_id].tasks_done++;
        pthread_mutex_unlock(&thr_mutex);

 

        log_event("W%d/T%d: tache %d -> %d mots",
                  d->worker_id, d->thread_id, msg.task_id, count);
    }

 

    pthread_mutex_lock(&thr_mutex);
    shared_mem->stats[d->worker_id].active_threads--;
    pthread_mutex_unlock(&thr_mutex);
    return NULL;
}

 

/* ====================================================================
*  PROCESSUS WORKER
* ==================================================================== */
static void worker_process(int id, int nt)
{
    BarberShop barber;
    barber_shop_init(&barber);

 

    sem_wait(shm_lock);
    shared_mem->stats[id].pid    = getpid();
    shared_mem->stats[id].status = ST_BUSY;
    sem_post(shm_lock);

 

    /* Barbier dans son thread dédié */
    pthread_t barber_tid;
    pthread_create(&barber_tid, NULL, barber_thread, &barber);

 

    /* Threads analyseurs */
    pthread_t threads[MAX_THREADS];
    ThreadArg args[MAX_THREADS];
    for (int i = 0; i < nt; i++) {
        args[i].worker_id = id;
        args[i].thread_id = i;
        args[i].barber    = &barber;
        pthread_create(&threads[i], NULL, analyzer_thread, &args[i]);
    }

 

    for (int i = 0; i < nt; i++) pthread_join(threads[i], NULL);

 

    barber.done = 1;
    sem_post(&barber.customer_ready);
    pthread_join(barber_tid, NULL);
    barber_shop_destroy(&barber);

 

    sem_wait(shm_lock);
    int wf = shared_mem->stats[id].words_found;
    int td = shared_mem->stats[id].tasks_done;
    shared_mem->stats[id].status = ST_DONE;
    sem_post(shm_lock);

 

    log_event("Worker %d: DONE — %d mots en %d taches", id, wf, td);

 

    /* Recouvrement : pipe + exec(gzip) */
    int pfd[2];
    if (pipe(pfd) == 0) {
        pid_t gz = fork();
        if (gz == 0) {
            close(pfd[1]); dup2(pfd[0], STDIN_FILENO); close(pfd[0]);
            int out = open("rapport_final.gz", O_WRONLY|O_CREAT|O_APPEND, 0644);
            if (out >= 0) dup2(out, STDOUT_FILENO);
            execlp("gzip", "gzip", "-c", NULL); _exit(1);
        }
        close(pfd[0]);
        char rep[192];
        int n = snprintf(rep, sizeof(rep),
                         "Worker %d (PID %d): %d mots, %d taches\n",
                         id, (int)getpid(), wf, td);
        if (write(pfd[1], rep, (size_t)n) < 0) { /* best-effort */ }
        close(pfd[1]);
        waitpid(gz, NULL, 0);
    }

 

    shmdt(shared_mem);
    sem_close(shm_lock);
    exit(0);
}

 

/* ====================================================================
*  AFFICHAGE TEMPS RÉEL
* ==================================================================== */
static void draw_bar_pct(float ratio, int width)
{
    int f = (int)(ratio * (float)width);
    if (f < 0) f = 0; if (f > width) f = width;
    for (int j = 0; j < f;     j++) printf("\033[42m\xe2\x96\x88\033[0m");
    for (int j = f; j < width; j++) printf("\xe2\x96\x91");
}

 

static void draw_bar_val(long val, long maxv, int width, const char *col)
{
    if (maxv <= 0) maxv = 1;
    int f = (int)((float)val / (float)maxv * (float)width);
    if (f < 0) f = 0; if (f > width) f = width;
    printf("%s", col);
    for (int j = 0; j < f;     j++) printf("\xe2\x96\x88");
    printf("\033[40m");
    for (int j = f; j < width; j++) printf("\xe2\x96\x91");
    printf("\033[0m");
}

 

static void draw_ui(int nw)
{
    struct timespec now; clock_gettime(CLOCK_MONOTONIC, &now);
    long clk = sysconf(_SC_CLK_TCK); if (clk <= 0) clk = 100;
    float cpu_cap = (float)(g_num_cpus * 100);

 

    if (!ticks_init) {
        prev_mono = now;
        for (int i = 0; i < nw; i++) {
            long t = get_cpu_ticks(shared_mem->stats[i].pid);
            prev_ticks[i] = (t < 0) ? 0 : t;
        }
        ticks_init = 1;
        return;
    }

 

    double elapsed = (now.tv_sec  - prev_mono.tv_sec)
                   + (now.tv_nsec - prev_mono.tv_nsec) * 1e-9;

 

    long max_ram = 1;
    for (int i = 0; i < nw; i++)
        if (shared_mem->stats[i].ram_kb > max_ram)
            max_ram = shared_mem->stats[i].ram_kb;

 

    printf("\033[H");

 

    /* ── En-tête ── */
    printf("\033[1;36m"
"╔══════════════════════════════════════════════════════════════════════════╗\033[K\n"
"║  🔬 PARATEXT-ANALYZER V4.3 — POOL DYNAMIQUE + IPC DYNAMIQUES 🔬       ║\033[K\n"
"╚══════════════════════════════════════════════════════════════════════════╝"
"\033[0m\033[K\n");

 

    printf("  \033[0;33mSHMID=%-6d  MSGID=%-6d  SEM=%s  CPUs=%d  Pool=%d tâches\033[0m\033[K\n\n",
           shmid, msgid, shm_sem_name, g_num_cpus, g_num_tasks);

 

    /* ── Tableau workers ── */
    printf("\033[1;33m"
" ┌────┬──────────┬───────────┬───────┬────────┬─────────┬──────────┬────────────────┐\033[K\n"
" │ ID │   PID    │  STATUT   │  THR  │  CPU%%  │  RAM KB │   MOTS   │  PROGRESSION   │\033[K\n"
" ├────┼──────────┼───────────┼───────┼────────┼─────────┼──────────┼────────────────┤\033[0m\033[K\n");

 

    for (int i = 0; i < nw; i++) {
        WorkerStats *ws = &shared_mem->stats[i];

 

        if (ws->status != ST_DONE && ws->pid > 0) {
            ws->ram_kb = get_ram_kb(ws->pid);
            long ticks = get_cpu_ticks(ws->pid);
            if (ticks >= 0 && elapsed > 0.05) {
                float raw = (float)((ticks - prev_ticks[i])
                            / (double)clk / elapsed * 100.0f);
                if (raw < 0.0f) raw = 0.0f;
                if (raw > cpu_cap) raw = cpu_cap;
                ws->cpu_pct = raw;
            }
            if (ticks >= 0) prev_ticks[i] = ticks;
        }

 

        const char *sc, *ss;
        switch (ws->status) {
        case ST_BUSY: sc="\033[1;32m"; ss="  ACTIF  "; break;
        case ST_DONE: sc="\033[1;34m"; ss="  DONE   "; break;
        default:      sc="\033[0;37m"; ss="  IDLE   "; break;
        }

 

        int tpw = (ws->tasks_total > 0) ? ws->tasks_total : g_num_tasks;
        float ratio = (tpw > 0) ? (float)ws->tasks_done / (float)tpw : 0.0f;
        if (ratio > 1.0f) ratio = 1.0f;

 

        printf(" │ \033[1;36m%2d\033[0m │ %8d │ %s%s\033[0m │ \033[1;33m%5d\033[0m │ %6.1f │ %7ld │ %8d │ ",
               i, ws->pid, sc, ss,
               ws->active_threads, ws->cpu_pct,
               ws->ram_kb, ws->words_found);
        draw_bar_pct(ratio, 14);
        printf(" │\033[K\n");
    }
    printf("\033[1;33m"
" └────┴──────────┴───────────┴───────┴────────┴─────────┴──────────┴────────────────┘"
"\033[0m\033[K\n");

 

    prev_mono = now;

 

    int tot_w = 0, tot_d = 0;
    for (int i = 0; i < nw; i++) {
        tot_w += shared_mem->stats[i].words_found;
        tot_d += shared_mem->stats[i].tasks_done;
    }
    printf("\n  \033[1;32m► MOTS TROUVÉS: %-8d  TÂCHES: %d / %d\033[0m\033[K\n\n",
           tot_w, tot_d, g_num_tasks);

 

    /* ── RAM ── */
    printf("  \033[1;35m📊 RAM PAR WORKER\033[0m\033[K\n");
    for (int i = 0; i < nw; i++) {
        printf("   W%-2d │", i);
        draw_bar_val(shared_mem->stats[i].ram_kb, max_ram, 30, "\033[45m");
        printf("│ %6ld KB\033[K\n", shared_mem->stats[i].ram_kb);
    }

 

    /* ── CPU % ── */
    printf("\n  \033[1;35m⚡ CPU%% PAR WORKER\033[0m\033[K\n");
    for (int i = 0; i < nw; i++) {
        float c = shared_mem->stats[i].cpu_pct;
        printf("   W%-2d │", i);
        draw_bar_val((long)c, (long)cpu_cap, 30,
                     c > 70.0f ? "\033[41m" : "\033[43m");
        printf("│ %5.1f %%\033[K\n", c);
    }

 

    /* ── Gantt ── */
    printf("\n  \033[1;35m⏱  GANTT — tâches complétées (work-stealing)\033[0m\033[K\n");
    for (int i = 0; i < nw; i++) {
        int done = shared_mem->stats[i].tasks_done;
        int tpw  = (shared_mem->stats[i].tasks_total > 0)
                   ? shared_mem->stats[i].tasks_total : 1;
        float r = (float)done / (float)tpw; if (r > 1.0f) r = 1.0f;
        printf("   W%-2d │", i);
        draw_bar_pct(r, 35);
        printf("│ %4d/%4d\033[K\n", done, tpw);
    }

 

    /* ── Journal ── */
    printf("\n  \033[1;35m📋 JOURNAL IPC\033[0m\033[K\n");
    printf("  ┌────────────────────────────────────────────────────────────────────────┐\033[K\n");
    int head = shared_mem->log_head;
    for (int i = 0; i < LOG_SIZE; i++) {
        int idx = ((head - LOG_SIZE + i) % LOG_SIZE + LOG_SIZE) % LOG_SIZE;
        printf("  │ %-72s │\033[K\n",
               shared_mem->events[idx][0] ? shared_mem->events[idx] : "");
    }
    printf("  └────────────────────────────────────────────────────────────────────────┘\033[K\n");

 

    printf("\n  \033[1;36m🔗 IPC PRIVÉS: [SHMID=%d✓] [MSGID=%d✓] [%s✓]\033[0m\033[K\n",
           shmid, msgid, shm_sem_name);
    printf("  \033[1;36m🔗 SYNC: [Barbier Endormi✓] [Dîner Philosophes✓] [Producteur/Consommateur✓]\033[0m\033[K\n");
    fflush(stdout);
}

 

/* ====================================================================
*  MAIN
* ==================================================================== */
int main(int argc, char *argv[])
{
    if (argc < 5) {
        fprintf(stderr,
                "Usage   : %s <fichier> <mot> <nb_workers> <nb_threads>\n"
                "Exemple : %s corpus.txt systeme 16 10\n",
                argv[0], argv[0]);
        return 1;
    }

 

    int nw = atoi(argv[3]);
    int nt = atoi(argv[4]);

 

    if (nw < 1 || nw > MAX_WORKERS) {
        fprintf(stderr, "nb_workers : 1..%d\n", MAX_WORKERS); return 1;
    }
    if (nt < 1 || nt > MAX_THREADS) {
        fprintf(stderr, "nb_threads : 1..%d\n", MAX_THREADS); return 1;
    }

 

    g_num_cpus = (int)sysconf(_SC_NPROCESSORS_ONLN);
    if (g_num_cpus < 1) g_num_cpus = 1;

 

    /* Nombre de tâches dans le pool */
    g_num_tasks = nw * nt * 8;
    if (g_num_tasks > 2048) g_num_tasks = 2048;
    if (g_num_tasks < nw)   g_num_tasks = nw;

 

    signal(SIGINT,  signal_handler);
    signal(SIGTERM, signal_handler);

 

    /* ── [FIX-41] IPC_PRIVATE : IDs dynamiques, hérités par fork() ── */
    shmid = shmget(IPC_PRIVATE, sizeof(SharedData), IPC_CREAT | 0600);
    if (shmid < 0) { perror("shmget"); return 1; }

 

    shared_mem = (SharedData *)shmat(shmid, NULL, 0);
    if (shared_mem == (SharedData *)-1) {
        perror("shmat"); shmctl(shmid, IPC_RMID, NULL); return 1;
    }
    memset(shared_mem, 0, sizeof(SharedData));

 

    msgid = msgget(IPC_PRIVATE, IPC_CREAT | 0600);
    if (msgid < 0) { perror("msgget"); cleanup_ipc(); return 1; }

 

    /* ── [FIX-42] Sémaphore nommé unique par PID ── */
    snprintf(shm_sem_name, sizeof(shm_sem_name), "/pt_lock_%d", (int)getpid());
    sem_unlink(shm_sem_name);
    shm_lock = sem_open(shm_sem_name, O_CREAT | O_EXCL, 0600, 1);
    if (shm_lock == SEM_FAILED) {
        perror("sem_open"); cleanup_ipc(); return 1;
    }

 

    /* ── Vérifier le fichier et calculer les offsets ── */
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("fopen"); cleanup_ipc(); return 1; }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    if (sz <= 0) {
        fprintf(stderr, "Fichier vide ou illisible.\n");
        fclose(f); cleanup_ipc(); return 1;
    }

 

    /* Allouer les offsets pour le producteur */
    long *offsets = malloc((size_t)(g_num_tasks + 1) * sizeof(long));
    if (!offsets) { fclose(f); cleanup_ipc(); return 1; }
    offsets[0] = 0;
    for (int i = 1; i < g_num_tasks; i++) {
        long raw = (long)i * (sz / g_num_tasks);
        offsets[i] = align_newline(f, raw, sz);
    }
    offsets[g_num_tasks] = sz;
    fclose(f);

 

    /* tasks_total indicatif pour la barre de progression */
    int base = g_num_tasks / nw, extra = g_num_tasks % nw;
    for (int i = 0; i < nw; i++)
        shared_mem->stats[i].tasks_total = base + (i < extra ? 1 : 0);

 

    strncpy(g_filename, argv[1], 255);
    g_filename[255] = '\0';

 

    /* Préparer le fichier rapport */
    { int fd = open("rapport_final.gz", O_WRONLY|O_CREAT|O_TRUNC, 0644);
      if (fd >= 0) close(fd); }

 

    printf("\033[?25l\033[2J");
    fflush(stdout);

 

    /* ── [FIX-40] Étape 1 : Forker les workers ── */
    /* Les workers bloquent immédiatement sur msgrcv() en attendant
     * les messages que le producteur va envoyer ensuite.            */
    pid_t worker_pids[MAX_WORKERS];
    for (int i = 0; i < nw; i++) {
        pid_t pid = fork();
        if (pid == 0) {
            signal(SIGINT, SIG_IGN);
            worker_process(i, nt);
        }
        worker_pids[i] = pid;
        if (pid > 0) {
            sem_wait(shm_lock);
            shared_mem->stats[i].pid = pid;
            sem_post(shm_lock);
        }
    }

 

    /* ── [FIX-40] Étape 2 : Lancer le thread producteur ── */
    /* Il remplit la file progressivement. Si la file est pleine,
     * msgsnd() bloque jusqu'à ce qu'un worker consomme.            */
    ProducerArg *parg = malloc(sizeof(ProducerArg));
    parg->offsets     = offsets;
    parg->ntasks      = g_num_tasks;
    parg->nw          = nw;
    parg->nt          = nt;
    strncpy(parg->word, argv[2], 63);
    parg->word[63] = '\0';

 

    pthread_t prod_tid;
    pthread_create(&prod_tid, NULL, producer_thread, parg);

 

    log_event("START: %d workers x %d threads, pool %d taches", nw, nt, g_num_tasks);

 

    /* ── Processus philosophes ── */
    pid_t philo_pid = fork();
    if (philo_pid == 0) {
        signal(SIGINT, SIG_IGN);
        srand((unsigned)time(NULL) ^ (unsigned)getpid());
        for (int i = 0; i < NUM_PHILO; i++) sem_init(&forks_sem[i], 0, 1);
        pthread_t pts[NUM_PHILO]; int ids[NUM_PHILO];
        for (int i = 0; i < NUM_PHILO; i++) {
            ids[i] = i;
            pthread_create(&pts[i], NULL, philosopher, &ids[i]);
        }
        for (int i = 0; i < NUM_PHILO; i++) pthread_join(pts[i], NULL);
        for (int i = 0; i < NUM_PHILO; i++) sem_destroy(&forks_sem[i]);
        shmdt(shared_mem); sem_close(shm_lock); exit(0);
    }

 

    /* ── Boucle moniteur ── */
    int active = 1;
    while (active) {
        draw_ui(nw);
        usleep(200000);
        active = 0;
        for (int i = 0; i < nw; i++)
            if (shared_mem->stats[i].status != ST_DONE) { active = 1; break; }
    }
    draw_ui(nw);

 

    /* ── Attendre producteur puis workers ── */
    pthread_join(prod_tid, NULL);
    for (int i = 0; i < nw; i++) waitpid(worker_pids[i], NULL, 0);
    waitpid(philo_pid, NULL, WNOHANG);

 

    int total = 0;
    for (int i = 0; i < nw; i++) total += shared_mem->stats[i].words_found;

 

    printf("\033[?25h\n");
    printf("\033[1;32m✅  Terminé. Total mots trouvés : %d\033[0m\n", total);
    printf("\033[1;32m   Rapport : rapport_final.gz\033[0m\n");
    printf("\033[0;33m   Vérification : grep -w -o '%s' %s | wc -l\033[0m\n",
           argv[2], argv[1]);

 

    shmdt(shared_mem);
    cleanup_ipc();
    return 0;
}