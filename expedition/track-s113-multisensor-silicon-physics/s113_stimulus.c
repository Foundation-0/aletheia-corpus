/*
 * Precision <=4-thread CPU microarchitectural & prime-frequency load modulator
 * for Track S113 (PREREG-S113). Logs exact CLOCK_MONOTONIC transition timestamps
 * (microsecond precision) and never touches GPU or audio output.
 */
#define _GNU_SOURCE
#include <immintrin.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static atomic_int g_mode = 0; /* 0=idle, 1=avx512, 2=ham0, 3=ham64, 4=dram */
static atomic_int g_stop = 0;
static volatile uint64_t g_sink = 0;

static double mono_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void sleep_until(double target_s) {
    double now = mono_now();
    if (target_s <= now) return;
    double rem = target_s - now;
    if (rem > 0.0004) {
        double wake = target_s - 0.00025;
        struct timespec ts;
        ts.tv_sec = (time_t)wake;
        ts.tv_nsec = (long)((wake - (double)ts.tv_sec) * 1e9);
        if (ts.tv_nsec < 0) ts.tv_nsec = 0;
        if (ts.tv_nsec >= 1000000000L) ts.tv_nsec = 999999999L;
        clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &ts, NULL);
    }
    while (mono_now() < target_s) {
        _mm_pause();
    }
}

static void *worker_fn(void *arg) {
    int tid = (int)(intptr_t)arg;
    /* 64 MiB DRAM buffer per worker (exceeds 24 MiB L3 cache on i9-11900H) */
    const size_t n_u64 = (64ULL * 1024ULL * 1024ULL) / sizeof(uint64_t);
    uint64_t *buf = NULL;
    if (posix_memalign((void **)&buf, 64, n_u64 * sizeof(uint64_t)) != 0) {
        buf = NULL;
    } else {
        for (size_t i = 0; i < n_u64; i += 8) {
            buf[i] = (uint64_t)(i ^ (uint64_t)tid);
        }
    }

    __m512d a = _mm512_set1_pd(1.0000001 + 1e-6 * tid);
    __m512d b = _mm512_set1_pd(0.9999999);
    __m512d c = _mm512_set1_pd(1e-7);
    __m512d d = _mm512_set1_pd(1.0000002);
    uint64_t h_zero = 0;
    uint64_t h_alt = 0x5555555555555555ULL;
    size_t idx = (size_t)tid * 1024ULL;

    while (!atomic_load_explicit(&g_stop, memory_order_relaxed)) {
        int m = atomic_load_explicit(&g_mode, memory_order_acquire);
        if (m == 0) {
            struct timespec ts = {0, 200000L}; /* 200 us sleep for true C-state idle */
            nanosleep(&ts, NULL);
        } else if (m == 5) {
            /* Sub-microsecond low-power pause for high-frequency (>1.5 kHz) modulation */
            _mm_pause();
        } else if (m == 6) {
            /* Fine-grained ~0.2 us AVX-512 burst for 3-15 kHz carriers */
            for (int k = 0; k < 16; ++k) {
                a = _mm512_fmadd_pd(a, b, c);
                d = _mm512_fmadd_pd(d, b, c);
            }
            a = _mm512_set1_pd(1.0000001);
            d = _mm512_set1_pd(1.0000002);
        } else if (m == 1) {
            /* AVX-512 heavy FMA burst */
            for (int k = 0; k < 256; ++k) {
                a = _mm512_fmadd_pd(a, b, c);
                d = _mm512_fmadd_pd(d, b, c);
                a = _mm512_fmadd_pd(a, d, c);
                b = _mm512_fmadd_pd(b, c, d);
            }
            /* Renormalize to avoid overflow/subnormals */
            a = _mm512_set1_pd(1.0000001);
            b = _mm512_set1_pd(0.9999999);
            d = _mm512_set1_pd(1.0000002);
        } else if (m == 2) {
            /* INT_HAMMING_0: zero-bit toggling arithmetic loop */
            uint64_t x = h_zero;
            for (int k = 0; k < 1024; ++k) {
                __asm__ volatile(
                    "xorq %0, %0\n\t"
                    "addq $0, %0\n\t"
                    "orq  %0, %0\n\t"
                    "andq %0, %0\n\t"
                    : "+r"(x)
                    :
                    : "cc");
            }
            h_zero = x;
        } else if (m == 3) {
            /* INT_HAMMING_64: full 64-bit alternating 0x5555.. <-> 0xAAAA.. toggles */
            uint64_t x = h_alt;
            uint64_t mask = 0xFFFFFFFFFFFFFFFFULL;
            for (int k = 0; k < 1024; ++k) {
                __asm__ volatile(
                    "xorq %1, %0\n\t"
                    "xorq %1, %0\n\t"
                    "xorq %1, %0\n\t"
                    "xorq %1, %0\n\t"
                    : "+r"(x)
                    : "r"(mask)
                    : "cc");
            }
            h_alt = x;
        } else if (m == 4 && buf != NULL) {
            /* DRAM_STREAM: cache-line strided L3-miss read-modify-write */
            uint64_t acc = 0;
            for (int k = 0; k < 256; ++k) {
                idx = (idx + 8199ULL) & (n_u64 - 1ULL);
                uint64_t v = buf[idx] + 1ULL;
                buf[idx] = v;
                acc ^= v;
            }
            g_sink ^= acc;
        }
    }

    double tmp[8];
    _mm512_storeu_pd(tmp, a);
    g_sink ^= (uint64_t)(tmp[0] * 1e6) ^ h_zero ^ h_alt;
    free(buf);
    return NULL;
}

static void generate_prbs7(int *bits_out) {
    /* Maximal-length 7-bit LFSR (x^7 + x^6 + 1), length 127 */
    uint8_t s = 0x7F;
    for (int i = 0; i < 127; ++i) {
        bits_out[i] = s & 1;
        uint8_t fb = ((s >> 6) ^ (s >> 5)) & 1;
        s = (uint8_t)(((s << 1) & 0x7F) | fb);
    }
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <n_threads(1..4)> <mode> <arg1> [arg2]\n", argv[0]);
        fprintf(stderr, "Modes: IDLE <dur_s> | PRIME_SQ <freq_hz> <dur_s> | PRBS7 <chip_ms> <repeats> | "
                        "AVX512_FMA <dur_s> | INT_HAMMING_0 <dur_s> | INT_HAMMING_64 <dur_s> | "
                        "DRAM_STREAM <dur_s> | CSTATE_PULSE <freq_hz> <dur_s>\n");
        return 2;
    }
    int n_threads = atoi(argv[1]);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 4) n_threads = 4;
    const char *mode = argv[2];

    pthread_t th[4];
    for (int i = 0; i < n_threads; ++i) {
        if (pthread_create(&th[i], NULL, worker_fn, (void *)(intptr_t)i) != 0) {
            perror("pthread_create");
            return 1;
        }
    }

    double t0 = mono_now();
    printf("START %.9f %s\n", t0, mode);
    fflush(stdout);

    if (strcmp(mode, "IDLE") == 0) {
        double dur = atof(argv[3]);
        atomic_store_explicit(&g_mode, 0, memory_order_release);
        sleep_until(t0 + dur);
    } else if (strcmp(mode, "AVX512_FMA") == 0 || strcmp(mode, "INT_HAMMING_0") == 0 ||
               strcmp(mode, "INT_HAMMING_64") == 0 || strcmp(mode, "DRAM_STREAM") == 0) {
        double dur = atof(argv[3]);
        int mcode = (strcmp(mode, "AVX512_FMA") == 0) ? 1 :
                    (strcmp(mode, "INT_HAMMING_0") == 0) ? 2 :
                    (strcmp(mode, "INT_HAMMING_64") == 0) ? 3 : 4;
        atomic_store_explicit(&g_mode, mcode, memory_order_release);
        printf("EDGE %.9f 1\n", mono_now());
        sleep_until(t0 + dur);
        atomic_store_explicit(&g_mode, 0, memory_order_release);
        printf("EDGE %.9f 0\n", mono_now());
    } else if (strcmp(mode, "PRIME_SQ") == 0 || strcmp(mode, "CSTATE_PULSE") == 0) {
        double freq = atof(argv[3]);
        double dur = (argc >= 5) ? atof(argv[4]) : 10.0;
        double half_p = 0.5 / freq;
        int n_half = (int)llround(dur / half_p);
        int on_mode = (freq > 1500.0 && strcmp(mode, "PRIME_SQ") == 0) ? 6 : 1;
        int off_mode = (freq > 1500.0 && strcmp(mode, "PRIME_SQ") == 0) ? 5 : 0;
        /* Avoid flooding stdout at >500 Hz; log first 64 edges + periodic checkpoints + end */
        int log_stride = (freq > 200.0) ? (int)(freq / 2.0) : 1;
        if (log_stride < 1) log_stride = 1;
        for (int k = 0; k < n_half; ++k) {
            int state = (k % 2 == 0) ? 1 : 0;
            sleep_until(t0 + k * half_p);
            atomic_store_explicit(&g_mode, state ? on_mode : off_mode, memory_order_release);
            double te = mono_now();
            if (k < 64 || (k % log_stride == 0) || k == n_half - 1) {
                printf("EDGE %.9f %d\n", te, state);
            }
        }
        sleep_until(t0 + dur);
        atomic_store_explicit(&g_mode, 0, memory_order_release);
        printf("EDGE %.9f 0\n", mono_now());
    } else if (strcmp(mode, "PRBS7") == 0) {
        double chip_s = atof(argv[3]) * 1e-3;
        int repeats = (argc >= 5) ? atoi(argv[4]) : 3;
        int bits[127];
        generate_prbs7(bits);
        int step = 0;
        for (int r = 0; r < repeats; ++r) {
            for (int i = 0; i < 127; ++i) {
                sleep_until(t0 + step * chip_s);
                atomic_store_explicit(&g_mode, bits[i] ? 1 : 0, memory_order_release);
                printf("EDGE %.9f %d\n", mono_now(), bits[i]);
                ++step;
            }
        }
        sleep_until(t0 + step * chip_s);
        atomic_store_explicit(&g_mode, 0, memory_order_release);
        printf("EDGE %.9f 0\n", mono_now());
    } else {
        fprintf(stderr, "Unknown mode: %s\n", mode);
        atomic_store_explicit(&g_stop, 1, memory_order_release);
        for (int i = 0; i < n_threads; ++i) pthread_join(th[i], NULL);
        return 2;
    }

    double t1 = mono_now();
    printf("END %.9f\n", t1);
    fflush(stdout);
    atomic_store_explicit(&g_stop, 1, memory_order_release);
    for (int i = 0; i < n_threads; ++i) pthread_join(th[i], NULL);
    return 0;
}
