
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stdio.h>
#include <time.h>
enum { M = 192, N = 192, K = 512, REPS = 5 };
static double wall(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
static double fp64(const double *a, const double *b, double *c) {
    double t0 = wall();
    for (int rep = 0; rep < REPS; rep++) {
        for (int i = 0; i < M; i++) {
            for (int j = 0; j < N; j++) {
                double acc = 0.0;
                for (int k = 0; k < K; k++)
                    acc += a[(i * K) + k] * b[(k * N) + j];
                c[(i * N) + j] = acc;
            }
        }
    }
    return (wall() - t0) / REPS;
}
static double i8(const int8_t *a, const int8_t *b, int32_t *c) {
    double t0 = wall();
    for (int rep = 0; rep < REPS; rep++) {
        for (int i = 0; i < M; i++) {
            for (int j = 0; j < N; j++) {
                int32_t acc = 0;
                for (int k = 0; k < K; k++)
                    acc += (int32_t)a[(i * K) + k] * (int32_t)b[(k * N) + j];
                c[(i * N) + j] = acc;
            }
        }
    }
    return (wall() - t0) / REPS;
}
int main(void) {
    static double a[M * K], b[K * N], c[M * N];
    static int8_t ia[M * K], ib[K * N];
    static int32_t ic[M * N];
    for (int i = 0; i < M * K; i++) {
        a[i] = (i % 7) - 3;
        ia[i] = (int8_t)((i % 17) - 8);
    }
    for (int i = 0; i < K * N; i++) {
        b[i] = (i % 5) - 2;
        ib[i] = (int8_t)((i % 13) - 6);
    }
    double tf = fp64(a, b, c);
    double ti = i8(ia, ib, ic);
    long checksum = (long)c[0] + (long)c[M * N - 1] + ic[0] + ic[M * N - 1];
    printf("{\"m\":%d,\"n\":%d,\"k\":%d,\"reps\":%d,\"fp64_s\":%.9f,\"int8_s\":%.9f,\"checksum\":%ld}\n",
           M, N, K, REPS, tf, ti, checksum);
    return checksum == 0 ? 1 : 0;
}
