#include <stdint.h>
#include <stdio.h>

enum { BANKS = 32, PERIOD = 32768, STRIDES = 1024 };

static int count_ways(const uint8_t *table, unsigned stride, unsigned base) {
    unsigned counts[BANKS] = {0};
    unsigned max = 0;
    for (unsigned lane = 0; lane < BANKS; ++lane) {
        unsigned x = (base + lane * stride) % PERIOD;
        unsigned hits = ++counts[table[x]];
        if (hits > max) {
            max = hits;
        }
    }
    return (int)max;
}

int main(void) {
    uint8_t chosen[PERIOD], fibonacci[PERIOD];
    for (unsigned x = 0; x < PERIOD; ++x) {
        unsigned low = x % BANKS, middle = (x / BANKS) % BANKS, high = x / 1024;
        chosen[x] = (low + 23 * middle + 31 * high) % BANKS;
        fibonacci[x] = (low + 21 * middle + 13 * high) % BANKS;
        unsigned shift_subtract = x - ((x >> 5) << 3) - (x >> 5) - (x >> 10);
        if (chosen[x] != shift_subtract % BANKS) {
            return 1;
        }
    }
    unsigned pairs = 0, reduced_pairs = 0, above_eight = 0;
    int worst = 0, fib_aligned = 0, fib_full = 0;
    for (unsigned stride = 1; stride <= STRIDES; ++stride) {
        int ways = count_ways(fibonacci, stride, 0);
        if (ways > fib_aligned) {
            fib_aligned = ways;
        }
        for (unsigned base = 0; base < PERIOD; ++base) {
            ways = count_ways(chosen, stride, base);
            if (ways > worst) {
                worst = ways;
            }
            above_eight += ways > 8;
            ++pairs;
            if (base < 1024) {
                ways = count_ways(fibonacci, stride, base);
                if (ways > fib_full) {
                    fib_full = ways;
                }
                ++reduced_pairs;
            }
        }
    }
    if (worst != 8 || above_eight != 0 || count_ways(chosen, 33, 0) != 8 ||
        fib_aligned != 15 || fib_full != 16 || count_ways(fibonacci, 527, 15) != 16) {
        return 2;
    }
    for (unsigned stride = 1; stride <= STRIDES; stride *= 2) {
        if (count_ways(chosen, stride, 0) != 1) {
            return 3;
        }
    }
    printf("SWIZZLE max=%d pairs=%u reduced=%u above_eight=%u fib_aligned=%d fib_full=%d\n",
           worst, pairs, reduced_pairs, above_eight, fib_aligned, fib_full);
    return 0;
}
