/* Reproducible sample over the Cayley tables and thresholds of groups.py.
 * Row g of X lists a*g in block 0 and g*b in block 1. The inverse
 * permutations produce Z. The two multiplication actions commute.
 * Randomness only selects supports. Every accepted lower bound is exact. */
#define CSS_LIBRARY
#include "exact_css_dist.c"
enum { ORDER = 80 };
static int m, tab[ORDER][ORDER], inv[ORDER], cut[9][15];
static char group[100];
static uint64_t state = UINT64_C(570057);
static int draw(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return (int)(state % (uint64_t)m);
}
static Bits support(int k) {
    Bits a = bit(0);
    while (wt(a) < k)
        a = either(a, bit(draw()));
    return a;
}
static void build(Matrix *x, Matrix *z, Bits a, Bits b) {
    for (int i = 0; i < m; i++) {
        Bits l = nil, r = nil, t = a;
        while (any(t)) {
            int j = take(&t);
            l = either(l, bit(tab[j][i]));
            r = either(r, bit(m + tab[inv[j]][i]));
        }
        t = b;
        while (any(t)) {
            int j = take(&t);
            l = either(l, bit(m + tab[i][j]));
            r = either(r, bit(tab[i][inv[j]]));
        }
        x->row[i] = l;
        z->row[i] = r;
    }
    init(x, 2 * m, m);
    init(z, 2 * m, m);
}
static int connected(const Matrix *h) {
    Bits seen = bit(0), queue = seen;
    while (any(queue)) {
        Bits adj = h->col[take(&queue)];
        while (any(adj)) {
            Bits nw = minus(h->row[take(&adj)], seen);
            seen = either(seen, nw);
            queue = either(queue, nw);
        }
    }
    return wt(seen) == h->n;
}
static int read_group(void) {
    if (scanf("%99s%d", group, &m) != 2)
        return 0;
    if (m < 20 || m > ORDER)
        die("invalid order");
    for (int i = 0; i < m; i++) {
        Bits row = nil;
        for (int j = 0; j < m; j++) {
            int v;
            if (scanf("%d", &v) != 1 || v < 0 || v >= m || at(row, v))
                die("invalid table");
            if ((!i && v != j) || (!j && v != i))
                die("identity error");
            row = either(row, bit(v));
            tab[i][j] = v;
            if (v == 0)
                inv[i] = j;
        }
    }
    for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
            for (int k = 0; k < m; k++)
                if (tab[tab[i][j]][k] != tab[i][tab[j][k]])
                    die("associativity error");
    for (int w = 5; w <= 8; w++)
        for (int d = 6; d <= 14; d++)
            if (scanf("%d", &cut[w][d]) != 1)
                die("bad cutoff");
    return 1;
}
static void emit(const Matrix *h) {
    putchar('[');
    for (int j = 0; j < h->m; j++) {
        if (j)
            putchar(',');
        show(h->row[j]);
    }
    putchar(']');
}
int main(int argc, char **argv) {
    const int split[][2] = {{2, 3}, {2, 4}, {3, 3}, {2, 5}, {3, 4}, {2, 6}, {3, 5}, {4, 4}};
    int samples = argc > 1 ? atoi(argv[1]) : 128;
    if (argc > 2)
        state = strtoull(argv[2], NULL, 0);
    if (!state || samples < 1)
        die("require positive inputs");
    fprintf(stderr, "group,order,a_size,b_size,samples,positive_k,tested,passed\n");
    while (read_group()) {
        for (unsigned u = 0; u < sizeof split / sizeof split[0]; u++) {
            int p = split[u][0], q = split[u][1], w = p + q, pos = 0, tested = 0, hits = 0;
            for (int trial = 0; trial < samples; trial++) {
                Matrix x, z;
                Bits a = support(p), b = support(q);
                build(&x, &z, a, b);
                int k = 2 * m - x.span.rank - z.span.rank;
                if (!k)
                    continue;
                pos++;
                int target = 6;
                while (target <= 14 &&
                       (cut[w][target] >= k ||
                        (target < 9 && k * target * target <= 20 * m && !(target == 8 && m <= 50))))
                    target++;
                if (target > 14 || !connected(&x))
                    continue;
                tested++;
                Walk X = {.h = &z, .stab = &x.span}, Z = {.h = &x, .stab = &z.span};
                /* Any early witness rules out this point. */
                if (bounded(&X, 5) || bounded(&Z, 5))
                    continue;
                if (target > 8 && (bounded(&X, 7) || bounded(&Z, 7)))
                    continue;
                if (target > 10 && (bounded(&X, 9) || bounded(&Z, 9)))
                    continue;
                if (bounded(&X, target - 1) || bounded(&Z, target - 1))
                    continue;
                if (!commutes(&x, &z) || quotient(&z, &x) != k || quotient(&x, &z) != k)
                    die("inconsistent algebra");
                printf("{\"group\":\"%s\",\"n\":%d,\"k\":%d,\"d_lower\":%d,\"w\":%d,\"a\":", group,
                       2 * m, k, target, w);
                show(a);
                printf(",\"b\":");
                show(b);
                printf(",\"checks\":{\"X\":");
                emit(&x);
                printf(",\"Z\":");
                emit(&z);
                puts("}}");
                fflush(stdout);
                hits++;
            }
            fprintf(stderr, "%s,%d,%d,%d,%d,%d,%d,%d\n", group, m, p, q, samples, pos, tested,
                    hits);
        }
    }
    return 0;
}
