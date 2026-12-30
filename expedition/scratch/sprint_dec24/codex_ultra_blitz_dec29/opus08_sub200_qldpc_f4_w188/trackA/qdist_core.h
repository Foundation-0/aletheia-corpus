/*
 * qdist_core.h -- EXACT CSS distance by irreducible-codeword cluster enumeration.
 *
 * Theory (Dumer-Kovalev-Pryadko style; self-contained proof):
 *   d_X = min{ wt(x) : H_Z x = 0, x not in rowspace(H_X) }.
 *   Call x in ker(H_Z) REDUCIBLE if x = x1 + x2 with disjoint nonempty supports and
 *   x1, x2 in ker(H_Z).  A minimum-weight logical x is irreducible (else one of
 *   x1, x2 is a lighter logical, because x1 + x2 = x is not a stabilizer).
 *   Let r = min(supp x).  Start y = {r}.  Invariant y subset supp(x).  If y != x then
 *   H_Z y != 0 (else x = y + (x\y) is reducible); pick ANY unsatisfied check c; since
 *   (H_Z (x\y))_c = 1, x\y meets c, so branching over all q in c, q > r, q not in y
 *   keeps a branch with y subset supp(x).  At syndrome 0, y in ker(H_Z) and y subset
 *   supp(x) forces y = x (irreducible).  Hence the DFS below with weight limit L finds
 *   EVERY irreducible codeword of weight <= L (min-element mode: start r ranges over all
 *   qubits and candidates are restricted to q > r).  Pruning: each added qubit clears
 *   at most maxcol unsatisfied checks, so final weight >= wt + ceil(unsat/maxcol).
 *   Therefore: if no logical of weight <= L is found, d >= L+1 (exact lower bound);
 *   any logical found is an explicit upper-bound witness.
 */
#ifndef QDIST_CORE_H
#define QDIST_CORE_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXQ 512
#define NW 8
#define MAXC 512
#define MAXDEG 24

typedef struct {
    int nq, nc;
    int rdeg[MAXC];
    int rq[MAXC][MAXDEG];
    int cdeg[MAXQ];
    int cq[MAXQ][MAXDEG];
} SpMat;

static void sp_build_cols(SpMat *H) {
    for (int q = 0; q < H->nq; q++) H->cdeg[q] = 0;
    for (int c = 0; c < H->nc; c++)
        for (int u = 0; u < H->rdeg[c]; u++) {
            int q = H->rq[c][u];
            if (H->cdeg[q] >= MAXDEG) { fprintf(stderr, "MAXDEG overflow\n"); exit(3); }
            H->cq[q][H->cdeg[q]++] = c;
        }
}

/* rows -> bitsets, row-echelon basis with pivot = lowest set bit */
typedef struct {
    int nb;
    int piv[MAXQ];
    uint64_t row[MAXQ][NW];
} Basis;

static int lowbit(const uint64_t *v) {
    for (int w = 0; w < NW; w++) if (v[w]) return w * 64 + __builtin_ctzll(v[w]);
    return -1;
}

/* Insert v into echelon basis kept sorted by pivot ascending. returns 1 if independent */
static int basis_insert(Basis *B, const uint64_t *vin) {
    uint64_t v[NW];
    memcpy(v, vin, sizeof(v));
    for (int i = 0; i < B->nb; i++) {
        int p = B->piv[i];
        if ((v[p >> 6] >> (p & 63)) & 1ULL)
            for (int w = 0; w < NW; w++) v[w] ^= B->row[i][w];
    }
    int p = lowbit(v);
    if (p < 0) return 0;
    /* keep echelon: rows with pivot > p must have bit p cleared? Not needed for
       reduction-in-pivot-order correctness if we fully reduce existing rows. Do full RREF. */
    for (int i = 0; i < B->nb; i++)
        if ((B->row[i][p >> 6] >> (p & 63)) & 1ULL)
            for (int w = 0; w < NW; w++) B->row[i][w] ^= v[w];
    int pos = B->nb;
    while (pos > 0 && B->piv[pos - 1] > p) {
        B->piv[pos] = B->piv[pos - 1];
        memcpy(B->row[pos], B->row[pos - 1], sizeof(B->row[pos]));
        pos--;
    }
    B->piv[pos] = p;
    memcpy(B->row[pos], v, sizeof(v));
    B->nb++;
    return 1;
}

/* RREF: v in span iff reduction by each pivot row (any order) gives 0 */
static int basis_contains(const Basis *B, const uint64_t *vin) {
    uint64_t v[NW];
    memcpy(v, vin, sizeof(v));
    for (int i = 0; i < B->nb; i++) {
        int p = B->piv[i];
        if ((v[p >> 6] >> (p & 63)) & 1ULL)
            for (int w = 0; w < NW; w++) v[w] ^= B->row[i][w];
    }
    for (int w = 0; w < NW; w++) if (v[w]) return 0;
    return 1;
}

static int sp_rank(const SpMat *H, Basis *B) {
    B->nb = 0;
    uint64_t v[NW];
    for (int c = 0; c < H->nc; c++) {
        memset(v, 0, sizeof(v));
        for (int u = 0; u < H->rdeg[c]; u++) {
            int q = H->rq[c][u];
            v[q >> 6] ^= 1ULL << (q & 63);
        }
        basis_insert(B, v);
    }
    return B->nb;
}

typedef struct {
    const SpMat *H;      /* checks whose kernel we search */
    const Basis *S;      /* stabilizer rowspace (other type) */
    int maxcol;
    int limit;           /* search weights <= limit */
    int found_w;         /* best logical weight found, 1<<20 if none */
    uint64_t found_vec[NW];
    uint8_t inx[MAXQ];
    uint64_t xv[NW];
    int wt;
    uint8_t synd[MAXC];
    int ulist[MAXC], upos[MAXC], unsat;
    int minq;
    long long nodes, node_budget;
    int early_exit;
    int stop;            /* 1 = early exit hit, 2 = budget exhausted */
} Ctx;

static inline void toggle_check(Ctx *C, int c) {
    if (C->synd[c]) {
        C->synd[c] = 0;
        int p = C->upos[c];
        int last = C->ulist[--C->unsat];
        C->ulist[p] = last;
        C->upos[last] = p;
    } else {
        C->synd[c] = 1;
        C->upos[c] = C->unsat;
        C->ulist[C->unsat++] = c;
    }
}

static inline void flipq(Ctx *C, int q) {
    const SpMat *H = C->H;
    for (int u = 0; u < H->cdeg[q]; u++) toggle_check(C, H->cq[q][u]);
    C->inx[q] ^= 1;
    C->xv[q >> 6] ^= 1ULL << (q & 63);
}

static void dfs(Ctx *C) {
    if (C->stop) return;
    C->nodes++;
    if (C->node_budget > 0 && C->nodes > C->node_budget) { C->stop = 2; return; }
    if (C->unsat == 0) {
        if (C->wt > 0 && !basis_contains(C->S, C->xv)) {
            if (C->wt < C->found_w) {
                C->found_w = C->wt;
                memcpy(C->found_vec, C->xv, sizeof(C->xv));
            }
            if (C->early_exit) { C->stop = 1; return; }
            C->limit = C->wt - 1;
        }
        return;
    }
    int need = (C->unsat + C->maxcol - 1) / C->maxcol;
    if (C->wt + need > C->limit) return;
    const SpMat *H = C->H;
    int bc = -1, bcnt = 1 << 30;
    for (int t = 0; t < C->unsat; t++) {
        int c = C->ulist[t];
        int cnt = 0;
        for (int u = 0; u < H->rdeg[c]; u++) {
            int q = H->rq[c][u];
            if (q > C->minq && !C->inx[q]) cnt++;
        }
        if (cnt < bcnt) { bcnt = cnt; bc = c; if (cnt == 0) return; }
    }
    int cand[MAXDEG], nc = 0;
    for (int u = 0; u < H->rdeg[bc]; u++) {
        int q = H->rq[bc][u];
        if (q > C->minq && !C->inx[q]) cand[nc++] = q;
    }
    for (int i = 0; i < nc; i++) {
        int q = cand[i];
        flipq(C, q); C->wt++;
        dfs(C);
        flipq(C, q); C->wt--;
        if (C->stop) return;
    }
}

/* Search for logicals in ker(H) \ span(S) of weight <= limit.
   starts: if nstarts<0 -> min-element mode over all qubits (complete).
   Otherwise orbit mode: only listed starts, no ordering restriction (complete only if
   the listed starts meet every orbit of a verified code automorphism group).
   Returns found weight (or 1<<20 if none <= limit); *exhausted=1 if not budget-stopped. */
static int search_logical(const SpMat *H, const Basis *S, int limit, int early_exit,
                          long long budget, const int *starts, int nstarts,
                          uint64_t *vec_out, long long *nodes_out, int *exhausted) {
    static Ctx C;
    memset(&C, 0, sizeof(C));
    C.H = H; C.S = S; C.limit = limit; C.found_w = 1 << 20;
    C.early_exit = early_exit; C.node_budget = budget;
    int mc = 0;
    for (int q = 0; q < H->nq; q++) if (H->cdeg[q] > mc) mc = H->cdeg[q];
    C.maxcol = mc > 0 ? mc : 1;
    int ns = nstarts < 0 ? H->nq : nstarts;
    for (int i = 0; i < ns; i++) {
        int r = nstarts < 0 ? i : starts[i];
        C.minq = nstarts < 0 ? r : -1;
        if (C.limit < 1) break;
        flipq(&C, r); C.wt = 1;
        /* inx[r] set, so r is never re-added */
        dfs(&C);
        flipq(&C, r); C.wt = 0;
        if (C.stop) break;
    }
    if (vec_out) memcpy(vec_out, C.found_vec, sizeof(C.found_vec));
    if (nodes_out) *nodes_out = C.nodes;
    if (exhausted) *exhausted = (C.stop != 2);
    return C.found_w;
}

#endif
