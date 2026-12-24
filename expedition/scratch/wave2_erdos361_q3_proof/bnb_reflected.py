#!/usr/bin/env python3
# Reflected-model BnB: verify charging lemma (q + r <= h+1) for given N,
# i.e. no A ⊆ [1,N] with |A| >= h+2 avoids 2N.  Search over A_lo ⊆ [1,t]
# with exact max-q(B) bounds from the reflected model.
# Model: B ⊆ [1,h]\U, Pairs(B) ∩ T = ∅,
#   T = {s+2 : s ∈ Σ(A_lo) ∩ [1,2h-3]}, U = {s-N+1 : s ∈ Σ(A_lo) ∩ [N,N+h-1]}.
import sys
import time

def max_q_bnb(T, U, h, cap_nodes=200000):
    """Exact max |B| subset of [1,h] minus U, no two distinct elements summing to a value in T.
    BnB over elements h..1 descending. Returns (best, nodes, capped)."""
    forbidden_single = 0
    for u in U:
        if 1 <= u <= h:
            forbidden_single |= 1 << (u - 1)
    # partner lists: for element c, partners p < c with c + p ∈ T
    partners = [0] * (h + 1)  # bitmask over [1..h] of forbidden partners (any position)
    for c in range(1, h + 1):
        m = 0
        for v in T:
            p = v - c
            if 1 <= p <= h and p != c:
                m |= 1 << (p - 1)
        partners[c] = m
    best = [0]
    nodes = [0]
    capped = [False]

    def dfs(c, chosen_mask, chosen_count, banned_mask):
        # banned_mask: elements (any position) that may not be chosen (partners of chosen)
        nodes[0] += 1
        if nodes[0] > cap_nodes:
            capped[0] = True
            return
        if c < 1:
            if chosen_count > best[0]:
                best[0] = chosen_count
            return
        # remaining available count
        avail = 0
        for x in range(1, c + 1):
            bit = 1 << (x - 1)
            if not (forbidden_single & bit) and not (banned_mask & bit):
                avail += 1
        if chosen_count + avail <= best[0]:
            return
        bit = 1 << (c - 1)
        if not (forbidden_single & bit) and not (banned_mask & bit):
            # take c: bans partners of c among [1..c-1] (future) — partners anywhere fine
            dfs(c - 1, chosen_mask | bit, chosen_count + 1, banned_mask | partners[c])
        dfs(c - 1, chosen_mask, chosen_count, banned_mask)

    dfs(h, 0, 0, 0)
    return best[0], nodes[0], capped[0]


def verify_N(N, node_cap=50_000_000, time_cap=240.0):
    """Verify no A ⊆ [1,N] with |A| ≥ h+2 avoids 2N. Returns (ok, nodes, capped, counterexample)."""
    t = (2 * N) // 3
    h = N - t
    target = 2 * N
    incumbent = h + 1
    t0 = time.time()
    nodes = [0]
    capped = [False]
    counterexample = [None]

    # DFS over A_lo elements descending t..1.
    # state: sigma (int bitmask of subset sums, bit s = sum s achievable), r, T (set), U (set)
    # We track sigma as Python int bitmask up to target.
    full_mask = (1 << (target + 1)) - 1

    def dfs(x, sigma, r, T, U):
        nodes[0] += 1
        if nodes[0] > node_cap or (nodes[0] % 65536 == 0 and time.time() - t0 > time_cap):
            capped[0] = True
            return
        if counterexample[0] is not None:
            return
        if (sigma >> target) & 1:
            return  # A_lo already hits 2N — dead
        rem = x  # elements x..1 still undecided
        # upper bound on final q: exact max_q on CURRENT (smaller) T,U is an upper bound
        # (final T ⊇ T_cur, U ⊇ U_cur → final max_q ≤ current max_q)
        # cheap bound first:
        cheap = h - max((len(T) + 1) // 2, len(U))
        if r + rem + cheap <= incumbent:
            return
        # tighter: exact max_q on current T,U (valid upper bound)
        mq, mqnodes, mqcapped = max_q_bnb(T, U, h)
        if mqcapped:
            capped[0] = True
            return
        if r + rem + mq <= incumbent:
            return
        if x == 0:
            # leaf: A_lo final; exact max q
            if r + mq > incumbent:
                counterexample[0] = (r, mq, sorted(T), sorted(U))
            return
        # branch: exclude x
        dfs(x - 1, sigma, r, T, U)
        if capped[0] or counterexample[0] is not None:
            return
        # branch: include x
        new_sigma = (sigma | (sigma << x)) & full_mask
        newT = set(T)
        newU = set(U)
        # new subset sums introduced: s + x for s ∈ Σ_old (including 0 → x itself)
        s = sigma
        add = []
        ss = new_sigma & ~sigma
        m = ss
        while m:
            lsb = m & (-m)
            v = lsb.bit_length() - 1
            add.append(v)
            m ^= lsb
        for v in add:
            if 1 <= v <= 2 * h - 3:
                newT.add(v + 2)
            if N <= v <= N + h - 1:
                newU.add(v - N + 1)
        dfs(x - 1, new_sigma, r + 1, newT, newU)

    dfs(t, 1, 0, set(), set())  # sigma=1 means sum 0 achievable
    ok = counterexample[0] is None and not capped[0]
    return ok, nodes[0], capped[0], counterexample[0], time.time() - t0


def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    for N in range(lo, hi + 1):
        ok, nodes, capped, cx, dt = verify_N(N)
        t = (2 * N) // 3
        h = N - t
        status = "OK" if ok else ("CAPPED" if capped else "COUNTEREXAMPLE")
        print("N=%3d (n=%3d) h=%2d t=%2d: %s nodes=%d time=%.1fs %s"
              % (N, 2 * N, h, t, status, nodes, dt,
                 ("cx=%s" % (cx,)) if cx else ""))
        sys.stdout.flush()
        if not ok and not capped:
            break

if __name__ == "__main__":
    main()
