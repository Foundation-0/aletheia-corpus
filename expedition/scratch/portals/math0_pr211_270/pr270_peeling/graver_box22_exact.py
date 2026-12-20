#!/usr/bin/env python3
"""Exact complete Graver basis / minimal zero-sum enumeration for B = [-2,2]^2 \ {0}.
Uses 100%-complete H1 (x*c=0 Hilbert basis) + Lambert-bounded minimal 1D zero-sums in [-6,6]\{0},
with exact 2D reachable-sums DP minimality certification. Integers only, zero floats, zero asserts."""
import sys
from collections import Counter


def run_graver_22():
    pts = [(x, y) for x in range(-2, 3) for y in range(-2, 3) if (x, y) != (0, 0)]
    N = len(pts)
    idx = {p: i for i, p in enumerate(pts)}
    opp = [idx[(-x, -y)] for (x, y) in pts]

    by_x = {v: [i for i, (x, y) in enumerate(pts) if x == v] for v in (-2, -1, 0, 1, 2)}
    H1 = []

    def add_h1(idxs):
        mask = 0
        for i in idxs:
            mask |= 1 << i
        for i in idxs:
            if mask & (1 << opp[i]):
                return
        ys = sum(pts[i][1] for i in idxs)
        cnt = tuple(sorted(Counter(idxs).items()))
        H1.append((cnt, ys, len(idxs), mask))

    for i in by_x[0]:
        add_h1((i,))
    for a in by_x[1]:
        for b in by_x[-1]:
            add_h1((a, b))
    for a in by_x[2]:
        for b in by_x[-2]:
            add_h1((a, b))
    for a in by_x[2]:
        m1 = by_x[-1]
        for bi in range(len(m1)):
            for ci in range(bi, len(m1)):
                add_h1((a, m1[bi], m1[ci]))
    for a in by_x[-2]:
        p1 = by_x[1]
        for bi in range(len(p1)):
            for ci in range(bi, len(p1)):
                add_h1((a, p1[bi], p1[ci]))

    by_y = {}
    for item in H1:
        by_y.setdefault(item[1], []).append(item)

    H1_by_y = {}
    for ys, arr in by_y.items():
        out = []
        for cnt, yv, l1, mask in arr:
            omask = 0
            for i, _ in cnt:
                omask |= 1 << opp[i]
            out.append((cnt, l1, mask, omask))
        H1_by_y[ys] = out

    def is_minimal_zerosum(items):
        L = sum(cnt for _, cnt in items)
        dp = {(0, 0): 1}
        proper_bits = (1 << L) - 2
        cap_mask = (1 << (L + 1)) - 1
        for i, cnt in items:
            px, py = pts[i]
            for _ in range(cnt):
                new_dp = dict(dp)
                for (sx, sy), bm in dp.items():
                    nx, ny = sx + px, sy + py
                    nbm = (bm << 1) & cap_mask
                    if nx == 0 and ny == 0 and (nbm & proper_bits):
                        return False
                    if (nx, ny) in new_dp:
                        new_dp[(nx, ny)] |= nbm
                    else:
                        new_dp[(nx, ny)] = nbm
                dp = new_dp
        return True

    def gen_multisets(max_parts, max_val):
        res = {}

        def rec(start, parts, s):
            if parts:
                res.setdefault(s, []).append(tuple(parts))
            if len(parts) == max_parts:
                return
            for v in range(start, max_val + 1):
                rec(v, parts + [v], s + v)

        rec(1, [], 0)
        return res

    def has_proper_zero_subsum(pos, neg):
        ps = {0}
        for v in pos:
            ps = ps | {x + v for x in ps}
        ns = {0}
        for v in neg:
            ns = ns | {x + v for x in ns}
        S = sum(pos)
        return len((ps & ns) - {0, S}) > 0

    ms = gen_multisets(6, 6)
    min_1d = []
    for S in sorted(ms):
        arr = ms[S]
        for p in arr:
            for q in arr:
                if not has_proper_zero_subsum(p, q):
                    min_1d.append((p, q))

    found = set()
    for i in range(N):
        if i < opp[i]:
            found.add(((i, 1), (opp[i], 1)))
    for cnt, l1, mask, omask in H1_by_y.get(0, []):
        if is_minimal_zerosum(cnt):
            found.add(cnt)

    # Sort min_1d by total parts ascending so short minimal zero-sums populate known_small first!
    min_1d.sort(key=lambda pq: (len(pq[0]) + len(pq[1]), sum(pq[0])))

    known_small = []
    for it in found:
        m = 0
        for i, _ in it:
            m |= 1 << i
        known_small.append((m, it))

    def dominated_by_known(c_arr, mask):
        for km, kit in known_small:
            if (km & mask) == km:
                ok = True
                for idx_k, cnt_k in kit:
                    if c_arr[idx_k] < cnt_k:
                        ok = False
                        break
                if ok:
                    return True
        return False

    c_arr = [0] * N
    stats = [0, 0]  # [checked, pruned]

    for pos, neg in min_1d:
        y_list = list(pos) + [-v for v in neg]
        yc = Counter(y_list)
        groups = sorted(yc.items(), key=lambda kv: (len(H1_by_y[kv[0]]), -abs(kv[0]), kv[0]))
        seq = []
        for yv, mult in groups:
            for k in range(mult):
                seq.append((yv, k > 0))
        total_steps = len(seq)

        def rec(step, prev_choice, mask, omask):
            if step == total_steps:
                stats[0] += 1
                items = tuple((i, c_arr[i]) for i in range(N) if c_arr[i] > 0)
                if items in found:
                    return
                if is_minimal_zerosum(items):
                    found.add(items)
                    if sum(v for _, v in items) <= 6:
                        known_small.append((mask, items))
                return
            yv, same_as_prev = seq[step]
            arr = H1_by_y[yv]
            start = prev_choice if same_as_prev else 0
            for ci in range(start, len(arr)):
                cnt, l1, amask, aomask = arr[ci]
                if (amask & omask) or (aomask & mask):
                    continue
                nmask = mask | amask
                nomask = omask | aomask
                for i, v in cnt:
                    c_arr[i] += v
                if step < total_steps - 1 and dominated_by_known(c_arr, nmask):
                    stats[1] += 1
                else:
                    rec(step + 1, ci, nmask, nomask)
                for i, v in cnt:
                    c_arr[i] -= v

        rec(0, 0, 0, 0)

    print(f"checked={stats[0]}, pruned={stats[1]}, total_exact_graver_nonneg={len(found)}")
    by_supp = {}
    for items in found:
        k = len(items)
        L = sum(v for _, v in items)
        by_supp.setdefault(k, []).append((L, items))

    for k in sorted(by_supp):
        arr = by_supp[k]
        max_L = max(x[0] for x in arr)
        min_L = min(x[0] for x in arr)
        ex = sorted([x for x in arr if x[0] == max_L])[0]
        ex_str = " + ".join(f"{cnt}*{pts[i]}" for i, cnt in ex[1])
        print(f"  support k={k:2d}: count={len(arr):5d}, min_L={min_L:2d}, max_L={max_L:2d}, witness: {ex_str}")

    overall_max = max(max(x[0] for x in arr) for arr in by_supp.values())
    print(f"EXACT FULL GRAVER NORM / FULL BOX DAVENPORT D([-2,2]^2 \\ {{0}}) = {overall_max}")


if __name__ == "__main__":
    run_graver_22()
