import sys, random, time
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve")
import metacyclic_sieve as M

rng = random.Random(7)

def probe_group(g, max_h=None):
    n = g.n
    if max_h is None:
        max_h = n // 6
    subs = M.enumerate_subgroups(g, max_h, 200000)
    anchored = [s for s in subs if 3 <= len(s) <= max_h]
    print("  %s (n=%d): %d anchored subgroups, sizes %s" % (
        g.name, n, len(anchored), sorted(set(len(s) for s in anchored))))
    best = {}  # fc_total -> max k
    bestc = None
    t0 = time.monotonic_ns()
    nrank = 0
    for H in anchored:
        Hlist = sorted(H)
        nonid = [h for h in Hlist if h != g.e]
        pairs = list(M.combinations(nonid, 2))
        quads = list(M.combinations(nonid, 4)) if len(nonid) >= 4 else []
        cands = set()
        for A in pairs:
            for B in pairs:
                cands.add((A, B) if A <= B else (B, A))
        for A in pairs:
            for B in quads:
                cands.add((A, B) if A <= B else (B, A))
        for A in quads:
            for B in pairs:
                cands.add((A, B) if A <= B else (B, A))
        for (A, B) in sorted(cands):
            css1 = M.css_check(g, A, B, 1)
            css2 = M.css_check(g, A, B, 2)
            if not (css1 or css2):
                continue
            if css1:
                fcX = M.four_cycles_fast(g, A, B, "X")
                fcZ = M.four_cycles_fast(g, A, B, "Z1")
            else:
                fcX = M.four_cycles_fast(g, A, B, "X")
                fcZ = M.four_cycles_fast(g, B, A, "X")
            fct = fcX + fcZ
            if fct > 4:
                continue
            nrank += 1
            rX = M.rank_f2(M.build_rows_X(g, A, B), 2 * n, 0)
            if css1:
                rZ = M.rank_f2(M.build_rows_Z1(g, A, B), 2 * n, 0)
            else:
                rZ = M.rank_f2(M.build_rows_X(g, B, A), 2 * n, 0)
            k = 2 * n - rX - rZ
            key = fct
            if key not in best or k > best[key][0]:
                best[key] = (k, len(H), A, B, g.name)
            if bestc is None or (k, -fct) > (bestc[0], -bestc[1]):
                bestc = (k, fct, len(H), A, B)
    print("    ranks computed: %d in %d ms" % (nrank, (time.monotonic_ns() - t0) // 1000000))
    for fct in sorted(best):
        k, h, A, B, gn = best[fct]
        print("    fc_total=%d -> max k=%d (anchor |H|=%d) A=%s B=%s" % (fct, k, h, A, B))
    return best

groups = [
    M.build_metacyclic(24, 4, 5),    # order 96
    M.build_metacyclic(16, 6, 7),    # order 96
    M.build_metacyclic(48, 2, 47),   # D48 order 96
    M.build_metacyclic(10, 10, 9),   # order 100
    M.build_metacyclic(20, 5, 9),    # order 100?
    M.build_dicyclic(24),            # order 96
    M.build_dicyclic(25),            # order 100
]
lib = M.build_library()
groups.append(M.build_product(lib["S3"], lib["D16"], "S3xD16", "t"))
groups.append(M.build_product(lib["A4"], lib["D8"], "A4xD8", "t"))
groups.append(M.build_product(lib["SL23"], M.build_cyclic(4), "SL23xC4", "t"))
for g in groups:
    if 48 <= g.n <= 100:
        probe_group(g)
