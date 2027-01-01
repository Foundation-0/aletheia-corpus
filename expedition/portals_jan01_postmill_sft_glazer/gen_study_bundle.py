"""Helper generator (scratch only, outside git repo) that extracts exact verified
data blocks from t0_sources and emits Lean 4 pure-Init data definitions + cross-checks
every single constant before writing Space8E8H54Bell5SftCore.lean.
"""

import json
import re
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/portals_jan01_postmill_sft_glazer/t0_sources")


def load_space8():
    d = json.loads((BASE / "space8-output.json").read_text())["discovery"]
    coords = d["coordinates"]
    assert len(coords) == 26
    # Verify all b_k == 0 and q == 2 (or 1 for origin) -> scale by 2 -> exact int8
    pts2 = []
    for row in coords:
        q = row[0]
        a = row[1:9]
        b = row[9:17]
        assert all(x == 0 for x in b)
        assert all((2 * x) % q == 0 for x in a)
        pts2.append([(2 * x) // q for x in a])
    return pts2, d["edges"]


def load_sphere3d():
    d = json.loads((BASE / "sphere-output.json").read_text())["discovery"]
    coords = d["coordinates"]
    assert len(coords) == 30
    # Verify all coords in (1/4) Z[sqrt 2]^3 -> scale by 4 -> (a0,a1,a2, b0,b1,b2) ints
    pts4 = []
    for row in coords:
        q = row[0]
        assert 4 % q == 0
        mult = 4 // q
        pts4.append([x * mult for x in row[1:7]])
    return pts4, d["edges"]


def build_sphere3d_ref3(edges):
    adj = [set() for _ in range(30)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    col = [-1] * 30
    col[0] = 3
    for i, v in enumerate([4, 14, 20]):
        col[v] = i

    def dfs():
        cands = []
        for v in range(1, 30):
            if col[v] != -1:
                continue
            blocker = {}
            for u in sorted(adj[v]):
                if u != 0 and col[u] != -1 and col[u] not in blocker:
                    blocker[col[u]] = u
            avail = [c for c in range(3) if c not in blocker]
            if not avail:
                return ("node", v, [("forbid", blocker[0]), ("forbid", blocker[1]), ("forbid", blocker[2])])
            cands.append((v, avail, blocker))
        bv, bavail, bblocker = min(cands, key=lambda x: (len(x[1]), -len(adj[x[0]]), x[0]))
        branches = []
        for c in range(3):
            if c in bblocker:
                branches.append(("forbid", bblocker[c]))
            else:
                col[bv] = c
                sub = dfs()
                col[bv] = -1
                branches.append(("sub", sub))
        return ("node", bv, branches)

    return dfs()


def fmt_ref3(node):
    _, v, brs = node
    parts = []
    for b in brs:
        if b[0] == "forbid":
            parts.append(f"(.forbid {b[1]})")
        else:
            parts.append(f"(.sub ({fmt_ref3(b[1])}))")
    return f"Ref3.node {v} {parts[0]} {parts[1]} {parts[2]}"


def load_g449():
    txt = (BASE / "Post-Millennium.Problems/PostMillenniumProblems/Combinatorics/G449.lean").read_text()
    vecs = [[int(x) for x in m.split(",")] for m in re.findall(r'!\[([^\]]+)\]', txt)]
    assert len(vecs) == 449
    assert all(x % 7 == 0 for v in vecs for x in v)
    v7 = [[x // 7 for x in v] for v in vecs]
    upper_adj = [[] for _ in range(449)]
    for i in range(449):
        vi = v7[i]
        for j in range(i + 1, 449):
            vj = v7[j]
            d = [vi[k] - vj[k] for k in range(12)]
            ac = [0] * 12
            for k in range(12):
                dk = d[k]
                if dk:
                    ac[0] += dk * dk
                    for r in range(1, 12 - k):
                        ac[r] += dk * d[k + r]
            s21 = [ac[0]] + [ac[r] for r in range(1, 10)] + [ac[10] - ac[11], ac[11] - ac[10]] + [-ac[21 - m] for m in range(12, 21)]
            for deg in range(20, 11, -1):
                c = s21[deg]
                if c:
                    sh = deg - 12
                    s21[sh] -= c
                    s21[sh + 1] -= c
                    s21[sh + 3] += c
                    s21[sh + 4] += c
                    s21[sh + 6] -= c
                    s21[sh + 8] += c
                    s21[sh + 9] += c
                    s21[sh + 11] -= c
                    s21[sh + 12] -= c
            if s21[0] == 49 and not any(s21[1:12]):
                upper_adj[i].append(j)
    assert sum(len(a) for a in upper_adj) == 2198
    return vecs, v7, upper_adj


def load_h54_bell5():
    all_p = []
    for b in range(2):
        for c in range(3):
            for d in range(4):
                for e in range(5):
                    xs = (0, b, c, d, e)
                    seen = {}
                    norm = tuple(seen.setdefault(x, len(seen)) for x in xs)
                    if norm == xs:
                        all_p.append(xs)
    assert len(all_p) == 52
    p_idx = {p: i for i, p in enumerate(all_p)}

    def norm_rgs(xs):
        seen = {}
        return tuple(seen.setdefault(x, len(seen)) for x in xs)

    f_forget = [p_idx[norm_rgs((p[0], p[1], p[2], p[3], 99))] for p in all_p]
    f_hub = []
    for h in range(3):
        fh = []
        for p in all_p:
            a, b = p[h], p[4]
            lo, hi = (a, b) if a < b else (b, a)
            fh.append(p_idx[norm_rgs([lo if x == hi else x for x in p])])
        f_hub.append(fh)
    return all_p, f_forget, f_hub


def main():
    pts8, edges8 = load_space8()
    pts3, edges3 = load_sphere3d()
    ref3 = build_sphere3d_ref3(edges3)
    ref3_str = fmt_ref3(ref3)
    vecs449, v7_449, upper_adj = load_g449()
    all_p, f_forget, f_hub = load_h54_bell5()

    print(f"space8: {len(pts8)} pts, {len(edges8)} edges")
    print(f"sphere3D: {len(pts3)} pts, {len(edges3)} edges, ref3_str len = {len(ref3_str)} chars")
    print(f"G449: {len(vecs449)} pts, {sum(len(a) for a in upper_adj)} upper edges")
    print(f"Bell5: {len(all_p)} states, forget unique targets = {len(set(f_forget))}")
    for h in range(3):
        print(f"  hub {h} unique targets = {len(set(f_hub[h]))}")


if __name__ == "__main__":
    main()
