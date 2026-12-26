import math
from pathlib import Path

W = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/work")
OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp2_neon_opus_erdos/studies/erdos-811-rainbow-cliques-conjecture/Erdos811CertCore.lean")

def load_witness(fname):
    return [list(map(int, line.split())) for line in (W / fname).read_text().splitlines() if line.strip()]

def build_2layer(q, s1):
    m = q * (q - 1) // 2
    N = 2 * m + 1
    adj = [[0]*N for _ in range(N)]
    edges_of_col = [[] for _ in range(m)]
    for x in range(m):
        for y in range(m):
            if x != y:
                adj[x][y] = (x + y) % m
                adj[m+x][m+y] = (x + y + s1) % m
            adj[x][m+y] = adj[m+y][x] = (x + y) % m
        adj[x][2*m] = adj[2*m][x] = (2*x) % m
        adj[m+x][2*m] = adj[2*m][m+x] = (2*x + s1) % m
    for u in range(N):
        for v in range(u + 1, N):
            edges_of_col[adj[u][v]].append((u, v))
    return m, N, adj, edges_of_col

def gen_cert_generic(q, m, N, adj, edges_of_col, min_a, orb_ok_fn, init_vs):
    maskA = (1 << m) - 1 if min_a > 0 else 0

    def filter_avail(chosen, used_mask, avail_mask):
        out = 0
        for w in range(N):
            if not (avail_mask & (1 << w)): continue
            ok = True
            seen = used_mask
            for u in chosen:
                if not orb_ok_fn(u, w):
                    ok = False; break
                bit = 1 << adj[u][w]
                if seen & bit:
                    ok = False; break
                seen |= bit
            if ok:
                out |= (1 << w)
        return out

    def try_add_one(chosen, used_mask, v):
        um = used_mask
        for u in chosen:
            if not orb_ok_fn(u, v): return None
            bit = 1 << adj[u][v]
            if um & bit: return None
            um |= bit
        return chosen + [v], um

    def try_add(chosen, used_mask, avail_mask, u, v):
        ch = list(chosen)
        um = used_mask
        if u not in ch:
            res = try_add_one(ch, um, u)
            if res is None: return None
            ch, um = res
        if v not in ch:
            res = try_add_one(ch, um, v)
            if res is None: return None
            ch, um = res
        if len(ch) > q: return None
        am = avail_mask & ~(1 << u) & ~(1 << v)
        return ch, um, am

    def build_tree(chosen, used_mask, avail_mask):
        k = len(chosen)
        if k == q: raise RuntimeError("FOUND RAINBOW!")
        need = q - k
        # Check filtered avail only for leaf pruning / MRV
        f_am = filter_avail(chosen, used_mask, avail_mask)
        if f_am.bit_count() < need: return ("ds",)
        if min_a > 0:
            nA = sum(1 for u in chosen if u < m)
            if nA + (f_am & maskA).bit_count() < min_a: return ("da",)

        in_ch = set(chosen)
        best_c = -1
        best_cnt = 10**9
        for c in range(m):
            if used_mask & (1 << c): continue
            cnt = 0
            for u, v in edges_of_col[c]:
                u_ok = (u in in_ch) or bool(avail_mask & (1 << u))
                v_ok = (v in in_ch) or bool(avail_mask & (1 << v))
                if u_ok and v_ok:
                    if try_add(chosen, used_mask, avail_mask, u, v) is not None:
                        cnt += 1
            if cnt == 0:
                return ("dc", c)
            if cnt < best_cnt:
                best_cnt = cnt
                best_c = c
                if cnt == 1: break

        kids = []
        cur_am = avail_mask
        for u, v in edges_of_col[best_c]:
            u_ch, v_ch = (u in in_ch), (v in in_ch)
            u_ok = u_ch or bool(cur_am & (1 << u))
            v_ok = v_ch or bool(cur_am & (1 << v))
            if not (u_ok and v_ok): continue
            res = try_add(chosen, used_mask, cur_am, u, v)
            if res is None: continue
            sub = build_tree(res[0], res[1], res[2])
            kids.append(sub)
            if u_ch and not v_ch:
                cur_am &= ~(1 << v)
            elif v_ch and not u_ch:
                cur_am &= ~(1 << u)
        return ("br", best_c, kids)

    full_am = (1 << N) - 1
    if not init_vs:
        return build_tree([], 0, full_am)
    ch, um, am = [], 0, full_am
    for v in init_vs:
        res = try_add_one(ch, um, v)
        if res is None: return None
        ch, um = res
        am &= ~(1 << v)
    return build_tree(ch, um, am)

def fmt(t):
    if t[0] == "ds": return ".ds"
    if t[0] == "da": return ".da"
    if t[0] == "dc": return f".dc {t[1]}"
    return f".br {t[1]} [" + ",".join(fmt(k) for k in t[2]) + "]"

def pack_rows_bst(name, rows):
    # Balanced binary search tree lookup on row u, packed base-16 row Nat!
    N = len(rows)
    vals = [sum(c * (16 ** v) for v, c in enumerate(r)) for r in rows]
    def bst(lo, hi):
        if lo == hi:
            return str(vals[lo])
        mid = (lo + hi) // 2
        return f"(if u ≤ {mid} then {bst(lo, mid)} else {bst(mid+1, hi)})"
    return f"def {name}Row (u : Nat) : Nat :=\n  {bst(0, N - 1)}\ndef {name} (u v : Nat) : Nat := ({name}Row u / (16 ^ v)) % 16"

# 1. K4 and K5 witnesses!
w4 = load_witness("witness_K4_N13.txt")
e4 = [[] for _ in range(6)]
for u in range(13):
    for v in range(u+1, 13): e4[w4[u][v]].append((u, v))
cert4 = gen_cert_generic(4, 6, 13, w4, e4, 0, lambda u, v: True, [])

w5 = load_witness("witness_K5_N21.txt")
e5 = [[] for _ in range(10)]
for u in range(21):
    for v in range(u+1, 21): e5[w5[u][v]].append((u, v))
cert5 = gen_cert_generic(5, 10, 21, w5, e5, 0, lambda u, v: True, [])

# 2. K8 (m=28, s1=7) and K9 (m=36, s1=9)
def gen_2layer_certs(q, s1):
    m, N, adj, edges = build_2layer(q, s1)
    U = [u for u in range(1, m) if math.gcd(u, m) == 1 and (u * s1) % m == s1 % m]
    orbit_min = {x: min((u * x) % m for u in U) for x in range(1, m)}
    reps = sorted(set(orbit_min.values()))
    min_a = q // 2 if q % 2 == 0 else (q - 1) // 2
    out = []
    for r in reps:
        if orbit_min[(m - r) % m] < r:
            continue
        omask = 0
        for d in range(1, m):
            if orbit_min[d] >= r:
                omask |= (1 << d)
        def orb_ok(u, v, om=omask):
            if u < m and v < m:
                return bool(om & (1 << ((v - u) % m))) and bool(om & (1 << ((u - v) % m)))
            return True
        t = gen_cert_generic(q, m, N, adj, edges, min_a, orb_ok, [0, r])
        assert t is not None
        out.append((r, omask, t))
    return m, N, U, edges, out

m8, N8, U8, e8, certs8 = gen_2layer_certs(8, 7)
m9, N9, U9, e9, certs9 = gen_2layer_certs(9, 9)

def count_nodes(t):
    return 1 + (sum(count_nodes(k) for k in t[2]) if t[0] == "br" else 0)

print(f"Cert nodes: K4={count_nodes(cert4)}, K5={count_nodes(cert5)}, K8={sum(count_nodes(t) for _,_,t in certs8)}, K9={sum(count_nodes(t) for _,_,t in certs9)}")

lines = []
lines.append("/-!")
lines.append("# Pure-`Init` Kernel Certificates for Erdős Problem #811 ($q \\in \\{4, 5, 8, 9\\}$)")
lines.append("")
lines.append("Self-contained `Init`-only Lean 4.36.0 definitions and pure-kernel (`decide +kernel`)")
lines.append("colour-driven exact-cover refutation certificates establishing:")
lines.append("- Explicit balanced 6-colouring of $K_{13}$ avoiding rainbow $K_4$,")
lines.append("- Explicit balanced 10-colouring of $K_{21}$ avoiding rainbow $K_5$,")
lines.append("- Zero rainbow $K_8$ in the 2-layer sum colouring $C_{28, 7}$ of $K_{57}$,")
lines.append("- Zero rainbow $K_9$ in the 2-layer sum colouring $C_{36, 9}$ of $K_{73}$.")
lines.append("-/")
lines.append("")
lines.append("namespace Erdos811CertCore")
lines.append("")
lines.append("/-- Colour-driven refutation certificate tree for rainbow $K_q$-freeness. -/")
lines.append("inductive Cert where")
lines.append("  | ds : Cert")
lines.append("  | da : Cert")
lines.append("  | dc (c : Nat) : Cert")
lines.append("  | br (c : Nat) (kids : List Cert) : Cert")
lines.append("")
lines.append("def clearBit (mask v : Nat) : Nat :=")
lines.append("  if mask.testBit v then mask - (1 <<< v) else mask")
lines.append("")
lines.append("def popcountAux : Nat → Nat → Nat")
lines.append("  | 0, _ => 0")
lines.append("  | n + 1, mask => (if mask.testBit n then 1 else 0) + popcountAux n mask")
lines.append("")
lines.append("def countAAux (m : Nat) : List Nat → Nat")
lines.append("  | [] => 0")
lines.append("  | u :: us => (if u < m then 1 else 0) + countAAux m us")
lines.append("")
lines.append("/-- Generic two-layer sum colouring $C_{m, s_1}$ on $\\{0, \\dots, 2m\\}$. -/")
lines.append("def col2Layer (m s1 u v : Nat) : Nat :=")
lines.append("  if u == 2 * m then")
lines.append("    if v < m then (2 * v) % m else (2 * (v - m) + s1) % m")
lines.append("  else if v == 2 * m then")
lines.append("    if u < m then (2 * u) % m else (2 * (u - m) + s1) % m")
lines.append("  else if u < m then")
lines.append("    if v < m then (u + v) % m else (u + (v - m)) % m")
lines.append("  else")
lines.append("    if v < m then ((u - m) + v) % m else ((u - m) + (v - m) + s1) % m")
lines.append("")
lines.append("/-- Fast bitmask check for layer-0 minimum-orbit-difference canonicalization. -/")
lines.append("def validOrbMask (m omask u v : Nat) : Bool :=")
lines.append("  if u < m && v < m then")
lines.append("    omask.testBit ((v + m - u) % m) && omask.testBit ((u + m - v) % m)")
lines.append("  else true")
lines.append("")
lines.append("def addOne (col : Nat → Nat → Nat) (orbOk : Nat → Nat → Bool) (v : Nat) :")
lines.append("    List Nat → Nat → Option (List Nat × Nat)")
lines.append("  | [], um => some ([v], um)")
lines.append("  | u :: us, um =>")
lines.append("    if !orbOk u v then none")
lines.append("    else")
lines.append("      let c := col u v")
lines.append("      if um.testBit c then none")
lines.append("      else match addOne col orbOk v us (um ||| (1 <<< c)) with")
lines.append("        | none => none")
lines.append("        | some (ch', um') => some (u :: ch', um')")
lines.append("")
lines.append("def compatW (col : Nat → Nat → Nat) (orbOk : Nat → Nat → Bool) (w : Nat) :")
lines.append("    List Nat → Nat → Bool")
lines.append("  | [], _ => true")
lines.append("  | u :: us, seen =>")
lines.append("    if !orbOk u w then false")
lines.append("    else")
lines.append("      let c := col u w")
lines.append("      if seen.testBit c then false")
lines.append("      else compatW col orbOk w us (seen ||| (1 <<< c))")
lines.append("")
lines.append("def filterAvailAux (col : Nat → Nat → Nat) (orbOk : Nat → Nat → Bool)")
lines.append("    (ch : List Nat) (um am : Nat) : Nat → Nat")
lines.append("  | 0 => 0")
lines.append("  | w + 1 =>")
lines.append("    let rest := filterAvailAux col orbOk ch um am w")
lines.append("    if am.testBit w && compatW col orbOk w ch um then rest ||| (1 <<< w) else rest")
lines.append("")
lines.append("def tryAdd (q : Nat) (col : Nat → Nat → Nat) (orbOk : Nat → Nat → Bool)")
lines.append("    (u v : Nat) (ch : List Nat) (chm um am : Nat) : Option (List Nat × Nat × Nat × Nat) :=")
lines.append("  let step1 : Option (List Nat × Nat × Nat) :=")
lines.append("    if chm.testBit u then some (ch, chm, um)")
lines.append("    else match addOne col orbOk u ch um with")
lines.append("      | none => none")
lines.append("      | some (ch1, um1) => some (ch1, chm ||| (1 <<< u), um1)")
lines.append("  match step1 with")
lines.append("  | none => none")
lines.append("  | some (ch1, chm1, um1) =>")
lines.append("    let step2 : Option (List Nat × Nat × Nat) :=")
lines.append("      if chm1.testBit v then some (ch1, chm1, um1)")
lines.append("      else match addOne col orbOk v ch1 um1 with")
lines.append("        | none => none")
lines.append("        | some (ch2, um2) => some (ch2, chm1 ||| (1 <<< v), um2)")
lines.append("    match step2 with")
lines.append("    | none => none")
lines.append("    | some (ch2, chm2, um2) =>")
lines.append("      if ch2.length > q then none")
lines.append("      else some (ch2, chm2, um2, clearBit (clearBit am u) v)")
lines.append("")
lines.append("def checkEdges (q : Nat) (col : Nat → Nat → Nat) (orbOk : Nat → Nat → Bool)")
lines.append("    (ch : List Nat) (chm um : Nat)")
lines.append("    (subCheck : List Nat → Nat → Nat → Nat → Cert → Bool) :")
lines.append("    List (Nat × Nat) → Nat → List Cert → Bool")
lines.append("  | [], _, [] => true")
lines.append("  | [], _, _ :: _ => false")
lines.append("  | (u, v) :: es, curAm, kids =>")
lines.append("    let uCh := chm.testBit u")
lines.append("    let vCh := chm.testBit v")
lines.append("    if !(uCh || curAm.testBit u) || !(vCh || curAm.testBit v) then")
lines.append("      checkEdges q col orbOk ch chm um subCheck es curAm kids")
lines.append("    else")
lines.append("      match tryAdd q col orbOk u v ch chm um curAm with")
lines.append("      | none => checkEdges q col orbOk ch chm um subCheck es curAm kids")
lines.append("      | some (ch', chm', um', am') =>")
lines.append("        match kids with")
lines.append("        | [] => false")
lines.append("        | sub :: rest =>")
lines.append("          if !subCheck ch' chm' um' am' sub then false")
lines.append("          else")
lines.append("            let nextAm :=")
lines.append("              if uCh && !vCh then clearBit curAm v")
lines.append("              else if vCh && !uCh then clearBit curAm u")
lines.append("              else curAm")
lines.append("            checkEdges q col orbOk ch chm um subCheck es nextAm rest")
lines.append("")
lines.append("def checkCert (q m N minA : Nat) (col : Nat → Nat → Nat) (orbOk : Nat → Nat → Bool)")
lines.append("    (edgesOfCol : Nat → List (Nat × Nat)) :")
lines.append("    Nat → List Nat → Nat → Nat → Nat → Cert → Bool")
lines.append("  | 0, _, _, _, _, _ => false")
lines.append("  | _ + 1, ch, _, um, am, .ds =>")
lines.append("    ch.length + popcountAux N (filterAvailAux col orbOk ch um am N) < q")
lines.append("  | _ + 1, ch, _, um, am, .da =>")
lines.append("    let maskA := (1 <<< m) - 1")
lines.append("    countAAux m ch + popcountAux N ((filterAvailAux col orbOk ch um am N) &&& maskA) < minA")
lines.append("  | _ + 1, ch, chm, um, am, .dc c =>")
lines.append("    c < m && !(um.testBit c) &&")
lines.append("    checkEdges q col orbOk ch chm um (fun _ _ _ _ _ => false) (edgesOfCol c) am []")
lines.append("  | fuel + 1, ch, chm, um, am, .br c kids =>")
lines.append("    c < m && !(um.testBit c) &&")
lines.append("    checkEdges q col orbOk ch chm um (checkCert q m N minA col orbOk edgesOfCol fuel) (edgesOfCol c) am kids")
lines.append("")
lines.append("/-- Generic checkers for symmetry, range, balancedness, and edge-list completeness. -/")
lines.append("def allPairsLt (N : Nat) (P : Nat → Nat → Bool) : Bool :=")
lines.append("  (List.range N).all fun u => (List.range N).all fun v => if u < v then P u v else true")
lines.append("")
lines.append("def checkColValid (N m : Nat) (col : Nat → Nat → Nat) : Bool :=")
lines.append("  (List.range N).all fun u => (List.range N).all fun v =>")
lines.append("    if u == v then true else col u v == col v u && col u v < m")
lines.append("")
lines.append("def checkBalancedDeg (N m deg : Nat) (col : Nat → Nat → Nat) : Bool :=")
lines.append("  (List.range N).all fun u => (List.range m).all fun c =>")
lines.append("    ((List.range N).filter fun v => v != u && col u v == c).length == deg")
lines.append("")
lines.append("def checkEdgesComplete (N : Nat) (col : Nat → Nat → Nat) (edgesOfCol : Nat → List (Nat × Nat)) : Bool :=")
lines.append("  allPairsLt N fun u v => (edgesOfCol (col u v)).elem (u, v)")
lines.append("")

# Emit K4
lines.append("/-! ### Explicit Balanced 6-Colouring of $K_{13}$ Avoiding Rainbow $K_4$ -/")
lines.append(pack_rows_bst("colK4", w4))
lines.append("def edgesOfCol4 (c : Nat) : List (Nat × Nat) :=")
lines.append("  match c with")
for c in range(6):
    lines.append(f"  | {c} => [" + ", ".join(f"({u},{v})" for u, v in e4[c]) + "]")
lines.append("  | _ => []")
lines.append(f"def certK4 : Cert := {fmt(cert4)}")
lines.append("theorem k4_col_valid : checkColValid 13 6 colK4 = true := by decide +kernel")
lines.append("theorem k4_balanced : checkBalancedDeg 13 6 2 colK4 = true := by decide +kernel")
lines.append("theorem k4_edges_complete : checkEdgesComplete 13 colK4 edgesOfCol4 = true := by decide +kernel")
lines.append(f"theorem k4_cert_ok : checkCert 4 6 13 0 colK4 (fun _ _ => true) edgesOfCol4 6 [] 0 0 {(1<<13)-1} certK4 = true := by decide +kernel")
lines.append("")

# Emit K5
lines.append("/-! ### Explicit Balanced 10-Colouring of $K_{21}$ Avoiding Rainbow $K_5$ -/")
lines.append(pack_rows_bst("colK5", w5))
lines.append("def edgesOfCol5 (c : Nat) : List (Nat × Nat) :=")
lines.append("  match c with")
for c in range(10):
    lines.append(f"  | {c} => [" + ", ".join(f"({u},{v})" for u, v in e5[c]) + "]")
lines.append("  | _ => []")
lines.append(f"def certK5 : Cert := {fmt(cert5)}")
lines.append("theorem k5_col_valid : checkColValid 21 10 colK5 = true := by decide +kernel")
lines.append("theorem k5_balanced : checkBalancedDeg 21 10 2 colK5 = true := by decide +kernel")
lines.append("theorem k5_edges_complete : checkEdgesComplete 21 colK5 edgesOfCol5 = true := by decide +kernel")
lines.append(f"theorem k5_cert_ok : checkCert 5 10 21 0 colK5 (fun _ _ => true) edgesOfCol5 7 [] 0 0 {(1<<21)-1} certK5 = true := by decide +kernel")
lines.append("")

# Emit K8 and K9
for q, s1, m, N, U, edges, certs in [
    (8, 7, m8, N8, U8, e8, certs8),
    (9, 9, m9, N9, U9, e9, certs9),
]:
    min_a = q // 2 if q % 2 == 0 else (q - 1) // 2
    lines.append(f"/-! ### Two-Layer Sum Colouring $C_{{{m}, {s1}}}$ of $K_{{{N}}}$ Avoiding Rainbow $K_{{{q}}}$ -/")
    cur = f"(x % {m})"
    for u in U[1:]:
        cur = f"(Nat.min {cur} (({u} * x) % {m}))"
    lines.append(f"def orbMin{m} (x : Nat) : Nat := {cur}")
    lines.append(f"def edgesOfCol{q} (c : Nat) : List (Nat × Nat) :=")
    lines.append("  match c with")
    for c in range(m):
        lines.append(f"  | {c} => [" + ", ".join(f"({u},{v})" for u, v in edges[c]) + "]")
    lines.append("  | _ => []")
    lines.append(f"theorem k{q}_edges_complete : checkEdgesComplete {N} (col2Layer {m} {s1}) edgesOfCol{q} = true := by decide +kernel")
    full_m = (1 << N) - 1
    for r, omask, t in certs:
        lines.append(f"def orbMask{q}_{r} : Nat := {omask}")
        lines.append(f"theorem k{q}_orbMask_{r}_spec : ((List.range {m}).all fun d => if d == 0 then true else orbMask{q}_{r}.testBit d == decide ({r} ≤ orbMin{m} d)) = true := by decide +kernel")
        lines.append(f"def certK{q}_{r} : Cert := {fmt(t)}")
        lines.append(f"def checkRepK{q}_{r} : Bool :=")
        lines.append(f"  match tryAdd {q} (col2Layer {m} {s1}) (validOrbMask {m} orbMask{q}_{r}) 0 {r} [] 0 0 {full_m} with")
        lines.append("  | none => true")
        lines.append(f"  | some (ch, chm, um, am) => checkCert {q} {m} {N} {min_a} (col2Layer {m} {s1}) (validOrbMask {m} orbMask{q}_{r}) edgesOfCol{q} 10 ch chm um am certK{q}_{r}")
        lines.append(f"theorem k{q}_cert_{r}_ok : checkRepK{q}_{r} = true := by decide +kernel")
    lines.append("")

lines.append("end Erdos811CertCore")
OUT.write_text("\n".join(lines) + "\n")
print(f"Wrote {OUT} ({OUT.stat().st_size} bytes)")
