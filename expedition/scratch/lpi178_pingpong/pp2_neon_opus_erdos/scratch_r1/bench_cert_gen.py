import math, time
from pathlib import Path

S = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/scratch_r1")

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

def gen_lean_cert(q, s1):
    m, N, adj, edges_of_col = build_2layer(q, s1)
    U = [u for u in range(1, m) if math.gcd(u, m) == 1 and (u * s1) % m == s1 % m]
    orbit_min = {x: min((u * x) % m for u in U) for x in range(1, m)}
    reps = sorted(set(orbit_min.values()))
    min_a = q // 2 if q % 2 == 0 else (q - 1) // 2
    maskA = (1 << m) - 1

    # Precompute bitmask of vertices incompatible with each vertex u (at a given r, only orb differs)
    # Wait: even simpler! In Lean, we DON'T EVEN NEED to run filter_avail at every node if we just precompute:
    # Actually let's check how fast filter_avail is when we store `chosen` as a List Nat and `avail` as a Nat bitmask,
    # and we only filter `avail` by scanning vertices 0..N-1?
    # EVEN FASTER: precompute `compatMask[u][c]`? No, `avail` only needs to filter out vertices whose edge to the NEWLY added vertex v
    # uses a colour in `used'`, OR collides with an earlier edge to `chosen`!
    # Wait: when `v` is added to `chosen`, we can just compute `avail'` by scanning `w` in 0..N-1 where `avail.testBit w`:
    # With 57 or 73 vertices and 1432 / 5846 nodes, let's test the EXACT checker speed in Lean!

    def valid_pair_orb(u, v, r):
        if u < m and v < m:
            if orbit_min[(v - u) % m] < r or orbit_min[(u - v) % m] < r:
                return False
        return True

    def filter_avail(chosen, used_mask, avail_mask, r):
        out = 0
        for w in range(N):
            if not (avail_mask & (1 << w)): continue
            ok = True
            seen = used_mask
            for u in chosen:
                if not valid_pair_orb(u, w, r):
                    ok = False; break
                bit = 1 << adj[u][w]
                if seen & bit:
                    ok = False; break
                seen |= bit
            if ok:
                out |= (1 << w)
        return out

    def try_add_one(chosen, used_mask, v, r):
        um = used_mask
        for u in chosen:
            if not valid_pair_orb(u, v, r): return None
            bit = 1 << adj[u][v]
            if um & bit: return None
            um |= bit
        return chosen + [v], um

    def try_add(chosen, used_mask, avail_mask, u, v, r):
        ch = list(chosen)
        um = used_mask
        if u not in ch:
            res = try_add_one(ch, um, u, r)
            if res is None: return None
            ch, um = res
        if v not in ch:
            res = try_add_one(ch, um, v, r)
            if res is None: return None
            ch, um = res
        if len(ch) > q: return None
        am = avail_mask & ~(1 << u) & ~(1 << v)
        am = filter_avail(ch, um, am, r)
        return ch, um, am

    def build_tree(chosen, used_mask, avail_mask, r):
        k = len(chosen)
        if k == q: raise RuntimeError("FOUND!")
        need = q - k
        if avail_mask.bit_count() < need: return ("ds",)
        nA = sum(1 for u in chosen if u < m)
        if nA + (avail_mask & maskA).bit_count() < min_a: return ("da",)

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
                    if try_add(chosen, used_mask, avail_mask, u, v, r) is not None:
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
            res = try_add(chosen, used_mask, cur_am, u, v, r)
            if res is None: continue
            sub = build_tree(res[0], res[1], res[2], r)
            kids.append(sub)
            if u_ch and not v_ch:
                cur_am &= ~(1 << v)
            elif v_ch and not u_ch:
                cur_am &= ~(1 << u)
        return ("br", best_c, kids)

    def fmt(t):
        if t[0] == "ds": return ".ds"
        if t[0] == "da": return ".da"
        if t[0] == "dc": return f".dc {t[1]}"
        return f".br {t[1]} [" + ",".join(fmt(k) for k in t[2]) + "]"

    out_defs = []
    for r in reps:
        init_am = ((1 << N) - 1) & ~(1 << 0) & ~(1 << r)
        res = try_add([], 0, init_am, 0, r, r)
        if res is None: continue
        t = build_tree(res[0], res[1], res[2], r)
        out_defs.append((r, fmt(t)))
    return m, N, U, edges_of_col, out_defs

def emit_file(q, s1, out_path):
    m, N, U, edges_of_col, out_defs = gen_lean_cert(q, s1)
    min_a = q // 2 if q % 2 == 0 else (q - 1) // 2
    maskA = (1 << m) - 1
    lines = []
    lines.append("inductive Cert where | ds | da | dc (c : Nat) | br (c : Nat) (kids : List Cert)")
    lines.append("")
    lines.append(f"def col{q} (u v : Nat) : Nat :=")
    lines.append(f"  if u == {2*m} then if v < {m} then (2 * v) % {m} else (2 * (v - {m}) + {s1}) % {m}")
    lines.append(f"  else if v == {2*m} then if u < {m} then (2 * u) % {m} else (2 * (u - {m}) + {s1}) % {m}")
    lines.append(f"  else if u < {m} then if v < {m} then (u + v) % {m} else (u + (v - {m})) % {m}")
    lines.append(f"  else if v < {m} then ((u - {m}) + v) % {m} else ((u - {m}) + (v - {m}) + {s1}) % {m}")
    lines.append("")
    # Orbit min as a fast precomputed flat lookup or Nat expr:
    # Even faster: precompute for each r a bitmask orbOk[r][u] of Layer-0 vertices v compatible with u!
    # WAIT A SECOND!! Precomputing orbOk is just calling orbitMin! With Nat.ble and 6 units, let's check orbitMin directly:
    omin_expr = "min (x % " + str(m) + ")"
    cur = f"(x % {m})"
    for u in U[1:]:
        cur = f"(Nat.min {cur} (({u} * x) % {m}))"
    lines.append(f"def orbMin{q} (x : Nat) : Nat := {cur}")
    lines.append(f"def validOrb{q} (r u v : Nat) : Bool :=")
    lines.append(f"  if u < {m} && v < {m} then r ≤ orbMin{q} ((v + {m} - u) % {m}) && r ≤ orbMin{q} ((u + {m} - v) % {m}) else true")
    lines.append("")
    lines.append("def popcountAux : Nat → Nat → Nat")
    lines.append("  | 0, _ => 0")
    lines.append("  | n + 1, mask => (if mask.testBit n then 1 else 0) + popcountAux n mask")
    lines.append(f"def popcount{q} (mask : Nat) : Nat := popcountAux {N} mask")
    lines.append("")
    lines.append(f"def addOne{q} (r v : Nat) : List Nat → Nat → Option (List Nat × Nat)")
    lines.append("  | [], um => some ([v], um)")
    lines.append("  | u :: us, um =>")
    lines.append(f"    if !validOrb{q} r u v then none")
    lines.append("    else")
    lines.append(f"      let c := col{q} u v")
    lines.append("      if um.testBit c then none")
    lines.append(f"      else match addOne{q} r v us (um ||| (1 <<< c)) with")
    lines.append("        | none => none")
    lines.append("        | some (ch', um') => some (u :: ch', um')")
    lines.append("")
    lines.append(f"def compatW{q} (r w : Nat) : List Nat → Nat → Bool")
    lines.append("  | [], _ => true")
    lines.append("  | u :: us, seen =>")
    lines.append(f"    if !validOrb{q} r u w then false")
    lines.append("    else")
    lines.append(f"      let c := col{q} u w")
    lines.append("      if seen.testBit c then false")
    lines.append(f"      else compatW{q} r w us (seen ||| (1 <<< c))")
    lines.append("")
    lines.append(f"def filterAvailAux{q} (r : Nat) (ch : List Nat) (um am : Nat) : Nat → Nat")
    lines.append("  | 0 => 0")
    lines.append("  | w + 1 =>")
    lines.append(f"    let rest := filterAvailAux{q} r ch um am w")
    lines.append(f"    if am.testBit w && compatW{q} r w ch um then rest ||| (1 <<< w) else rest")
    lines.append("")
    lines.append(f"def tryAdd{q} (r u v : Nat) (ch : List Nat) (um am : Nat) : Option (List Nat × Nat × Nat) :=")
    lines.append("  let step1 : Option (List Nat × Nat) :=")
    lines.append(f"    if ch.elem u then some (ch, um) else addOne{q} r u ch um")
    lines.append("  match step1 with")
    lines.append("  | none => none")
    lines.append("  | some (ch1, um1) =>")
    lines.append("    let step2 : Option (List Nat × Nat) :=")
    lines.append(f"      if ch1.elem v then some (ch1, um1) else addOne{q} r v ch1 um1")
    lines.append("    match step2 with")
    lines.append("    | none => none")
    lines.append("    | some (ch2, um2) =>")
    lines.append(f"      if ch2.length > {q} then none")
    lines.append("      else")
    lines.append("        let am1 := am &&& (~~~(1 <<< u)) &&& (~~~(1 <<< v))")
    lines.append(f"        some (ch2, um2, filterAvailAux{q} r ch2 um2 am1 {N})")
    lines.append("")
    # Explicit edges of each colour c (just a match c => [(u,v), ...])
    lines.append(f"def edgesOfCol{q} (c : Nat) : List (Nat × Nat) :=")
    lines.append("  match c with")
    for c in range(m):
        es = ", ".join(f"({u},{v})" for u, v in edges_of_col[c])
        lines.append(f"  | {c} => [{es}]")
    lines.append("  | _ => []")
    lines.append("")
    lines.append(f"def countA{q} : List Nat → Nat")
    lines.append("  | [] => 0")
    lines.append(f"  | u :: us => (if u < {m} then 1 else 0) + countA{q} us")
    lines.append("")
    lines.append(f"def checkEdges{q} (r : Nat) (ch : List Nat) (um : Nat)")
    lines.append("    (checkSub : List Nat → Nat → Nat → Cert → Bool) :")
    lines.append("    List (Nat × Nat) → Nat → List Cert → Bool")
    lines.append("  | [], _, [] => true")
    lines.append("  | [], _, _ :: _ => false")
    lines.append("  | (u, v) :: es, curAm, kids =>")
    lines.append("    let uCh := ch.elem u")
    lines.append("    let vCh := ch.elem v")
    lines.append("    if !(uCh || curAm.testBit u) || !(vCh || curAm.testBit v) then")
    lines.append(f"      checkEdges{q} r ch um checkSub es curAm kids")
    lines.append("    else")
    lines.append(f"      match tryAdd{q} r u v ch um curAm with")
    lines.append(f"      | none => checkEdges{q} r ch um checkSub es curAm kids")
    lines.append("      | some (ch', um', am') =>")
    lines.append("        match kids with")
    lines.append("        | [] => false")
    lines.append("        | sub :: rest =>")
    lines.append("          if !checkSub ch' um' am' sub then false")
    lines.append("          else")
    lines.append("            let nextAm :=")
    lines.append("              if uCh && !vCh then curAm &&& (~~~(1 <<< v))")
    lines.append("              else if vCh && !uCh then curAm &&& (~~~(1 <<< u))")
    lines.append("              else curAm")
    lines.append(f"            checkEdges{q} r ch um checkSub es nextAm rest")
    lines.append("")
    lines.append(f"def checkCert{q} (r : Nat) (ch : List Nat) (um am : Nat) : Cert → Bool")
    lines.append(f"  | .ds => ch.length + popcount{q} am < {q}")
    lines.append(f"  | .da => countA{q} ch + popcount{q} (am &&& {maskA}) < {min_a}")
    lines.append("  | .dc c =>")
    lines.append(f"    c < {m} && !(um.testBit c) &&")
    lines.append(f"    checkEdges{q} r ch um (fun _ _ _ _ => false) (edgesOfCol{q} c) am []")
    lines.append("  | .br c kids =>")
    lines.append(f"    c < {m} && !(um.testBit c) &&")
    lines.append(f"    checkEdges{q} r ch um (checkCert{q} r) (edgesOfCol{q} c) am kids")
    lines.append("")
    full_mask = (1 << N) - 1
    for r, tstr in out_defs:
        lines.append(f"def cert{q}_{r} : Cert := {tstr}")
        lines.append(f"def checkRep{q}_{r} : Bool :=")
        lines.append(f"  match tryAdd{q} {r} 0 {r} [] 0 ({full_mask} &&& (~~~1) &&& (~~~(1 <<< {r}))) with")
        lines.append("  | none => true")
        lines.append(f"  | some (ch, um, am) => checkCert{q} {r} ch um am cert{q}_{r}")
        lines.append(f"theorem ok{q}_{r} : checkRep{q}_{r} = true := by decide +kernel")
        lines.append("")
    Path(out_path).write_text("\n".join(lines))
    print(f"Wrote {out_path} ({Path(out_path).stat().st_size} bytes)")

emit_file(8, 7, S / "bench_cert_k8.lean")
emit_file(9, 9, S / "bench_cert_k9.lean")
