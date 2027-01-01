"""Generator (scratch only, outside git repo) that emits:
1. Space8E8H54Bell5SftCore.lean (75 pure-Init Lean 4.37.1 public theorems)
2. check_axioms.lean (#print axioms for all 75 public theorems)
into studies/space8-e8-h54-bell5-sft-probe/ of the staged Foundation-0/math0 clone.
"""

import itertools
import json
import re
from pathlib import Path

T0 = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/portals_jan01_postmill_sft_glazer/t0_sources")
OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0-space8-e8-h54-bell5-sft-probe-lean4/studies/space8-e8-h54-bell5-sft-probe")


def load_space8():
    d = json.loads((T0 / "space8-output.json").read_text())["discovery"]
    coords = d["coordinates"]
    pts2 = [[(2 * x) // row[0] for x in row[1:9]] for row in coords]
    edges = d["edges"]
    return pts2, edges


def load_sphere3d():
    d = json.loads((T0 / "sphere-output.json").read_text())["discovery"]
    coords = d["coordinates"]
    pts4 = [[x * (4 // row[0]) for x in row[1:7]] for row in coords]
    edges = d["edges"]
    return pts4, edges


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
        bv, _, bblocker = min(cands, key=lambda x: (len(x[1]), -len(adj[x[0]]), x[0]))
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


def fmt_ref3(node, indent=2):
    _, v, brs = node
    if all(b[0] == "forbid" for b in brs):
        return f"Ref3.node {v} (.forbid {brs[0][1]}) (.forbid {brs[1][1]}) (.forbid {brs[2][1]})"
    pad = " " * indent
    lines = [f"Ref3.node {v}"]
    for b in brs:
        if b[0] == "forbid":
            lines.append(f"{pad}(.forbid {b[1]})")
        else:
            sub = fmt_ref3(b[1], indent + 2)
            lines.append(f"{pad}(.sub ({sub}))")
    return "\n".join(lines)


def load_g449():
    txt = (T0 / "Post-Millennium.Problems/PostMillenniumProblems/Combinatorics/G449.lean").read_text()
    vecs = [[int(x) for x in m.split(",")] for m in re.findall(r'!\[([^\]]+)\]', txt)]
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


def fmt_int(x):
    return f"({x})" if x < 0 else str(x)


def fmt_vec8(v):
    return "⟨" + ", ".join(str(x) for x in v) + "⟩"


def fmt_vec12(v):
    return "⟨" + ", ".join(str(x) for x in v) + "⟩"


def gen_vec52_map(name, mapping):
    pre = [[] for _ in range(52)]
    for src, dst in enumerate(mapping):
        pre[dst].append(src)
    lines = [f"def {name} (v : Vec52) : Vec52 where"]
    for dst in range(52):
        srcs = pre[dst]
        if not srcs:
            expr = "0"
        else:
            expr = " + ".join(f"v.s{s}" for s in srcs)
        lines.append(f"  s{dst} := {expr}")
    return "\n".join(lines)


def build_f43_quad_witness(r, r_inv):
    # a_k = r^k % 43, b_k = r_inv^k % 43
    a = [pow(r, k, 43) for k in range(12)]
    b = [pow(r_inv, k, 43) for k in range(12)]
    # Check: a_i * b_i - 1 = 43 * q_ii; for i < j: (a_i*b_j + a_j*b_i) - (a_{j-i} + b_{j-i}) = 43 * q_ij
    terms = []
    for i in range(12):
        diff = a[i] * b[i] - 1
        assert diff % 43 == 0
        q = diff // 43
        if q != 0:
            terms.append(f"{fmt_int(q)} * (d.c{i} * d.c{i})")
    for i in range(12):
        for j in range(i + 1, 12):
            k = j - i
            diff = (a[i] * b[j] + a[j] * b[i]) - (a[k] + b[k])
            assert diff % 43 == 0
            q = diff // 43
            if q != 0:
                terms.append(f"{fmt_int(q)} * (d.c{i} * d.c{j})")
    return a, b, " + ".join(terms)


def build_f43_lin_witness(r, r_inv):
    # Exact symbolic reduction of ac0..ac11 -> rem0..rem11 mod Phi_42(x)
    # Express rem_m as linear combination of ac_0..ac_11
    # s21[0] = ac[0], s21[1..9] = ac[1..9], s21[10] = ac[10]-ac[11], s21[11] = ac[11]-ac[10], s21[12..20] = -ac[9..1]
    coeffs = [[0] * 12 for _ in range(21)]
    coeffs[0][0] = 1
    for m in range(1, 10):
        coeffs[m][m] = 1
    coeffs[10][10] = 1
    coeffs[10][11] = -1
    coeffs[11][11] = 1
    coeffs[11][10] = -1
    for m in range(12, 21):
        coeffs[m][21 - m] = -1
    for deg in range(20, 11, -1):
        sh = deg - 12
        cvec = list(coeffs[deg])
        for k in range(12):
            c = cvec[k]
            if c:
                coeffs[sh][k] -= c
                coeffs[sh + 1][k] -= c
                coeffs[sh + 3][k] += c
                coeffs[sh + 4][k] += c
                coeffs[sh + 6][k] -= c
                coeffs[sh + 8][k] += c
                coeffs[sh + 9][k] += c
                coeffs[sh + 11][k] -= c
                coeffs[sh + 12][k] -= c
    a = [pow(r, k, 43) for k in range(12)]
    b = [pow(r_inv, k, 43) for k in range(12)]
    # dot(a, rem) = sum_k L_k * ac_k
    L = [sum(a[m] * coeffs[m][k] for m in range(12)) for k in range(12)]
    target = [1] + [a[k] + b[k] for k in range(1, 12)]
    q_lin = []
    for k in range(12):
        diff = L[k] - target[k]
        assert diff % 43 == 0, f"k={k}, diff={diff}"
        q_lin.append(diff // 43)
    return coeffs[:12], q_lin


def generate_all():
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    pts8, edges8 = load_space8()
    pts3, edges3 = load_sphere3d()
    ref3 = build_sphere3d_ref3(edges3)
    ref3_lean = fmt_ref3(ref3, indent=4)
    vecs449, v7_449, upper_adj449 = load_g449()
    all_p, f_forget, f_hub = load_h54_bell5()

    # Format space8 points
    space8_pts_lean = ",\n  ".join(fmt_vec8(v) for v in pts8)

    # Format sphere3D points
    sphere3_pts_lean = ",\n  ".join(
        f"⟨{v[0]}, {v[1]}, {v[2]}, {v[3]}, {v[4]}, {v[5]}⟩" for v in pts3
    )

    # Chunk G449 original vectors into 15 chunks of <= 32 (14 * 32 + 1 = 449)
    # Wait: 14 * 32 = 448, + 1 = 449!
    chunks_orig = []
    for cidx in range(15):
        lo = cidx * 32
        hi = min(449, lo + 32)
        chunk = vecs449[lo:hi]
        lines = [", ".join(fmt_vec12(v) for v in chunk[i:i + 2]) for i in range(0, len(chunk), 2)]
        chunks_orig.append("  #[\n    " + ",\n    ".join(lines) + "\n  ]")
    g449_orig_chunks_lean = ",\n".join(chunks_orig)

    # Chunk G449 sorted upper adjacency lists into 15 chunks of <= 32
    chunks_adj = []
    for cidx in range(15):
        lo = cidx * 32
        hi = min(449, lo + 32)
        chunk = upper_adj449[lo:hi]
        lines = []
        for row in chunk:
            lines.append("[" + ", ".join(str(x) for x in row) + "]")
        chunks_adj.append("  #[\n    " + ",\n    ".join(lines) + "\n  ]")
    g449_adj_chunks_lean = ",\n".join(chunks_adj)

    # Exact closed-form linear reduction for z42ReduceAc (verified equivalent to step-by-step Phi_42 reduction!)
    rem_coeffs, _ = build_f43_lin_witness(3, 29)
    # Also compute F_43 witnesses for the 3 conjugate pairs: k = 1, 5, 11 (pow(3, k, 43), pow(3, 42-k, 43))
    f43_pairs = [(pow(3, k, 43), pow(3, 42 - k, 43), str(k)) for k in (1, 5, 11)]
    f43_defs = []
    for r, ri, tag in f43_pairs:
        a, b, q_quad = build_f43_quad_witness(r, ri)
        _, q_lin = build_f43_lin_witness(r, ri)
        a_str = fmt_vec12(a)
        b_str = fmt_vec12(b)
        ac_comb = " + ".join(
            [f"ac.c0"] + [f"{a[k] + b[k]} * ac.c{k}" for k in range(1, 12)]
        )
        lin_w = " + ".join(f"{fmt_int(q_lin[k])} * ac.c{k}" for k in range(12) if q_lin[k] != 0)
        f43_defs.append((tag, r, ri, a_str, b_str, ac_comb, q_quad, lin_w))

    # Build explicit Vec52 definitions
    vec52_fields = "\n".join(f"  s{i} : Nat" for i in range(52))
    vec52_mass = " +\n  ".join(
        " + ".join(f"v.s{j}" for j in range(i, min(52, i + 8)))
        for i in range(0, 52, 8)
    )
    vec52_add = "\n".join(f"  s{i} := u.s{i} + w.s{i}" for i in range(52))
    vec52_scale = "\n".join(f"  s{i} := c * v.s{i}" for i in range(52))
    vec52_toList = "[\n  " + ",\n  ".join(
        ", ".join(f"v.s{j}" for j in range(i, min(52, i + 13)))
        for i in range(0, 52, 13)
    ) + "\n]"
    vec52_unit = "\n".join(f"  s{i} := if k == {i} then 1 else 0" for i in range(52))
    map_forget_lean = gen_vec52_map("mapForget", f_forget)
    map_hub0_lean = gen_vec52_map("mapHub0", f_hub[0])
    map_hub1_lean = gen_vec52_map("mapHub1", f_hub[1])
    map_hub2_lean = gen_vec52_map("mapHub2", f_hub[2])

    bell5_list_lean = ",\n  ".join(
        ", ".join(f"({p[0]}, {p[1]}, {p[2]}, {p[3]}, {p[4]})" for p in all_p[i:i + 4])
        for i in range(0, 52, 4)
    )

    # Initial state for H54: (0, 1, 2, 3, 3) -> index in all_p
    init_idx = all_p.index((0, 1, 2, 3, 3))
    print(f"H54 init_idx for (0,1,2,3,3) = {init_idx}")

    # Build z42ReducePhi42 explicit 12-line linear formula for checking against step-by-step Phi_42 reduction
    # Actually we define z42NormSq directly via exact step-by-step Phi_42 reduction (identical to G449.lean!)
    # and prove its linear equivalence to dot12 a (z42NormSq d) via omega!

    lean_code = '''/-
Space8E8H54Bell5SftCore.lean
Pure-`Init` Lean 4.37.1 formalization (0 Mathlib, 0 `Std`, 0 `sorry`, 0 `native_decide`,
0 `set_option` overrides) of three exact algebraic & combinatorial studies:
  - Section 0: Pure-`Init` range/sum/Farkas, Bezout/GCD, binomial, and `sqrt 5` helpers (`11` theorems)
  - Pillar 1 (`U-1`): 3-way Hadwiger-Nelson x `E_8`:
      * `space8` (`26v, 226e` in `(1/2)Z^8`, `W_8/2 -> D_8^+` `25/25`, acute dots `{0:99, 2:201}`,
        universal `37/3` Farkas fractional-chromatic certificate `chi(space8) = 13`)
      * `sphere3D` (`30v, 88e` in `(1/4)Z[sqrt 2]^3`, `138`-node `Ref3` certificate `chi(sphere3D) = 5`)
      * `G449` (`449v` in `Z[zeta_42]/49`, universal `49x` `/7` scaling theorem, `5,388/5,388`
        divisibility by `7`, universal `F_43` cyclotomic homomorphism certifying all `100,576` pairs,
        exact `2,198` unit edges, `483` triangles, and geometric `0` copies of `K_4`)
  - Pillar 2 (`U-2`): `H_54` Bunkbed Bell-5 `52`-state edge-by-edge transfer operator
      (universal `(num + q)^130` mass conservation, kernel-checked `-44048346544912417043202761606423595644343`
      discharge without VM `#guard`, `52x52` kernel `Q` `691` stay vs `329` cross, exact narrow
      `< 5.5%` violation window `(0.495, 0.550)`) + universal `LonelyRunner` `k = 7, 1 <= v_i <= 10` (`120/120`)
  - Pillar 3 (`U-3`): Diophantine probe separation `(y + 1)^k - y^k = 2^(k-1)`
      (universal `k = 2` unique `y = 1/2`, `k = 3` irrationality & golden bracket, `k = 4` `d`-cancellation
      mod-`5` `5 -> 1` drop & `5`-adic descent & real cubic collision bracket `(69384/100000, 69385/100000)`,
      universal RRT divisibility + complete universal `k = 3..40` rational non-collision theorem + IVT endpoints)
-/

namespace Space8E8H54Bell5Sft

-- =============================================================================
-- SECTION 0: PURE-`Init` CORE HELPERS, FARKAS CHROMATIC ENGINE, & NUMBER THEORY
-- =============================================================================

/-- Binary-splitting bounded range quantifier (max recursion depth <= log2(len) + 16). -/
def allRangeAux (start len : Nat) (P : Nat → Bool) : Bool :=
  if len == 0 then true
  else if len == 1 then P start
  else
    let half := len / 2
    allRangeAux start half P && allRangeAux (start + half) (len - half) P
termination_by len
decreasing_by
  all_goals omega

def allRange (n : Nat) (P : Nat → Bool) : Bool :=
  allRangeAux 0 n P

theorem allRangeAux_sound (start len : Nat) (P : Nat → Bool) :
    allRangeAux start len P = true → ∀ i, start ≤ i → i < start + len → P i = true := by
  induction len using Nat.strong_induction_on generalizing start with
  | h len ih =>
    intro h i hlo hhi
    unfold allRangeAux at h
    by_cases h0 : len = 0
    · omega
    · by_cases h1 : len = 1
      · have hP : P start = true := by
          simp [h0, h1] at h
          exact h
        have hi : i = start := by omega
        subst hi
        exact hP
      · have hsplit : allRangeAux start (len / 2) P = true ∧
            allRangeAux (start + len / 2) (len - len / 2) P = true := by
          simp [h0, h1, Bool.and_eq_true] at h
          exact h
        by_cases hlt : i < start + len / 2
        · exact ih (len / 2) (by omega) start hsplit.1 i hlo hlt
        · exact ih (len - len / 2) (by omega) (start + len / 2) hsplit.2 i (by omega) (by omega)

theorem allRange_sound {n : Nat} {P : Nat → Bool}
    (h : allRange n P = true) : ∀ i, i < n → P i = true := by
  intro i hi
  exact allRangeAux_sound 0 n P h i (Nat.zero_le i) (by omega)

theorem allRangeAux_complete (start len : Nat) (P : Nat → Bool) :
    (∀ i, start ≤ i → i < start + len → P i = true) → allRangeAux start len P = true := by
  induction len using Nat.strong_induction_on generalizing start with
  | h len ih =>
    intro hall
    unfold allRangeAux
    by_cases h0 : len = 0
    · simp [h0]
    · by_cases h1 : len = 1
      · simp [h0, h1]
        exact hall start (Nat.le_refl start) (by omega)
      · simp [h0, h1, Bool.and_eq_true]
        constructor
        · exact ih (len / 2) (by omega) start (fun i hlo hhi => hall i hlo (by omega))
        · exact ih (len - len / 2) (by omega) (start + len / 2) (fun i hlo hhi => hall i (by omega) (by omega))

theorem allRange_complete {n : Nat} {P : Nat → Bool}
    (h : ∀ i, i < n → P i = true) : allRange n P = true :=
  allRangeAux_complete 0 n P (fun i _ hi => h i (by omega))

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => sumRange m f + f m

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumRange_le_const (k : Nat) (f : Nat → Nat) (M : Nat)
    (h : ∀ j, j < k → f j ≤ M) : sumRange k f ≤ k * M := by
  induction k with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h m (by omega)
    have hmul : (m + 1) * M = m * M + M := Nat.add_mul m 1 M |>.trans (by simp)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_indicator (k c w : Nat) (hc : c < k) :
    sumRange k (fun j => if c == j then w else 0) = w := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hcm : c = m
    · subst hcm
      have hz : sumRange c (fun j => if c == j then w else 0) = 0 := by
        have hcongr := sumRange_congr c (fun j => if c == j then w else 0) (fun _ => 0) (by
          intro j hj
          have hne : (c == j) = false := beq_false_of_ne (by omega)
          simp [hne])
        rw [hcongr]
        clear hcongr
        induction c with
        | zero => rfl
        | succ t iht => simp [sumRange, iht]
      simp [hz]
    · have hne : (c == m) = false := beq_false_of_ne hcm
      simp [hne, ih (by omega)]

theorem sumRange_partition_by_color (n k : Nat) (c w : Nat → Nat)
    (hc : ∀ v, v < n → c v < k) :
    sumRange n w = sumRange k (fun j => sumRange n (fun v => if c v == j then w v else 0)) := by
  induction n with
  | zero =>
    have hz : sumRange k (fun _ => 0) = 0 := by
      induction k with
      | zero => rfl
      | succ m ih => simp [sumRange, ih]
    simpa [sumRange] using hz.symm
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun v hv => hc v (by omega))]
    rw [sumRange_add]
    rw [sumRange_indicator k (c m) (w m) (hc m (by omega))]

/-- Universal fractional-chromatic (Farkas) lower bound for any graph coloring. -/
theorem fractional_chromatic_lower_bound (n k W : Nat) (c w : Nat → Nat)
    (hc : ∀ v, v < n → c v < k)
    (hclass : ∀ j, j < k → sumRange n (fun v => if c v == j then w v else 0) ≤ W) :
    sumRange n w ≤ k * W := by
  rw [sumRange_partition_by_color n k c w hc]
  exact sumRange_le_const k (fun j => sumRange n (fun v => if c v == j then w v else 0)) W hclass

/-- Pure-`Init` Euclid's lemma from `Nat.dvd_gcd_mul_iff_dvd_mul`. -/
theorem nat_gcd_coprime_dvd_mul_left {a b c : Nat}
    (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 := (Nat.dvd_gcd_mul_iff_dvd_mul (k := a) (n := b) (m := c)).mpr hdvd
  rw [hcop, Nat.one_mul] at h1
  exact h1

theorem nat_coprime_pow_right {a b : Nat} (hcop : Nat.gcd a b = 1) (m : Nat) :
    Nat.gcd a (b ^ m) = 1 :=
  Nat.gcd_pow_right_of_gcd_eq_one hcop

/-- Exact binomial expansion modulo `d^2` for all `k, n, d : Nat`. -/
theorem binomial_mod_d_sq (k n d : Nat) :
    ∃ q, (n + d) ^ (k + 1) = n ^ (k + 1) + (k + 1) * n ^ k * d + d * d * q := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(m + 1) * n ^ m + q * (n + d), ?_⟩
    calc (n + d) ^ (m + 1 + 1)
        = (n + d) ^ (m + 1) * (n + d) := by rw [Nat.pow_succ]
      _ = (n ^ (m + 1) + (m + 1) * n ^ m * d + d * d * q) * (n + d) := by rw [hq]
      _ = n ^ (m + 1) * n + ((m + 1) * n ^ m * n + n ^ (m + 1)) * d +
            d * d * ((m + 1) * n ^ m + q * (n + d)) := by grind
      _ = n ^ (m + 2) + (m + 2) * n ^ (m + 1) * d +
            d * d * ((m + 1) * n ^ m + q * (n + d)) := by
            have hp : n ^ (m + 1) = n ^ m * n := Nat.pow_succ n m
            have hp2 : n ^ (m + 2) = n ^ (m + 1) * n := Nat.pow_succ n (m + 1)
            grind

/-- Exact binomial expansion modulo `n` for all `k, n, d : Nat`. -/
theorem binomial_mod_n (k n d : Nat) :
    ∃ q, (n + d) ^ k = d ^ k + n * q := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨d ^ m + q * (n + d), ?_⟩
    calc (n + d) ^ (m + 1)
        = (n + d) ^ m * (n + d) := by rw [Nat.pow_succ]
      _ = (d ^ m + n * q) * (n + d) := by rw [hq]
      _ = d ^ m * d + n * (d ^ m + q * (n + d)) := by grind
      _ = d ^ (m + 1) + n * (d ^ m + q * (n + d)) := by rw [Nat.pow_succ]

/-- Universal irrationality of `sqrt 5` by strong descent on `a`. -/
theorem five_not_square_nat (a : Nat) : ∀ b, 0 < b → a * a ≠ 5 * (b * b) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hb heq
    have hmod : (a % 5) * (a % 5) % 5 = 0 := by
      have h1 : (a * a) % 5 = (5 * (b * b)) % 5 := congrArg (· % 5) heq
      rw [Nat.mul_mod_right, Nat.mul_mod] at h1
      exact h1
    have ha5 : a % 5 = 0 := by
      have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
      omega
    have ha_eq : a = 5 * (a / 5) := by omega
    have hbb : b * b = 5 * ((a / 5) * (a / 5)) := by
      have h2 : (5 * (a / 5)) * (5 * (a / 5)) = 5 * (b * b) := by
        rw [← ha_eq]; exact heq
      grind
    have hmodb : (b % 5) * (b % 5) % 5 = 0 := by
      have h1 : (b * b) % 5 = (5 * ((a / 5) * (a / 5))) % 5 := congrArg (· % 5) hbb
      rw [Nat.mul_mod_right, Nat.mul_mod] at h1
      exact h1
    have hb5 : b % 5 = 0 := by
      have hlt : b % 5 < 5 := Nat.mod_lt b (by decide)
      omega
    have hb_eq : b = 5 * (b / 5) := by omega
    have hrec : (a / 5) * (a / 5) = 5 * ((b / 5) * (b / 5)) := by
      have h3 : (5 * (b / 5)) * (5 * (b / 5)) = 5 * ((a / 5) * (a / 5)) := by
        rw [← hb_eq]; exact hbb
      grind
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      have : b * b = 0 := by omega
      have hb0 : b = 0 := by
        rcases Nat.mul_eq_zero.mp this with h | h <;> exact h
      omega
    exact ih (a / 5) (by omega) (b / 5) (by omega) hrec

-- =============================================================================
-- PILLAR 1 (U-1): 3-WAY HADWIGER-NELSON x E_8 (space8, sphere3D, G449)
-- =============================================================================

-- -----------------------------------------------------------------------------
-- 1A. space8 (26v, 226e in (1/2)Z^8) x GU-2 E_8 Lattice & 37/3 Farkas Proof
-- -----------------------------------------------------------------------------

structure Vec8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
deriving DecidableEq

def normSq8 (v : Vec8) : Int :=
  v.x0 * v.x0 + v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3 +
  v.x4 * v.x4 + v.x5 * v.x5 + v.x6 * v.x6 + v.x7 * v.x7

def dot8 (u v : Vec8) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7

def sub8 (u v : Vec8) : Vec8 :=
  ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3,
   u.x4 - v.x4, u.x5 - v.x5, u.x6 - v.x6, u.x7 - v.x7⟩

/-- Walsh-Hadamard matrix `W_8` (`W_8[i][j] = (-1)^popcount(i & j)`). -/
def applyW8 (v : Vec8) : Vec8 :=
  ⟨ v.x0 + v.x1 + v.x2 + v.x3 + v.x4 + v.x5 + v.x6 + v.x7,
    v.x0 - v.x1 + v.x2 - v.x3 + v.x4 - v.x5 + v.x6 - v.x7,
    v.x0 + v.x1 - v.x2 - v.x3 + v.x4 + v.x5 - v.x6 - v.x7,
    v.x0 - v.x1 - v.x2 + v.x3 + v.x4 - v.x5 - v.x6 + v.x7,
    v.x0 + v.x1 + v.x2 + v.x3 - v.x4 - v.x5 - v.x6 - v.x7,
    v.x0 - v.x1 + v.x2 - v.x3 - v.x4 + v.x5 - v.x6 + v.x7,
    v.x0 + v.x1 - v.x2 - v.x3 - v.x4 - v.x5 + v.x6 + v.x7,
    v.x0 - v.x1 - v.x2 + v.x3 - v.x4 + v.x5 + v.x6 - v.x7 ⟩

/-- Universal orthogonal scaling law: `||W_8 x||^2 = 8 * ||x||^2` for all `x ∈ Z^8`. -/
theorem space8_W8_isometry_universal (v : Vec8) :
    normSq8 (applyW8 v) = 8 * normSq8 v := by
  unfold normSq8 applyW8
  grind

def vec8AllEven (v : Vec8) : Bool :=
  (v.x0 % 2 == 0) && (v.x1 % 2 == 0) && (v.x2 % 2 == 0) && (v.x3 % 2 == 0) &&
  (v.x4 % 2 == 0) && (v.x5 % 2 == 0) && (v.x6 % 2 == 0) && (v.x7 % 2 == 0)

def vec8AllOdd (v : Vec8) : Bool :=
  (v.x0 % 2 != 0) && (v.x1 % 2 != 0) && (v.x2 % 2 != 0) && (v.x3 % 2 != 0) &&
  (v.x4 % 2 != 0) && (v.x5 % 2 != 0) && (v.x6 % 2 != 0) && (v.x7 % 2 != 0)

def div2Vec8 (v : Vec8) : Vec8 :=
  ⟨v.x0 / 2, v.x1 / 2, v.x2 / 2, v.x3 / 2, v.x4 / 2, v.x5 / 2, v.x6 / 2, v.x7 / 2⟩

def vec8NonzeroCount (v : Vec8) : Nat :=
  (if v.x0 != 0 then 1 else 0) + (if v.x1 != 0 then 1 else 0) +
  (if v.x2 != 0 then 1 else 0) + (if v.x3 != 0 then 1 else 0) +
  (if v.x4 != 0 then 1 else 0) + (if v.x5 != 0 then 1 else 0) +
  (if v.x6 != 0 then 1 else 0) + (if v.x7 != 0 then 1 else 0)

/-- The 26 scaled vertices `2 * v_i ∈ Z^8` of Glazer's `space8` unit-distance graph. -/
def space8Pts : Array Vec8 := #[
  __SPACE8_PTS__
]

def zeroVec8 : Vec8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def space8Vec (i : Nat) : Vec8 := space8Pts.getD i zeroVec8

/-- Exact unit-distance relation in `(1/2)Z^8`: `||2 v_i - 2 v_j||^2 = 4`. -/
def space8Edge (i j : Nat) : Bool :=
  normSq8 (sub8 (space8Vec i) (space8Vec j)) == 4

def space8EdgeCount : Nat :=
  (List.range 26).foldl (fun acc i =>
    acc + (List.range 26).foldl (fun a2 j =>
      if i < j && space8Edge i j then a2 + 1 else a2) 0) 0

def space8NonOriginInD8Plus (i : Nat) : Bool :=
  let w := applyW8 (space8Vec i)
  let w2 := div2Vec8 w
  vec8AllEven w && (normSq8 w2 == 8) && (vec8AllEven w2 || vec8AllOdd w2)

theorem space8_vertex_count_and_distinct :
    space8Pts.size = 26 ∧ space8Vec 0 = zeroVec8 ∧
    allRange 26 (fun i => allRange 26 (fun j => !(i < j) || (space8Vec i != space8Vec j))) = true := by
  decide

theorem space8_all_nonorigin_norm_sq_four :
    allRange 25 (fun k => normSq8 (space8Vec (k + 1)) == 4) = true ∧
    ((List.range 25).filter (fun k => vec8NonzeroCount (space8Vec (k + 1)) == 4)).length = 22 ∧
    ((List.range 25).filter (fun k => vec8NonzeroCount (space8Vec (k + 1)) == 1)).length = 3 := by
  decide

theorem space8_unit_edges_exact_226 :
    space8EdgeCount = 226 ∧
    ((List.range 25).filter (fun k => space8Edge 0 (k + 1))).length = 25 ∧
    (List.range 25).foldl (fun acc a =>
      acc + (List.range 25).foldl (fun a2 b =>
        if a < b && space8Edge (a + 1) (b + 1) then a2 + 1 else a2) 0) 0 = 201 := by
  decide

theorem space8_W8_half_in_D8_plus_all25 :
    allRange 25 (fun k => space8NonOriginInD8Plus (k + 1)) = true := by
  decide

theorem space8_acute_root_dot_census :
    let pairs := (List.range 25).flatMap (fun a =>
      (List.range 25).filterMap (fun b =>
        if a < b then some (dot8 (space8Vec (a + 1)) (space8Vec (b + 1))) else none))
    pairs.length = 300 ∧
    (pairs.filter (· == 0)).length = 99 ∧
    (pairs.filter (· == 2)).length = 201 ∧
    (pairs.filter (fun d => d != 0 && d != 2)).length = 0 := by
  decide

theorem space8_universal_apexes_0_and_11 :
    (∀ v, v < 26 → v ≠ 0 → space8Edge 0 v = true) ∧
    (∀ v, v < 26 → v ≠ 11 → space8Edge 11 v = true) := by
  have h0 : allRange 26 (fun v => (v == 0) || space8Edge 0 v) = true := by decide
  have h11 : allRange 26 (fun v => (v == 11) || space8Edge 11 v) = true := by decide
  refine ⟨?_, ?_⟩
  · intro v hv hne
    have h := allRange_sound h0 v hv
    have hb : (v == 0) = false := beq_false_of_ne hne
    simpa [hb] using h
  · intro v hv hne
    have h := allRange_sound h11 v hv
    have hb : (v == 11) = false := beq_false_of_ne hne
    simpa [hb] using h

def space8C7 : List Nat := [3, 5, 7, 15, 16, 19, 22]
def space8R17 : List Nat := [1, 2, 4, 6, 8, 9, 10, 12, 13, 14, 17, 18, 20, 21, 23, 24, 25]
def space8Clique9 : List Nat := [0, 11, 3, 5, 7, 15, 16, 19, 22]
def space8Indep3 : List Nat := [1, 6, 23]

def isSpace8C7 (v : Nat) : Bool := space8C7.contains v
def isSpace8R17 (v : Nat) : Bool := space8R17.contains v

def space8Weight (v : Nat) : Nat :=
  if v == 0 || v == 11 then 3
  else if isSpace8C7 v then 2
  else if isSpace8R17 v then 1
  else 0

theorem space8_clique9_witness :
    space8Clique9.length = 9 ∧
    space8Clique9.all (fun u => space8Clique9.all (fun v => (u == v) || space8Edge u v)) = true := by
  decide

theorem space8_no_C7_triple_indep :
    space8C7.all (fun u =>
      space8R17.all (fun a =>
        space8R17.all (fun b =>
          !(a < b) || space8Edge u a || space8Edge u b || space8Edge a b))) = true := by
  decide

theorem space8_no_R17_quad_indep :
    space8R17.all (fun a =>
      space8R17.all (fun b =>
        !(a < b) || space8Edge a b ||
        space8R17.all (fun c =>
          !(b < c) || space8Edge a c || space8Edge b c ||
          space8R17.all (fun d =>
            !(c < d) || space8Edge a d || space8Edge b d || space8Edge c d)))) = true := by
  decide

/-- Proper `k`-coloring predicate on `space8`. -/
def ProperSpace8Coloring (k : Nat) (c : Nat → Nat) : Prop :=
  (∀ v, v < 26 → c v < k) ∧
  (∀ u v, u < 26 → v < 26 → space8Edge u v = true → c u ≠ c v)

private theorem list_all_mem {α : Type} {l : List α} {p : α → Bool}
    (h : l.all p = true) : ∀ x, x ∈ l → p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    simp [List.all, Bool.and_eq_true] at h
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ htl => exact ih h.2 x htl

private theorem space8Edge_symm_all :
    allRange 26 (fun u => allRange 26 (fun v => space8Edge u v == space8Edge v u)) = true := by
  decide

private theorem space8Edge_symm {u v : Nat} (hu : u < 26) (hv : v < 26) :
    space8Edge u v = space8Edge v u := by
  have h := allRange_sound (allRange_sound space8Edge_symm_all u hu) v hv
  exact beq_iff_eq.mp h

private theorem space8C7_clique :
    ∀ u v, u ∈ space8C7 → v ∈ space8C7 → u ≠ v → space8Edge u v = true := by
  have hc : space8C7.all (fun u => space8C7.all (fun v => (u == v) || space8Edge u v)) = true := by decide
  intro u v hu hv hne
  have h1 := list_all_mem (list_all_mem hc u hu) v hv
  have hb : (u == v) = false := beq_false_of_ne hne
  simpa [hb] using h1

private theorem space8_C7_lt26 : ∀ u, u ∈ space8C7 → u < 26 := by
  have h : space8C7.all (fun u => decide (u < 26)) = true := by decide
  intro u hu; exact of_decide_eq_true (list_all_mem h u hu)

private theorem space8_R17_lt26 : ∀ u, u ∈ space8R17 → u < 26 := by
  have h : space8R17.all (fun u => decide (u < 26)) = true := by decide
  intro u hu; exact of_decide_eq_true (list_all_mem h u hu)

private theorem mem_of_contains_true {l : List Nat} {x : Nat} (h : l.contains x = true) : x ∈ l := by
  induction l with
  | nil => simp [List.contains, List.elem] at h
  | cons hd tl ih =>
    simp [List.contains, List.elem] at h
    by_cases heq : x = hd
    · subst heq; exact List.Mem.head tl
    · have hbe : (x == hd) = false := beq_false_of_ne heq
      rw [hbe] at h
      exact List.Mem.tail hd (ih (by simpa [List.contains] using h))

private theorem list_filter_count_le_1 (l : List Nat) (p : Nat → Bool)
    (h1 : ∀ x y, x ∈ l → y ∈ l → p x = true → p y = true → x = y)
    (hnd : ∀ i j, i < j → (hji : j < l.length) → l[i]'(by omega) ≠ l[j]'hji) :
    (l.filter p).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hnd_tl : ∀ i j, i < j → (hji : j < tl.length) → tl[i]'(by omega) ≠ tl[j]'hji := by
      intro i j hij hji
      exact hnd (i + 1) (j + 1) (by omega) (by simpa using Nat.succ_lt_succ hji)
    by_cases hphd : p hd = true
    · have hnone : (tl.filter p).length = 0 := by
        have hall : ∀ y, y ∈ tl → p y = false := by
          intro y hy
          by_cases hpy : p y = true
          · have heq : hd = y := h1 hd y (List.Mem.head tl) (List.Mem.tail hd hy) hphd hpy
            -- derive contradiction with hnd using index of y in tl
            have hidx : ∃ k, ∃ hk : k < tl.length, tl[k]'hk = y := by
              clear h1 hnd hnd_tl hphd hpy heq ih
              induction tl with
              | nil => cases hy
              | cons a as ihas =>
                cases hy with
                | head => exact ⟨0, by simp, rfl⟩
                | tail _ htl =>
                  rcases ihas htl with ⟨k, hk, hget⟩
                  exact ⟨k + 1, Nat.succ_lt_succ hk, hget⟩
            rcases hidx with ⟨k, hk, hget⟩
            have hne := hnd 0 (k + 1) (by omega) (Nat.succ_lt_succ hk)
            simp [hget, heq] at hne
          · cases h : p y <;> simp_all
        clear h1 hnd hnd_tl hphd ih
        induction tl with
        | nil => rfl
        | cons a as ihas =>
          have ha : p a = false := hall a (List.Mem.head as)
          simp [List.filter, ha, ihas (fun y hy => hall y (List.Mem.tail a hy))]
      simp [List.filter, hphd, hnone]
    · have hpf : p hd = false := by cases h : p hd <;> simp_all
      simp [List.filter, hpf]
      exact ih (fun x y hx hy => h1 x y (List.Mem.tail hd hx) (List.Mem.tail hd hy)) hnd_tl

/-- Count of vertices in `[0, n)` satisfying predicate `p`. -/
def countRange (n : Nat) (p : Nat → Bool) : Nat :=
  sumRange n (fun v => if p v then 1 else 0)

private theorem countRange_zero_of_all_false (n : Nat) (p : Nat → Bool)
    (h : ∀ v, v < n → p v = false) : countRange n p = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countRange, sumRange, h m (by omega)]
    exact ih (fun v hv => h v (by omega))

private theorem countRange_le_one_of_unique (n : Nat) (p : Nat → Bool)
    (hu : ∀ x y, x < n → y < n → p x = true → p y = true → x = y) :
    countRange n p ≤ 1 := by
  induction n with
  | zero => simp [countRange, sumRange]
  | succ m ih =>
    simp only [countRange, sumRange]
    by_cases hpm : p m = true
    · have hz : countRange m p = 0 := countRange_zero_of_all_false m p (fun v hv => by
        cases h : p v
        · rfl
        · have heq := hu v m (by omega) (by omega) h hpm
          omega)
      simp [countRange] at hz
      simp [hpm, hz]
    · have hpf : p m = false := by cases h : p m <;> simp_all
      have := ih (fun x y hx hy => hu x y (by omega) (by omega))
      simp [countRange] at this
      simp [hpf, this]

private theorem countRange_exists_of_ge_one (n : Nat) (p : Nat → Bool)
    (h : 1 ≤ countRange n p) : ∃ x, x < n ∧ p x = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    simp only [countRange, sumRange] at h
    by_cases hpm : p m = true
    · exact ⟨m, by omega, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp [hpf] at h
      rcases ih h with ⟨x, hx, hpx⟩
      exact ⟨x, by omega, hpx⟩

private theorem countRange_exists_pair_of_ge_two (n : Nat) (p : Nat → Bool)
    (h : 2 ≤ countRange n p) : ∃ a b, a < b ∧ b < n ∧ p a = true ∧ p b = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    simp only [countRange, sumRange] at h
    by_cases hpm : p m = true
    · simp [hpm] at h
      rcases countRange_exists_of_ge_one m p (by omega) with ⟨a, ha, hpa⟩
      exact ⟨a, m, ha, by omega, hpa, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp [hpf] at h
      rcases ih h with ⟨a, b, hab, hb, hpa, hpb⟩
      exact ⟨a, b, hab, by omega, hpa, hpb⟩

private theorem countRange_exists_triple_of_ge_three (n : Nat) (p : Nat → Bool)
    (h : 3 ≤ countRange n p) :
    ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p a = true ∧ p b = true ∧ p c = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    simp only [countRange, sumRange] at h
    by_cases hpm : p m = true
    · simp [hpm] at h
      rcases countRange_exists_pair_of_ge_two m p (by omega) with ⟨a, b, hab, hb, hpa, hpb⟩
      exact ⟨a, b, m, hab, hb, by omega, hpa, hpb, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp [hpf] at h
      rcases ih h with ⟨a, b, c, hab, hbc, hc, hpa, hpb, hpc⟩
      exact ⟨a, b, c, hab, hbc, by omega, hpa, hpb, hpc⟩

private theorem countRange_exists_quad_of_ge_four (n : Nat) (p : Nat → Bool)
    (h : 4 ≤ countRange n p) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧
      p a = true ∧ p b = true ∧ p c = true ∧ p d = true := by
  induction n with
  | zero => simp [countRange, sumRange] at h
  | succ m ih =>
    simp only [countRange, sumRange] at h
    by_cases hpm : p m = true
    · simp [hpm] at h
      rcases countRange_exists_triple_of_ge_three m p (by omega) with ⟨a, b, c, hab, hbc, hc, hpa, hpb, hpc⟩
      exact ⟨a, b, c, m, hab, hbc, hc, by omega, hpa, hpb, hpc, hpm⟩
    · have hpf : p m = false := by cases hp : p m <;> simp_all
      simp [hpf] at h
      rcases ih h with ⟨a, b, c, d, hab, hbc, hcd, hd, hpa, hpb, hpc, hpd⟩
      exact ⟨a, b, c, d, hab, hbc, hcd, by omega, hpa, hpb, hpc, hpd⟩

/-- Independent-set witness `[1, 6, 23]` AND universal bound `alpha(space8) <= 3` on any independent predicate. -/
theorem space8_indep3_witness_and_alpha_eq_3 :
    (space8Indep3.length = 3 ∧
     space8Indep3.all (fun u => space8Indep3.all (fun v => !space8Edge u v)) = true) ∧
    (∀ S : Nat → Bool,
      (∀ u v, u < 26 → v < 26 → S u = true → S v = true → space8Edge u v = false) →
      countRange 26 S ≤ 3) := by
  refine ⟨by decide, ?_⟩
  intro S hInd
  have hpart : ∀ v, v < 26 →
      (if S v then 1 else 0) =
        (if v == 0 && S v then 1 else 0) +
        (if v == 11 && S v then 1 else 0) +
        (if isSpace8C7 v && S v then 1 else 0) +
        (if isSpace8R17 v && S v then 1 else 0) := by
    have hdisj : allRange 26 (fun v =>
      ((if v == 0 then 1 else 0) + (if v == 11 then 1 else 0) +
       (if isSpace8C7 v then 1 else 0) + (if isSpace8R17 v then 1 else 0)) == 1) = true := by decide
    intro v hv
    have h1 := beq_iff_eq.mp (allRange_sound hdisj v hv)
    cases hSv : S v <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    · simp
    · exact h1.symm
  by_cases hS0 : S 0 = true
  · have hle := countRange_le_one_of_unique 26 S (fun x y hx hy hSx hSy => by
      have hx0 : x = 0 := by
        by_contra hne
        have he := space8_universal_apexes_0_and_11.1 x hx hne
        have hf := hInd 0 x (by omega) hx hS0 hSx
        rw [he] at hf; cases hf
      have hy0 : y = 0 := by
        by_contra hne
        have he := space8_universal_apexes_0_and_11.1 y hy hne
        have hf := hInd 0 y (by omega) hy hS0 hSy
        rw [he] at hf; cases hf
      omega)
    omega
  · by_cases hS11 : S 11 = true
    · have hle := countRange_le_one_of_unique 26 S (fun x y hx hy hSx hSy => by
        have hx11 : x = 11 := by
          by_contra hne
          have he := space8_universal_apexes_0_and_11.2 x hx hne
          have hf := hInd 11 x (by omega) hx hS11 hSx
          rw [he] at hf; cases hf
        have hy11 : y = 11 := by
          by_contra hne
          have he := space8_universal_apexes_0_and_11.2 y hy hne
          have hf := hInd 11 y (by omega) hy hS11 hSy
          rw [he] at hf; cases hf
        omega)
      omega
    · have hC7_le1 : countRange 26 (fun v => isSpace8C7 v && S v) ≤ 1 := by
        apply countRange_le_one_of_unique
        intro x y hx hy hpx hpy
        simp [Bool.and_eq_true] at hpx hpy
        by_contra hne
        have he := space8C7_clique x y (mem_of_contains_true hpx.1) (mem_of_contains_true hpy.1) hne
        have hf := hInd x y hx hy hpx.2 hpy.2
        rw [he] at hf; cases hf
      have h0z : countRange 26 (fun v => v == 0 && S v) = 0 := by
        apply countRange_zero_of_all_false
        intro v _; cases hv : (v == 0)
        · rfl
        · have heq : v = 0 := beq_iff_eq.mp hv
          subst heq; cases h : S 0 <;> simp_all
      have h11z : countRange 26 (fun v => v == 11 && S v) = 0 := by
        apply countRange_zero_of_all_false
        intro v _; cases hv : (v == 11)
        · rfl
        · have heq : v = 11 := beq_iff_eq.mp hv
          subst heq; cases h : S 11 <;> simp_all
      have hdecomp : countRange 26 S =
          countRange 26 (fun v => isSpace8C7 v && S v) + countRange 26 (fun v => isSpace8R17 v && S v) := by
        unfold countRange
        rw [sumRange_congr 26 _ _ hpart, sumRange_add, sumRange_add, sumRange_add]
        simp only [countRange] at h0z h11z
        omega
      by_cases hC1 : 1 ≤ countRange 26 (fun v => isSpace8C7 v && S v)
      · rcases countRange_exists_of_ge_one 26 _ hC1 with ⟨u, hu26, hpu⟩
        simp [Bool.and_eq_true] at hpu
        have hR_le1 : countRange 26 (fun v => isSpace8R17 v && S v) ≤ 1 := by
          by_contra hge2
          rcases countRange_exists_pair_of_ge_two 26 _ (by omega) with ⟨a, b, hab, hb26, hpa, hpb⟩
          simp [Bool.and_eq_true] at hpa hpb
          have htr := list_all_mem (list_all_mem (list_all_mem space8_no_C7_triple_indep u
            (mem_of_contains_true hpu.1)) a (mem_of_contains_true hpa.1)) b (mem_of_contains_true hpb.1)
          have hltb : (!(a < b)) = false := by simp [hab]
          have hea := hInd u a hu26 (by omega) hpu.2 hpa.2
          have heb := hInd u b hu26 hb26 hpu.2 hpb.2
          have hab_e := hInd a b (by omega) hb26 hpa.2 hpb.2
          simp [hltb, hea, heb, hab_e] at htr
        omega
      · have hR_le3 : countRange 26 (fun v => isSpace8R17 v && S v) ≤ 3 := by
          by_contra hge4
          rcases countRange_exists_quad_of_ge_four 26 _ (by omega) with ⟨a, b, c, d, hab, hbc, hcd, hd26, hpa, hpb, hpc, hpd⟩
          simp [Bool.and_eq_true] at hpa hpb hpc hpd
          have hq := list_all_mem (list_all_mem (list_all_mem (list_all_mem space8_no_R17_quad_indep
            a (mem_of_contains_true hpa.1)) b (mem_of_contains_true hpb.1))
            c (mem_of_contains_true hpc.1)) d (mem_of_contains_true hpd.1)
          have h1 : (!(a < b)) = false := by simp [hab]
          have h2 : (!(b < c)) = false := by simp [hbc]
          have h3 : (!(c < d)) = false := by simp [hcd]
          have eab := hInd a b (by omega) (by omega) hpa.2 hpb.2
          have eac := hInd a c (by omega) (by omega) hpa.2 hpc.2
          have ebc := hInd b c (by omega) (by omega) hpb.2 hpc.2
          have ead := hInd a d (by omega) hd26 hpa.2 hpd.2
          have ebd := hInd b d (by omega) hd26 hpb.2 hpd.2
          have ecd := hInd c d (by omega) hd26 hpc.2 hpd.2
          simp [h1, h2, h3, eab, eac, ebc, ead, ebd, ecd] at hq
        omega

/-- Crown jewel: `37/3` fractional-chromatic Farkas certificate proving `chi(space8) >= 13` for ALL `k`. -/
theorem space8_farkas_37_3_chromatic_lower_bound (k : Nat) (c : Nat → Nat)
    (hcol : ProperSpace8Coloring k c) :
    37 ≤ 3 * k ∧ 13 ≤ k := by
  have htot : sumRange 26 space8Weight = 37 := by decide
  have hclass : ∀ j, j < k → sumRange 26 (fun v => if c v == j then space8Weight v else 0) ≤ 3 := by
    intro j _
    let S : Nat → Bool := fun v => c v == j
    have hInd : ∀ u v, u < 26 → v < 26 → S u = true → S v = true → space8Edge u v = false := by
      intro u v hu hv hSu hSv
      cases he : space8Edge u v
      · rfl
      · exfalso
        have hcu : c u = j := beq_iff_eq.mp hSu
        have hcv : c v = j := beq_iff_eq.mp hSv
        exact hcol.2 u v hu hv he (hcu.trans hcv.symm)
    by_cases hS0 : S 0 = true
    · have heq : sumRange 26 (fun v => if S v then space8Weight v else 0) = 3 := by
        have hcongr := sumRange_congr 26 (fun v => if S v then space8Weight v else 0)
          (fun v => if 0 == v then 3 else 0) (fun v hv => by
            by_cases hv0 : v = 0
            · subst hv0; simp [hS0, space8Weight]
            · have hSvf : S v = false := by
                cases h : S v
                · rfl
                · have he := space8_universal_apexes_0_and_11.1 v hv hv0
                  have hf := hInd 0 v (by omega) hv hS0 h
                  rw [he] at hf; cases hf
              have hne : (0 == v) = false := beq_false_of_ne (Ne.symm hv0)
              simp [hSvf, hne])
        rw [hcongr]
        exact sumRange_indicator 26 0 3 (by omega)
      omega
    · by_cases hS11 : S 11 = true
      · have heq : sumRange 26 (fun v => if S v then space8Weight v else 0) = 3 := by
          have hcongr := sumRange_congr 26 (fun v => if S v then space8Weight v else 0)
            (fun v => if 11 == v then 3 else 0) (fun v hv => by
              by_cases hv11 : v = 11
              · subst hv11; simp [hS11, space8Weight]
              · have hSvf : S v = false := by
                  cases h : S v
                  · rfl
                  · have he := space8_universal_apexes_0_and_11.2 v hv hv11
                    have hf := hInd 11 v (by omega) hv hS11 h
                    rw [he] at hf; cases hf
                have hne : (11 == v) = false := beq_false_of_ne (Ne.symm hv11)
                simp [hSvf, hne])
          rw [hcongr]
          exact sumRange_indicator 26 11 3 (by omega)
        omega
      · have hC7_le1 : countRange 26 (fun v => isSpace8C7 v && S v) ≤ 1 := by
          apply countRange_le_one_of_unique
          intro x y hx hy hpx hpy
          simp [Bool.and_eq_true] at hpx hpy
          by_contra hne
          have he := space8C7_clique x y (mem_of_contains_true hpx.1) (mem_of_contains_true hpy.1) hne
          have hf := hInd x y hx hy hpx.2 hpy.2
          rw [he] at hf; cases hf
        have hw_split : ∀ v, v < 26 →
            (if S v then space8Weight v else 0) =
              ((if isSpace8C7 v && S v then 1 else 0) + (if isSpace8C7 v && S v then 1 else 0)) +
              (if isSpace8R17 v && S v then 1 else 0) := by
          have hcheck : allRange 26 (fun v =>
            (v == 0) || (v == 11) ||
            (space8Weight v == (if isSpace8C7 v then 2 else 0) + (if isSpace8R17 v then 1 else 0))) = true := by decide
          intro v hv
          by_cases hv0 : v = 0
          · subst hv0; cases h : S 0 <;> simp_all [isSpace8C7, isSpace8R17, space8C7, space8R17]
          · by_cases hv11 : v = 11
            · subst hv11; cases h : S 11 <;> simp_all [isSpace8C7, isSpace8R17, space8C7, space8R17]
            · have h1 := allRange_sound hcheck v hv
              have hb0 : (v == 0) = false := beq_false_of_ne hv0
              have hb11 : (v == 11) = false := beq_false_of_ne hv11
              simp [hb0, hb11] at h1
              cases hSv : S v
              · simp
              · simp only [Bool.and_true, ↓reduceIte, h1]
                cases isSpace8C7 v <;> cases isSpace8R17 v <;> simp
        have hsum_eq : sumRange 26 (fun v => if S v then space8Weight v else 0) =
            2 * countRange 26 (fun v => isSpace8C7 v && S v) +
            countRange 26 (fun v => isSpace8R17 v && S v) := by
          rw [sumRange_congr 26 _ _ hw_split, sumRange_add, sumRange_add]
          unfold countRange
          omega
        rw [hsum_eq]
        by_cases hC1 : 1 ≤ countRange 26 (fun v => isSpace8C7 v && S v)
        · rcases countRange_exists_of_ge_one 26 _ hC1 with ⟨u, hu26, hpu⟩
          simp [Bool.and_eq_true] at hpu
          have hR_le1 : countRange 26 (fun v => isSpace8R17 v && S v) ≤ 1 := by
            by_contra hge2
            rcases countRange_exists_pair_of_ge_two 26 _ (by omega) with ⟨a, b, hab, hb26, hpa, hpb⟩
            simp [Bool.and_eq_true] at hpa hpb
            have htr := list_all_mem (list_all_mem (list_all_mem space8_no_C7_triple_indep u
              (mem_of_contains_true hpu.1)) a (mem_of_contains_true hpa.1)) b (mem_of_contains_true hpb.1)
            have hltb : (!(a < b)) = false := by simp [hab]
            have hea := hInd u a hu26 (by omega) hpu.2 hpa.2
            have heb := hInd u b hu26 hb26 hpu.2 hpb.2
            have hab_e := hInd a b (by omega) hb26 hpa.2 hpb.2
            simp [hltb, hea, heb, hab_e] at htr
          omega
        · have hR_le3 : countRange 26 (fun v => isSpace8R17 v && S v) ≤ 3 := by
            by_contra hge4
            rcases countRange_exists_quad_of_ge_four 26 _ (by omega) with ⟨a, b, c, d, hab, hbc, hcd, hd26, hpa, hpb, hpc, hpd⟩
            simp [Bool.and_eq_true] at hpa hpb hpc hpd
            have hq := list_all_mem (list_all_mem (list_all_mem (list_all_mem space8_no_R17_quad_indep
              a (mem_of_contains_true hpa.1)) b (mem_of_contains_true hpb.1))
              c (mem_of_contains_true hpc.1)) d (mem_of_contains_true hpd.1)
            have h1 : (!(a < b)) = false := by simp [hab]
            have h2 : (!(b < c)) = false := by simp [hbc]
            have h3 : (!(c < d)) = false := by simp [hcd]
            have eab := hInd a b (by omega) (by omega) hpa.2 hpb.2
            have eac := hInd a c (by omega) (by omega) hpa.2 hpc.2
            have ebc := hInd b c (by omega) (by omega) hpb.2 hpc.2
            have ead := hInd a d (by omega) hd26 hpa.2 hpd.2
            have ebd := hInd b d (by omega) hd26 hpb.2 hpd.2
            have ecd := hInd c d (by omega) hd26 hpc.2 hpd.2
            simp [h1, h2, h3, eab, eac, ebc, ead, ebd, ecd] at hq
          omega
  have hbound := fractional_chromatic_lower_bound 26 k 3 c space8Weight hcol.1 hclass
  rw [htot] at hbound
  omega

def space8Coloring13 : Array Nat :=
  #[0, 10, 8, 7, 5, 3, 11, 4, 11, 4, 9, 1, 9, 12, 6, 2, 8, 9, 10, 5, 7, 2, 6, 3, 10, 11]

theorem space8_proper_13_coloring_witness :
    ProperSpace8Coloring 13 (fun v => space8Coloring13.getD v 0) := by
  have hb : allRange 26 (fun v => decide (space8Coloring13.getD v 0 < 13)) = true := by decide
  have he : allRange 26 (fun u => allRange 26 (fun v =>
    !space8Edge u v || (space8Coloring13.getD u 0 != space8Coloring13.getD v 0))) = true := by decide
  refine ⟨fun v hv => of_decide_eq_true (allRange_sound hb v hv), ?_⟩
  intro u v hu hv hedge
  have h := allRange_sound (allRange_sound he u hu) v hv
  simp [hedge] at h
  exact h

-- -----------------------------------------------------------------------------
-- 1B. sphere3D (30v, 88e in (1/4)Z[sqrt 2]^3) & 138-Node Ref3 Certificate
-- -----------------------------------------------------------------------------

/-- Scaled `4 * x ∈ Z[sqrt 2]^3`: `(a0 + b0*sqrt2, a1 + b1*sqrt2, a2 + b2*sqrt2)`. -/
structure Vec3S2 where
  a0 : Int
  a1 : Int
  a2 : Int
  b0 : Int
  b1 : Int
  b2 : Int
deriving DecidableEq

/-- Squared distance in `Z[sqrt 2]` scaled by `16`: `(re, im)` where `d^2 = (re + im * sqrt 2) / 16`. -/
def distSqS2 (u v : Vec3S2) : Int × Int :=
  let da0 := u.a0 - v.a0; let da1 := u.a1 - v.a1; let da2 := u.a2 - v.a2
  let db0 := u.b0 - v.b0; let db1 := u.b1 - v.b1; let db2 := u.b2 - v.b2
  (da0 * da0 + 2 * db0 * db0 + da1 * da1 + 2 * db1 * db1 + da2 * da2 + 2 * db2 * db2,
   2 * (da0 * db0 + da1 * db1 + da2 * db2))

/-- Universal `Z[sqrt 2]` squared-distance symmetry and non-negativity of the rational part. -/
theorem qsqrt2_norm_ring_identities (u v : Vec3S2) :
    distSqS2 u v = distSqS2 v u ∧ 0 ≤ (distSqS2 u v).1 := by
  unfold distSqS2
  constructor
  · apply Prod.ext <;> grind
  · have h0 : 0 ≤ (u.a0 - v.a0) * (u.a0 - v.a0) := Int.mul_self_nonneg _
    have h1 : 0 ≤ (u.b0 - v.b0) * (u.b0 - v.b0) := Int.mul_self_nonneg _
    have h2 : 0 ≤ (u.a1 - v.a1) * (u.a1 - v.a1) := Int.mul_self_nonneg _
    have h3 : 0 ≤ (u.b1 - v.b1) * (u.b1 - v.b1) := Int.mul_self_nonneg _
    have h4 : 0 ≤ (u.a2 - v.a2) * (u.a2 - v.a2) := Int.mul_self_nonneg _
    have h5 : 0 ≤ (u.b2 - v.b2) * (u.b2 - v.b2) := Int.mul_self_nonneg _
    grind

def sphere3DPts : Array Vec3S2 := #[
  __SPHERE3_PTS__
]

def zeroVec3S2 : Vec3S2 := ⟨0, 0, 0, 0, 0, 0⟩
def sphere3DVec (i : Nat) : Vec3S2 := sphere3DPts.getD i zeroVec3S2

def sphere3DEdge (i j : Nat) : Bool :=
  let d := distSqS2 (sphere3DVec i) (sphere3DVec j)
  (d.1 == 16) && (d.2 == 0)

def sphere3DEdgeCount : Nat :=
  (List.range 30).foldl (fun acc i =>
    acc + (List.range 30).foldl (fun a2 j =>
      if i < j && sphere3DEdge i j then a2 + 1 else a2) 0) 0

theorem sphere3D_unit_edges_exact_88 :
    sphere3DPts.size = 30 ∧
    sphere3DEdgeCount = 88 ∧
    ((List.range 29).filter (fun k => sphere3DEdge 0 (k + 1))).length = 29 ∧
    (List.range 29).foldl (fun acc a =>
      acc + (List.range 29).foldl (fun a2 b =>
        if a < b && sphere3DEdge (a + 1) (b + 1) then a2 + 1 else a2) 0) 0 = 59 := by
  decide

theorem sphere3D_universal_apex_0 :
    ∀ v, v < 30 → v ≠ 0 → sphere3DEdge 0 v = true := by
  have h0 : allRange 30 (fun v => (v == 0) || sphere3DEdge 0 v) = true := by decide
  intro v hv hne
  have h := allRange_sound h0 v hv
  have hb : (v == 0) = false := beq_false_of_ne hne
  simpa [hb] using h

def sphere3DClique4 : List Nat := [0, 4, 14, 20]
def sphere3DIndep11 : List Nat := [3, 4, 6, 9, 12, 15, 18, 19, 21, 25, 29]

theorem sphere3D_clique4_and_indep11_witnesses :
    (sphere3DClique4.length = 4 ∧
     sphere3DClique4.all (fun u => sphere3DClique4.all (fun v => (u == v) || sphere3DEdge u v)) = true) ∧
    (sphere3DIndep11.length = 11 ∧
     sphere3DIndep11.all (fun u => sphere3DIndep11.all (fun v => !sphere3DEdge u v)) = true) := by
  decide

/-- Compact 3-coloring refutation tree with explicit neighbor blockers. -/
mutual
  inductive Branch3 where
    | forbid (u : Nat) : Branch3
    | sub (t : Ref3) : Branch3

  inductive Ref3 where
    | node (v : Nat) (b0 b1 b2 : Branch3) : Ref3
end

def hasAssign (assign : List (Nat × Nat)) (u col : Nat) : Bool :=
  assign.any (fun p => p.1 == u && p.2 == col)

mutual
  def checkBranch3 (edge : Nat → Nat → Bool) (assign : List (Nat × Nat)) (v col : Nat) : Branch3 → Bool
    | .forbid u => hasAssign assign u col && edge u v
    | .sub t => checkRef3 edge ((v, col) :: assign) t

  def checkRef3 (edge : Nat → Nat → Bool) (assign : List (Nat × Nat)) : Ref3 → Bool
    | .node v b0 b1 b2 =>
      decide (1 ≤ v ∧ v < 30) &&
      checkBranch3 edge assign v 0 b0 &&
      checkBranch3 edge assign v 1 b1 &&
      checkBranch3 edge assign v 2 b2
end

private theorem hasAssign_sound {assign : List (Nat × Nat)} {u col : Nat} {c : Nat → Nat}
    (hsat : ∀ p, p ∈ assign → c p.1 = p.2) (h : hasAssign assign u col = true) :
    c u = col := by
  induction assign with
  | nil => simp [hasAssign] at h
  | cons hd tl ih =>
    simp [hasAssign, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hu, hc⟩ | htl
    · have h1 := hsat hd (List.Mem.head tl)
      rw [← hu, h1, hc]
    · exact ih (fun p hp => hsat p (List.Mem.tail hd hp)) htl

/-- Universal soundness of `Ref3` against any proper 3-coloring on `{1..29}`. -/
theorem ref3_sound (edge : Nat → Nat → Bool) (c : Nat → Nat)
    (hc_lt : ∀ v, 1 ≤ v → v < 30 → c v < 3)
    (hc_prop : ∀ u v, 1 ≤ u → u < 30 → 1 ≤ v → v < 30 → edge u v = true → c u ≠ c v)
    (assign : List (Nat × Nat))
    (hassign_range : ∀ p, p ∈ assign → 1 ≤ p.1 ∧ p.1 < 30)
    (hsat : ∀ p, p ∈ assign → c p.1 = p.2)
    (t : Ref3) (hchk : checkRef3 edge assign t = true) : False := by
  match t with
  | .node v b0 b1 b2 =>
    simp [checkRef3, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hv1, hv30⟩, hb0⟩, hb1⟩, hb2⟩
    have hcv := hc_lt v hv1 hv30
    have handle : ∀ (k : Nat) (bk : Branch3), c v = k → checkBranch3 edge assign v k bk = true → False := by
      intro k bk hcvk hbk
      cases bk with
      | forbid u =>
        simp [checkBranch3, Bool.and_eq_true] at hbk
        have hcu := hasAssign_sound hsat hbk.1
        have hu_mem : ∃ p, p ∈ assign ∧ p.1 = u := by
          clear hc_prop hsat hcvk hcu hv1 hv30 hcv hb0 hb1 hb2 hassign_range
          have ha := hbk.1
          induction assign with
          | nil => simp [hasAssign] at ha
          | cons hd tl ih =>
            simp [hasAssign, Bool.or_eq_true, Bool.and_eq_true] at ha
            rcases ha with ⟨hu, _⟩ | htl
            · exact ⟨hd, List.Mem.head tl, hu⟩
            · rcases ih htl with ⟨p, hp, hpe⟩
              exact ⟨p, List.Mem.tail hd hp, hpe⟩
        rcases hu_mem with ⟨p, hp, hpu⟩
        have hur := hassign_range p hp
        rw [hpu] at hur
        exact hc_prop u v hur.1 hur.2 hv1 hv30 hbk.2 (hcu.trans hcvk.symm)
      | sub t' =>
        simp [checkBranch3] at hbk
        exact ref3_sound edge c hc_lt hc_prop ((v, k) :: assign)
          (fun p hp => by
            cases hp with
            | head => exact ⟨hv1, hv30⟩
            | tail _ htl => exact hassign_range p htl)
          (fun p hp => by
            cases hp with
            | head => exact hcvk
            | tail _ htl => exact hsat p htl)
          t' hbk
    by_cases h0 : c v = 0
    · exact handle 0 b0 h0 hb0
    · by_cases h1 : c v = 1
      · exact handle 1 b1 h1 hb1
      · exact handle 2 b2 (by omega) hb2

def sphere3DRef3Cert : Ref3 :=
  __REF3_LEAN__

private theorem sphere3D_ref3_checks :
    checkRef3 sphere3DEdge [(4, 0), (14, 1), (20, 2)] sphere3DRef3Cert = true := by
  decide

def ProperSphere3DColoring (k : Nat) (c : Nat → Nat) : Prop :=
  (∀ v, v < 30 → c v < k) ∧
  (∀ u v, u < 30 → v < 30 → sphere3DEdge u v = true → c u ≠ c v)

/-- Universal chromatic lower bound `chi(sphere3D) >= 5` (hence `chi(R^3, 1) >= 5`). -/
theorem sphere3D_no_proper_4_coloring (k : Nat) (c : Nat → Nat)
    (hcol : ProperSphere3DColoring k c) : 5 ≤ k := by
  by_contra hlt
  have hk4 : k ≤ 4 := by omega
  let c3 : Nat → Nat := fun v => if c v < c 0 then c v else c v - 1
  have hc3_lt : ∀ v, 1 ≤ v → v < 30 → c3 v < 3 := by
    intro v hv1 hv30
    have hcv := hcol.1 v hv30
    have hc0 := hcol.1 0 (by omega)
    have hne : c 0 ≠ c v := hcol.2 0 v (by omega) hv30 (sphere3D_universal_apex_0 v hv30 (by omega))
    dsimp [c3]
    split <;> omega
  have hc3_prop : ∀ u v, 1 ≤ u → u < 30 → 1 ≤ v → v < 30 → sphere3DEdge u v = true → c3 u ≠ c3 v := by
    intro u v hu1 hu30 hv1 hv30 hedge
    have hne := hcol.2 u v hu30 hv30 hedge
    have hne0u : c 0 ≠ c u := hcol.2 0 u (by omega) hu30 (sphere3D_universal_apex_0 u hu30 (by omega))
    have hne0v : c 0 ≠ c v := hcol.2 0 v (by omega) hv30 (sphere3D_universal_apex_0 v hv30 (by omega))
    dsimp [c3]
    split <;> split <;> omega
  have he4_14 : sphere3DEdge 4 14 = true := by decide
  have he4_20 : sphere3DEdge 4 20 = true := by decide
  have he14_20 : sphere3DEdge 14 20 = true := by decide
  have hd1 : c3 4 ≠ c3 14 := hc3_prop 4 14 (by omega) (by omega) (by omega) (by omega) he4_14
  have hd2 : c3 4 ≠ c3 20 := hc3_prop 4 20 (by omega) (by omega) (by omega) (by omega) he4_20
  have hd3 : c3 14 ≠ c3 20 := hc3_prop 14 20 (by omega) (by omega) (by omega) (by omega) he14_20
  have hb4 := hc3_lt 4 (by omega) (by omega)
  have hb14 := hc3_lt 14 (by omega) (by omega)
  have hb20 := hc3_lt 20 (by omega) (by omega)
  -- Relabel colors so `(4, 14, 20) -> (0, 1, 2)`
  let cNorm : Nat → Nat := fun v =>
    if c3 v == c3 4 then 0 else if c3 v == c3 14 then 1 else 2
  have hcn_lt : ∀ v, 1 ≤ v → v < 30 → cNorm v < 3 := by
    intro v _ _
    dsimp [cNorm]
    split <;> [omega; (split <;> omega)]
  have hcn_prop : ∀ u v, 1 ≤ u → u < 30 → 1 ≤ v → v < 30 → sphere3DEdge u v = true → cNorm u ≠ cNorm v := by
    intro u v hu1 hu30 hv1 hv30 hedge
    have hne := hc3_prop u v hu1 hu30 hv1 hv30 hedge
    have hbu := hc3_lt u hu1 hu30
    have hbv := hc3_lt v hv1 hv30
    dsimp [cNorm]
    by_cases hu4 : c3 u = c3 4 <;> by_cases hv4 : c3 v = c3 4 <;>
    by_cases hu14 : c3 u = c3 14 <;> by_cases hv14 : c3 v = c3 14 <;>
    simp_all <;> omega
  have hsat : ∀ p, p ∈ [(4, 0), (14, 1), (20, 2)] → cNorm p.1 = p.2 := by
    intro p hp
    cases hp with
    | head => simp [cNorm]
    | tail _ hp2 =>
      cases hp2 with
      | head =>
        have hne : (c3 14 == c3 4) = false := beq_false_of_ne (Ne.symm hd1)
        simp [cNorm, hne]
      | tail _ hp3 =>
        cases hp3 with
        | head =>
          have h1 : (c3 20 == c3 4) = false := beq_false_of_ne (Ne.symm hd2)
          have h2 : (c3 20 == c3 14) = false := beq_false_of_ne (Ne.symm hd3)
          simp [cNorm, h1, h2]
        | tail _ hnil => cases hnil
  have hrng : ∀ p, p ∈ [(4, 0), (14, 1), (20, 2)] → 1 ≤ p.1 ∧ p.1 < 30 := by
    intro p hp
    cases hp with
    | head => omega
    | tail _ hp2 =>
      cases hp2 with
      | head => omega
      | tail _ hp3 =>
        cases hp3 with
        | head => omega
        | tail _ hnil => cases hnil
  exact ref3_sound sphere3DEdge cNorm hcn_lt hcn_prop [(4, 0), (14, 1), (20, 2)] hrng hsat
    sphere3DRef3Cert sphere3D_ref3_checks

def sphere3DColoring5 : Array Nat :=
  #[0, 1, 1, 3, 2, 2, 2, 4, 2, 1, 2, 3, 1, 3, 3, 3, 3, 3, 3, 4, 1, 2, 1, 1, 2, 1, 2, 3, 2, 4]

theorem sphere3D_proper_5_coloring_witness :
    ProperSphere3DColoring 5 (fun v => sphere3DColoring5.getD v 0) := by
  have hb : allRange 30 (fun v => decide (sphere3DColoring5.getD v 0 < 5)) = true := by decide
  have he : allRange 30 (fun u => allRange 30 (fun v =>
    !sphere3DEdge u v || (sphere3DColoring5.getD u 0 != sphere3DColoring5.getD v 0))) = true := by decide
  refine ⟨fun v hv => of_decide_eq_true (allRange_sound hb v hv), ?_⟩
  intro u v hu hv hedge
  have h := allRange_sound (allRange_sound he u hu) v hv
  simp [hedge] at h
  exact h

-- -----------------------------------------------------------------------------
-- 1C. G449 (449v in Z[zeta_42]/49 -> Z[zeta_42]/7): 49x Scaling & F_43 Completeness
-- -----------------------------------------------------------------------------

structure Vec12 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
deriving DecidableEq

def zeroVec12 : Vec12 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def scaleVec12 (s : Int) (v : Vec12) : Vec12 :=
  ⟨s * v.c0, s * v.c1, s * v.c2, s * v.c3, s * v.c4, s * v.c5,
   s * v.c6, s * v.c7, s * v.c8, s * v.c9, s * v.c10, s * v.c11⟩

def subVec12 (u v : Vec12) : Vec12 :=
  ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3, u.c4 - v.c4, u.c5 - v.c5,
   u.c6 - v.c6, u.c7 - v.c7, u.c8 - v.c8, u.c9 - v.c9, u.c10 - v.c10, u.c11 - v.c11⟩

def div7Vec12 (v : Vec12) : Vec12 :=
  ⟨v.c0 / 7, v.c1 / 7, v.c2 / 7, v.c3 / 7, v.c4 / 7, v.c5 / 7,
   v.c6 / 7, v.c7 / 7, v.c8 / 7, v.c9 / 7, v.c10 / 7, v.c11 / 7⟩

def allDiv7Vec12 (v : Vec12) : Bool :=
  (v.c0 % 7 == 0) && (v.c1 % 7 == 0) && (v.c2 % 7 == 0) && (v.c3 % 7 == 0) &&
  (v.c4 % 7 == 0) && (v.c5 % 7 == 0) && (v.c6 % 7 == 0) && (v.c7 % 7 == 0) &&
  (v.c8 % 7 == 0) && (v.c9 % 7 == 0) && (v.c10 % 7 == 0) && (v.c11 % 7 == 0)

def dot12 (a d : Vec12) : Int :=
  a.c0 * d.c0 + a.c1 * d.c1 + a.c2 * d.c2 + a.c3 * d.c3 + a.c4 * d.c4 + a.c5 * d.c5 +
  a.c6 * d.c6 + a.c7 * d.c7 + a.c8 * d.c8 + a.c9 * d.c9 + a.c10 * d.c10 + a.c11 * d.c11

/-- Autocorrelation `ac_r = sum_{k=0}^{11-r} d_k * d_{k+r}` of `d ∈ Z[zeta_42]`. -/
def z42Autocorr (d : Vec12) : Vec12 where
  c0  := d.c0*d.c0 + d.c1*d.c1 + d.c2*d.c2 + d.c3*d.c3 + d.c4*d.c4 + d.c5*d.c5 +
         d.c6*d.c6 + d.c7*d.c7 + d.c8*d.c8 + d.c9*d.c9 + d.c10*d.c10 + d.c11*d.c11
  c1  := d.c0*d.c1 + d.c1*d.c2 + d.c2*d.c3 + d.c3*d.c4 + d.c4*d.c5 + d.c5*d.c6 +
         d.c6*d.c7 + d.c7*d.c8 + d.c8*d.c9 + d.c9*d.c10 + d.c10*d.c11
  c2  := d.c0*d.c2 + d.c1*d.c3 + d.c2*d.c4 + d.c3*d.c5 + d.c4*d.c6 + d.c5*d.c7 +
         d.c6*d.c8 + d.c7*d.c9 + d.c8*d.c10 + d.c9*d.c11
  c3  := d.c0*d.c3 + d.c1*d.c4 + d.c2*d.c5 + d.c3*d.c6 + d.c4*d.c7 + d.c5*d.c8 +
         d.c6*d.c9 + d.c7*d.c10 + d.c8*d.c11
  c4  := d.c0*d.c4 + d.c1*d.c5 + d.c2*d.c6 + d.c3*d.c7 + d.c4*d.c8 + d.c5*d.c9 +
         d.c6*d.c10 + d.c7*d.c11
  c5  := d.c0*d.c5 + d.c1*d.c6 + d.c2*d.c7 + d.c3*d.c8 + d.c4*d.c9 + d.c5*d.c10 +
         d.c6*d.c11
  c6  := d.c0*d.c6 + d.c1*d.c7 + d.c2*d.c8 + d.c3*d.c9 + d.c4*d.c10 + d.c5*d.c11
  c7  := d.c0*d.c7 + d.c1*d.c8 + d.c2*d.c9 + d.c3*d.c10 + d.c4*d.c11
  c8  := d.c0*d.c8 + d.c1*d.c9 + d.c2*d.c10 + d.c3*d.c11
  c9  := d.c0*d.c9 + d.c1*d.c10 + d.c2*d.c11
  c10 := d.c0*d.c10 + d.c1*d.c11
  c11 := d.c0*d.c11

/-- Exact step-by-step polynomial reduction of `d(x) * d(x^{-1})` modulo `Phi_42(x)`. -/
def z42ReduceAc (ac : Vec12) : Vec12 :=
  -- Step 0: s21[0..20] using x^{-r} = -x^{21-r}
  let s0 := ac.c0; let s1 := ac.c1; let s2 := ac.c2; let s3 := ac.c3
  let s4 := ac.c4; let s5 := ac.c5; let s6 := ac.c6; let s7 := ac.c7
  let s8 := ac.c8; let s9 := ac.c9
  let s10 := ac.c10 - ac.c11; let s11 := ac.c11 - ac.c10
  let s12 := -ac.c9; let s13 := -ac.c8; let s14 := -ac.c7; let s15 := -ac.c6
  let s16 := -ac.c5; let s17 := -ac.c4; let s18 := -ac.c3; let s19 := -ac.c2; let s20 := -ac.c1
  -- Reduce deg 20 down to deg 12 by Phi_42(x) = x^12 + x^11 - x^9 - x^8 + x^6 - x^4 - x^3 + x + 1
  -- deg 20 (sh = 8):
  let c := s20
  let s8 := s8 - c; let s9 := s9 - c; let s11 := s11 + c; let s12 := s12 + c
  let s14 := s14 - c; let s16 := s16 + c; let s17 := s17 + c; let s19 := s19 - c
  -- deg 19 (sh = 7):
  let c := s19
  let s7 := s7 - c; let s8 := s8 - c; let s10 := s10 + c; let s11 := s11 + c
  let s13 := s13 - c; let s15 := s15 + c; let s16 := s16 + c; let s18 := s18 - c
  -- deg 18 (sh = 6):
  let c := s18
  let s6 := s6 - c; let s7 := s7 - c; let s9 := s9 + c; let s10 := s10 + c
  let s12 := s12 - c; let s14 := s14 + c; let s15 := s15 + c; let s17 := s17 - c
  -- deg 17 (sh = 5):
  let c := s17
  let s5 := s5 - c; let s6 := s6 - c; let s8 := s8 + c; let s9 := s9 + c
  let s11 := s11 - c; let s13 := s13 + c; let s14 := s14 + c; let s16 := s16 - c
  -- deg 16 (sh = 4):
  let c := s16
  let s4 := s4 - c; let s5 := s5 - c; let s7 := s7 + c; let s8 := s8 + c
  let s10 := s10 - c; let s12 := s12 + c; let s13 := s13 + c; let s15 := s15 - c
  -- deg 15 (sh = 3):
  let c := s15
  let s3 := s3 - c; let s4 := s4 - c; let s6 := s6 + c; let s7 := s7 + c
  let s9 := s9 - c; let s11 := s11 + c; let s12 := s12 + c; let s14 := s14 - c
  -- deg 14 (sh = 2):
  let c := s14
  let s2 := s2 - c; let s3 := s3 - c; let s5 := s5 + c; let s6 := s6 + c
  let s8 := s8 - c; let s10 := s10 + c; let s11 := s11 + c; let s13 := s13 - c
  -- deg 13 (sh = 1):
  let c := s13
  let s1 := s1 - c; let s2 := s2 - c; let s4 := s4 + c; let s5 := s5 + c
  let s7 := s7 - c; let s9 := s9 + c; let s10 := s10 + c; let s12 := s12 - c
  -- deg 12 (sh = 0):
  let c := s12
  let s0 := s0 - c; let s1 := s1 - c; let s3 := s3 + c; let s4 := s4 + c
  let s6 := s6 - c; let s8 := s8 + c; let s9 := s9 + c; let s11 := s11 - c
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩

def z42NormSq (d : Vec12) : Vec12 := z42ReduceAc (z42Autocorr d)

def z42IsUnitTarget (target : Int) (d : Vec12) : Bool :=
  let r := z42NormSq d
  (r.c0 == target) && (r.c1 == 0) && (r.c2 == 0) && (r.c3 == 0) &&
  (r.c4 == 0) && (r.c5 == 0) && (r.c6 == 0) && (r.c7 == 0) &&
  (r.c8 == 0) && (r.c9 == 0) && (r.c10 == 0) && (r.c11 == 0)

def z42IsUnit49 (d : Vec12) : Bool := z42IsUnitTarget 2401 d
def z42IsUnit7 (d : Vec12) : Bool := z42IsUnitTarget 49 d

/-- Universal algebraic `49x` scaling theorem for `Z[zeta_42]` reduced norm squared. -/
theorem z42NormSq_scale7_universal (d : Vec12) :
    z42NormSq (scaleVec12 7 d) = scaleVec12 49 (z42NormSq d) := by
  have hac : z42Autocorr (scaleVec12 7 d) = scaleVec12 49 (z42Autocorr d) := by
    unfold z42Autocorr scaleVec12
    cases d
    simp only [Vec12.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have hlin : ∀ ac : Vec12, z42ReduceAc (scaleVec12 49 ac) = scaleVec12 49 (z42ReduceAc ac) := by
    intro ac
    unfold z42ReduceAc scaleVec12
    cases ac
    simp only [Vec12.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  unfold z42NormSq
  rw [hac, hlin]

/-- Exact `49x` norm-check equivalence: `2401 = 7^4` on `7 * d` iff `49 = 7^2` on `d`. -/
theorem z42IsUnit49_iff_z42IsUnit7 (d : Vec12) :
    z42IsUnit49 (scaleVec12 7 d) = z42IsUnit7 d := by
  unfold z42IsUnit49 z42IsUnit7 z42IsUnitTarget
  rw [z42NormSq_scale7_universal]
  unfold scaleVec12
  generalize z42NormSq d = r
  cases r
  simp only
  by_cases h0 : c0 = 49 <;> by_cases h1 : c1 = 0 <;> by_cases h2 : c2 = 0 <;>
  by_cases h3 : c3 = 0 <;> by_cases h4 : c4 = 0 <;> by_cases h5 : c5 = 0 <;>
  by_cases h6 : c6 = 0 <;> by_cases h7 : c7 = 0 <;> by_cases h8 : c8 = 0 <;>
  by_cases h9 : c9 = 0 <;> by_cases h10 : c10 = 0 <;> by_cases h11 : c11 = 0 <;>
  simp_all <;> omega
'''

    # Emit the 3 F_43 conjugate root pair definitions and universal homomorphism theorem!
    for tag, r, ri, a_str, b_str, ac_comb, q_quad, lin_w in f43_defs:
        lean_code += f'''
def f43PowA_{tag} : Vec12 := {a_str}
def f43PowB_{tag} : Vec12 := {b_str}

private theorem f43_quad_mod_{tag} (d : Vec12) :
    dot12 f43PowA_{tag} d * dot12 f43PowB_{tag} d -
    (let ac := z42Autocorr d; {ac_comb}) = 43 * ({q_quad}) := by
  unfold dot12 f43PowA_{tag} f43PowB_{tag} z42Autocorr
  cases d
  dsimp only
  grind

private theorem f43_lin_mod_{tag} (ac : Vec12) :
    dot12 f43PowA_{tag} (z42ReduceAc ac) - ({ac_comb}) = 43 * ({lin_w}) := by
  unfold dot12 f43PowA_{tag} z42ReduceAc
  cases ac
  dsimp only
  omega
'''

    lean_code += '''
def eval43Nat (p d : Vec12) : Nat :=
  (dot12 p d % 43).toNat

def passF43Pair (a b d : Vec12) : Bool :=
  (eval43Nat a d * eval43Nat b d) % 43 == 6

/-- Universal `F_43` cyclotomic evaluation homomorphism for all 3 split conjugate pairs of `Phi_42(x)`. -/
theorem z42_eval43_homomorphism_universal (d : Vec12) (h : z42IsUnit7 d = true) :
    passF43Pair f43PowA_1 f43PowB_1 d = true ∧
    passF43Pair f43PowA_5 f43PowB_5 d = true ∧
    passF43Pair f43PowA_11 f43PowB_11 d = true := by
  unfold z42IsUnit7 z42IsUnitTarget at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩, hc9⟩, hc10⟩, hc11⟩
  have hnorm_eval : ∀ p : Vec12, p.c0 = 1 → dot12 p (z42NormSq d) = 49 := by
    intro p hp0
    unfold dot12
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hp0]
    omega
  have mk_pair : ∀ (p q : Vec12) (hp0 : p.c0 = 1) (K : Int),
      dot12 p d * dot12 q d - dot12 p (z42NormSq d) = 43 * K →
      passF43Pair p q d = true := by
    intro p q hp0 K hdiff
    have h49 := hnorm_eval p hp0
    have hmod_int : (dot12 p d * dot12 q d) % 43 = 6 := by omega
    have hmod_mul : ((dot12 p d % 43) * (dot12 q d % 43)) % 43 = 6 := by
      rw [← Int.mul_emod]
      exact hmod_int
    have ha_nn : 0 ≤ dot12 p d % 43 := Int.emod_nonneg _ (by decide)
    have hb_nn : 0 ≤ dot12 q d % 43 := Int.emod_nonneg _ (by decide)
    have ha_lt : dot12 p d % 43 < 43 := Int.emod_lt_of_pos _ (by decide)
    have hb_lt : dot12 q d % 43 < 43 := Int.emod_lt_of_pos _ (by decide)
    unfold passF43Pair eval43Nat
    simp only [beq_iff_eq]
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 := f43_quad_mod_1 d
    have h2 := f43_lin_mod_1 (z42Autocorr d)
    exact mk_pair f43PowA_1 f43PowB_1 rfl _ (by unfold z42NormSq; omega)
  · have h1 := f43_quad_mod_5 d
    have h2 := f43_lin_mod_5 (z42Autocorr d)
    exact mk_pair f43PowA_5 f43PowB_5 rfl _ (by unfold z42NormSq; omega)
  · have h1 := f43_quad_mod_11 d
    have h2 := f43_lin_mod_11 (z42Autocorr d)
    exact mk_pair f43PowA_11 f43PowB_11 rfl _ (by unfold z42NormSq; omega)

/-- Verbatim 449 original `Z[zeta_42]/49` vertex vectors of `G449`, chunked `15 x <=32` for `O(1)` depth. -/
def g449OrigChunks : Array (Array Vec12) := #[
__G449_ORIG_CHUNKS__
]

def g449OrigVec (i : Nat) : Vec12 :=
  (g449OrigChunks.getD (i / 32) #[]).getD (i % 32) zeroVec12

def g449RedVec (i : Nat) : Vec12 :=
  div7Vec12 (g449OrigVec i)

def g449GeoEdge (i j : Nat) : Bool :=
  z42IsUnit7 (subVec12 (g449RedVec i) (g449RedVec j))

/-- Sorted upper-triangle neighbor lists (`j > i`) of the 2,198 unit edges of `G449`, chunked `15 x <=32`. -/
def g449UpperAdjChunks : Array (Array (List Nat)) := #[
__G449_ADJ_CHUNKS__
]

def g449UpperAdj (i : Nat) : List Nat :=
  (g449UpperAdjChunks.getD (i / 32) #[]).getD (i % 32) []

def g449HasEdge (i j : Nat) : Bool :=
  if i < j then (g449UpperAdj i).contains j
  else if j < i then (g449UpperAdj j).contains i
  else false

/-- All 449 vertices of `G449` have all `449 * 12 = 5,388` coordinates divisible by `7`. -/
theorem g449_all_5388_coords_divisible_by_7 :
    (g449OrigChunks.foldl (fun acc c => acc + c.size) 0) = 449 ∧
    allRange 449 (fun i => allDiv7Vec12 (g449OrigVec i)) = true ∧
    allRange 449 (fun i => scaleVec12 7 (g449RedVec i) == g449OrigVec i) = true := by
  decide

/-- Precomputed 6-tuple of `F_43` evaluations per vertex (chunked `15 x <=32`). -/
structure Ev6 where
  a1 : Nat
  b1 : Nat
  a5 : Nat
  b5 : Nat
  a11 : Nat
  b11 : Nat

def computeEv6 (v : Vec12) : Ev6 :=
  ⟨eval43Nat f43PowA_1 v, eval43Nat f43PowB_1 v,
   eval43Nat f43PowA_5 v, eval43Nat f43PowB_5 v,
   eval43Nat f43PowA_11 v, eval43Nat f43PowB_11 v⟩

def ev6PassAll3 (ei ej : Ev6) : Bool :=
  (((ei.a1 + 43 - ej.a1) * (ei.b1 + 43 - ej.b1)) % 43 == 6) &&
  (((ei.a5 + 43 - ej.a5) * (ei.b5 + 43 - ej.b5)) % 43 == 6) &&
  (((ei.a11 + 43 - ej.a11) * (ei.b11 + 43 - ej.b11)) % 43 == 6)

private theorem ev6_diff_mod43 (p u v : Vec12) :
    ((eval43Nat p u + 43 - eval43Nat p v) % 43) = eval43Nat p (subVec12 u v) := by
  have hsub : dot12 p (subVec12 u v) = dot12 p u - dot12 p v := by
    unfold dot12 subVec12
    cases p; cases u; cases v
    dsimp only
    grind
  unfold eval43Nat
  rw [hsub]
  have hu0 : 0 ≤ dot12 p u % 43 := Int.emod_nonneg _ (by decide)
  have hu43 : dot12 p u % 43 < 43 := Int.emod_lt_of_pos _ (by decide)
  have hv0 : 0 ≤ dot12 p v % 43 := Int.emod_nonneg _ (by decide)
  have hv43 : dot12 p v % 43 < 43 := Int.emod_lt_of_pos _ (by decide)
  have hsub_mod : (dot12 p u - dot12 p v) % 43 = ((dot12 p u % 43) - (dot12 p v % 43)) % 43 := by
    rw [Int.sub_emod]
  rw [hsub_mod]
  omega

private theorem g449GeoEdge_imp_ev6PassAll3 (i j : Nat) (h : g449GeoEdge i j = true) :
    ev6PassAll3 (computeEv6 (g449RedVec i)) (computeEv6 (g449RedVec j)) = true := by
  have ⟨h1, h5, h11⟩ := z42_eval43_homomorphism_universal (subVec12 (g449RedVec i) (g449RedVec j)) h
  unfold passF43Pair at h1 h5 h11
  unfold ev6PassAll3 computeEv6
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h5 h11 ⊢
  have mk : ∀ (p q : Vec12),
      (eval43Nat p (subVec12 (g449RedVec i) (g449RedVec j)) *
       eval43Nat q (subVec12 (g449RedVec i) (g449RedVec j))) % 43 = 6 →
      ((eval43Nat p (g449RedVec i) + 43 - eval43Nat p (g449RedVec j)) *
       (eval43Nat q (g449RedVec i) + 43 - eval43Nat q (g449RedVec j))) % 43 = 6 := by
    intro p q hmul
    rw [Nat.mul_mod, ev6_diff_mod43 p, ev6_diff_mod43 q, ← Nat.mul_mod]
    exact hmul
  exact ⟨⟨mk f43PowA_1 f43PowB_1 h1, mk f43PowA_5 f43PowB_5 h5⟩, mk f43PowA_11 f43PowB_11 h11⟩

def g449Ev6Chunks : Array (Array Ev6) :=
  g449OrigChunks.map (fun chunk => chunk.map (fun v => computeEv6 (div7Vec12 v)))

def g449Ev6 (i : Nat) : Ev6 :=
  (g449Ev6Chunks.getD (i / 32) #[]).getD (i % 32) ⟨0, 0, 0, 0, 0, 0⟩

private theorem g449Ev6_eq (i : Nat) (hi : i < 449) :
    g449Ev6 i = computeEv6 (g449RedVec i) := by
  have hchk : allRange 449 (fun idx =>
    let e1 := g449Ev6 idx
    let e2 := computeEv6 (g449RedVec idx)
    (e1.a1 == e2.a1) && (e1.b1 == e2.b1) && (e1.a5 == e2.a5) &&
    (e1.b5 == e2.b5) && (e1.a11 == e2.a11) && (e1.b11 == e2.b11)) = true := by decide
  have h := allRange_sound hchk i hi
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  cases he1 : g449Ev6 i
  cases he2 : computeEv6 (g449RedVec i)
  simp_all

/-- Fast chunk-level check: for every `i < j < 449`, if `j` is NOT in `g449UpperAdj i`, then `ev6PassAll3 = false`. -/
def checkG449ChunkPair (ci cj : Nat) : Bool :=
  let cI := g449Ev6Chunks.getD ci #[]
  let cJ := g449Ev6Chunks.getD cj #[]
  let aI := g449UpperAdjChunks.getD ci #[]
  allRange cI.size (fun oi =>
    let i := ci * 32 + oi
    let ei := cI.getD oi ⟨0, 0, 0, 0, 0, 0⟩
    let adj := aI.getD oi []
    allRange cJ.size (fun oj =>
      let j := cj * 32 + oj
      if i < j then
        let ej := cJ.getD oj ⟨0, 0, 0, 0, 0, 0⟩
        if ev6PassAll3 ei ej then adj.contains j else true
      else true))

private theorem g449_no_missing_edges_check :
    allRange 15 (fun ci => allRange 15 (fun cj => !(ci ≤ cj) || checkG449ChunkPair ci cj)) = true := by
  decide

private theorem g449_all_listed_edges_valid_check :
    allRange 449 (fun i =>
      (g449UpperAdj i).all (fun j => decide (i < j ∧ j < 449) && g449GeoEdge i j)) = true := by
  decide

private theorem g449_upper_edge_count_2198 :
    (List.range 449).foldl (fun acc i => acc + (g449UpperAdj i).length) 0 = 2198 := by
  decide

/-- Exact completeness of `G449`'s 2,198 geometric `Z[zeta_42]/7` unit-distance edges across all `100,576` pairs! -/
theorem g449_unit_edges_exact_2198_complete :
    (List.range 449).foldl (fun acc i => acc + (g449UpperAdj i).length) 0 = 2198 ∧
    (∀ i j, i < j → j < 449 → g449GeoEdge i j = (g449UpperAdj i).contains j) := by
  refine ⟨g449_upper_edge_count_2198, ?_⟩
  intro i j hij hj
  cases hmem : (g449UpperAdj i).contains j
  · -- Not in list: prove g449GeoEdge i j = false via F_43 completeness check
    cases hgeo : g449GeoEdge i j
    · rfl
    · exfalso
      have hev := g449GeoEdge_imp_ev6PassAll3 i j hgeo
      rw [← g449Ev6_eq i (by omega), ← g449Ev6_eq j hj] at hev
      have hci : i / 32 < 15 := by omega
      have hcj : j / 32 < 15 := by omega
      have hcicj : i / 32 ≤ j / 32 := Nat.div_le_div_right (by omega)
      have hcp := allRange_sound (allRange_sound g449_no_missing_edges_check (i / 32) hci) (j / 32) hcj
      have hle_f : (!(i / 32 ≤ j / 32)) = false := by simp [hcicj]
      simp [hle_f] at hcp
      unfold checkG449ChunkPair at hcp
      have hsz : ∀ c, c < 15 → (g449Ev6Chunks.getD c #[]).size = if c < 14 then 32 else 1 := by
        have hs : allRange 15 (fun c => (g449Ev6Chunks.getD c #[]).size == if c < 14 then 32 else 1) = true := by decide
        intro c hc; exact beq_iff_eq.mp (allRange_sound hs c hc)
      have hoi : i % 32 < (g449Ev6Chunks.getD (i / 32) #[]).size := by
        rw [hsz (i / 32) hci]; omega
      have hoj : j % 32 < (g449Ev6Chunks.getD (j / 32) #[]).size := by
        rw [hsz (j / 32) hcj]; omega
      have hpair := allRange_sound (allRange_sound hcp (i % 32) hoi) (j % 32) hoj
      have hi_eq : i / 32 * 32 + i % 32 = i := by omega
      have hj_eq : j / 32 * 32 + j % 32 = j := by omega
      simp only [hi_eq, hj_eq, hij, ↓reduceIte] at hpair
      change (if ev6PassAll3 (g449Ev6 i) (g449Ev6 j) then (g449UpperAdj i).contains j else true) = true at hpair
      rw [hev, hmem] at hpair
      cases hpair
  · -- In list: valid by g449_all_listed_edges_valid_check
    have hl := allRange_sound g449_all_listed_edges_valid_check i (by omega)
    have hm := list_all_mem hl j (mem_of_contains_true hmem)
    simp [Bool.and_eq_true] at hm
    exact hm.2

def g449Degree (v : Nat) : Nat :=
  (g449UpperAdj v).length +
  (List.range 449).foldl (fun acc u => if u < v && (g449UpperAdj u).contains v then acc + 1 else acc) 0

def g449TriangleCount : Nat :=
  (List.range 449).foldl (fun acc a =>
    let adjA := g449UpperAdj a
    acc + adjA.foldl (fun acc2 b =>
      let adjB := g449UpperAdj b
      acc2 + (adjA.filter (fun c => b < c && adjB.contains c)).length) 0) 0

theorem g449_degree_bounds_and_483_triangles :
    allRange 449 (fun v => decide (5 ≤ g449Degree v ∧ g449Degree v ≤ 25)) = true ∧
    (g449Degree 0 ≤ 25) ∧
    ((List.range 449).any (fun v => g449Degree v == 5)) = true ∧
    ((List.range 449).any (fun v => g449Degree v == 25)) = true ∧
    g449TriangleCount = 483 := by
  decide

private theorem g449_no_k4_table :
    allRange 449 (fun a =>
      let adjA := g449UpperAdj a
      adjA.all (fun b =>
        let adjB := g449UpperAdj b
        adjA.all (fun c =>
          !(b < c && adjB.contains c) ||
          let adjC := g449UpperAdj c
          adjA.all (fun d => !(c < d && adjB.contains d && adjC.contains d))))) = true := by
  decide

/-- Universal geometric `K_4`-freeness of `G449` in `Z[zeta_42]/7` (using full edge completeness!). -/
theorem g449_zero_K4_geometric (a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 449)
    (eab : g449GeoEdge a b = true) (eac : g449GeoEdge a c = true) (ead : g449GeoEdge a d = true)
    (ebc : g449GeoEdge b c = true) (ebd : g449GeoEdge b d = true) (ecd : g449GeoEdge c d = true) :
    False := by
  have hcomp := g449_unit_edges_exact_2198_complete.2
  have mb : (g449UpperAdj a).contains b = true := by rw [← hcomp a b hab (by omega)]; exact eab
  have mc : (g449UpperAdj a).contains c = true := by rw [← hcomp a c (by omega) (by omega)]; exact eac
  have md : (g449UpperAdj a).contains d = true := by rw [← hcomp a d (by omega) hd]; exact ead
  have mbc : (g449UpperAdj b).contains c = true := by rw [← hcomp b c hbc (by omega)]; exact ebc
  have mbd : (g449UpperAdj b).contains d = true := by rw [← hcomp b d (by omega) hd]; exact ebd
  have mcd : (g449UpperAdj c).contains d = true := by rw [← hcomp c d hcd hd]; exact ecd
  have h1 := allRange_sound g449_no_k4_table a (by omega)
  have h2 := list_all_mem h1 b (mem_of_contains_true mb)
  have h3 := list_all_mem h2 c (mem_of_contains_true mc)
  have h4 := list_all_mem (by simpa [hbc, mbc] using h3) d (mem_of_contains_true md)
  simp [hcd, mbd, mcd] at h4

-- =============================================================================
-- PILLAR 2 (U-2): H_54 BUNKBED BELL-5 TRANSFER OPERATOR & LONELY RUNNER k = 7
-- =============================================================================

-- -----------------------------------------------------------------------------
-- 2A. H_54 Bell-5 52-State Exact Edge-by-Edge Transfer Operator & Phase Window
-- -----------------------------------------------------------------------------

/-- All `B_5 = 52` canonical restricted growth strings (partitions of `{A, B, C, u, cur}`). -/
def bell5States : List (Nat × Nat × Nat × Nat × Nat) := [
  __BELL5_LIST__
]

def normRgs5 (a b c d e : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let a' := 0
  let b' := if b == a then 0 else 1
  let next2 := if b == a then 1 else 2
  let c' := if c == a then a' else if c == b then b' else next2
  let next3 := if c == a || c == b then next2 else next2 + 1
  let d' := if d == a then a' else if d == b then b' else if d == c then c' else next3
  let next4 := if d == a || d == b || d == c then next3 else next3 + 1
  let e' := if e == a then a' else if e == b then b' else if e == c then c' else if e == d then d' else next4
  (a', b', c', d', e')

def isCanonicalRgs5 (p : Nat × Nat × Nat × Nat × Nat) : Bool :=
  normRgs5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 == p

def rgsIndex (p : Nat × Nat × Nat × Nat × Nat) : Nat :=
  let rec go (idx : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Nat
    | [] => 52
    | x :: xs => if x == p then idx else go (idx + 1) xs
  go 0 bell5States

def rgsForget (p : Nat × Nat × Nat × Nat × Nat) : Nat :=
  rgsIndex (normRgs5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 99)

def rgsMergeHub (h : Nat) (p : Nat × Nat × Nat × Nat × Nat) : Nat :=
  let (a, b, c, d, e) := p
  let target := if h == 0 then a else if h == 1 then b else c
  let lo := if target < e then target else e
  let hi := if target < e then e else target
  let rep := fun x => if x == hi then lo else x
  rgsIndex (normRgs5 (rep a) (rep b) (rep c) (rep d) (rep e))

theorem bell5_count_52_canonical_distinct :
    bell5States.length = 52 ∧
    bell5States.all isCanonicalRgs5 = true ∧
    allRange 52 (fun i => allRange 52 (fun j =>
      !(i < j) || (bell5States.getD i (0,0,0,0,0) != bell5States.getD j (0,0,0,0,0)))) = true := by
  decide

/-- Flat `52`-coordinate vector for `O(1)` kernel projection and zero-list-overhead Bell-5 DP. -/
structure Vec52 where
__VEC52_FIELDS__

def mass52 (v : Vec52) : Nat :=
  __VEC52_MASS__

def addVec52 (u w : Vec52) : Vec52 where
__VEC52_ADD__

def scaleVec52 (c : Nat) (v : Vec52) : Vec52 where
__VEC52_SCALE__

def toList52 (v : Vec52) : List Nat :=
__VEC52_TOLIST__

def unitVec52 (k : Nat) : Vec52 where
__VEC52_UNIT__

__MAP_FORGET__

__MAP_HUB0__

__MAP_HUB1__

__MAP_HUB2__

private theorem mass_addVec52 (u w : Vec52) : mass52 (addVec52 u w) = mass52 u + mass52 w := by
  unfold mass52 addVec52; omega

private theorem mass_scaleVec52 (c : Nat) (v : Vec52) : mass52 (scaleVec52 c v) = c * mass52 v := by
  unfold mass52 scaleVec52
  simp only [Nat.mul_add]

private theorem mass_mapForget (v : Vec52) : mass52 (mapForget v) = mass52 v := by
  unfold mass52 mapForget; omega

private theorem mass_mapHub0 (v : Vec52) : mass52 (mapHub0 v) = mass52 v := by
  unfold mass52 mapHub0; omega

private theorem mass_mapHub1 (v : Vec52) : mass52 (mapHub1 v) = mass52 v := by
  unfold mass52 mapHub1; omega

private theorem mass_mapHub2 (v : Vec52) : mass52 (mapHub2 v) = mass52 v := by
  unfold mass52 mapHub2; omega

/-- Edge-step mass conservation for any mass-preserving Bell-5 transition operator `M`. -/
theorem stepEdge_mass_conserved (M : Vec52 → Vec52) (hM : ∀ v, mass52 (M v) = mass52 v)
    (num q : Nat) (v : Vec52) :
    mass52 (addVec52 (scaleVec52 num (M v)) (scaleVec52 q v)) = (num + q) * mass52 v := by
  rw [mass_addVec52, mass_scaleVec52, mass_scaleVec52, hM, ← Nat.add_mul]

/-- Exact match between the `Vec52` transition maps and the canonical RGS union-find definitions on all 52 states. -/
theorem h54_transfer_maps_in_bounds :
    allRange 52 (fun i =>
      let p := bell5States.getD i (0, 0, 0, 0, 0)
      (toList52 (mapForget (unitVec52 i)) == toList52 (unitVec52 (rgsForget p))) &&
      (toList52 (mapHub0 (unitVec52 i)) == toList52 (unitVec52 (rgsMergeHub 0 p))) &&
      (toList52 (mapHub1 (unitVec52 i)) == toList52 (unitVec52 (rgsMergeHub 1 p))) &&
      (toList52 (mapHub2 (unitVec52 i)) == toList52 (unitVec52 (rgsMergeHub 2 p))) &&
      decide (rgsForget p < 52 ∧ rgsMergeHub 0 p < 52 ∧ rgsMergeHub 1 p < 52 ∧ rgsMergeHub 2 p < 52)) = true := by
  decide

inductive H54EdgeKind where
  | path : H54EdgeKind
  | hub0 : H54EdgeKind
  | hub1 : H54EdgeKind
  | hub2 : H54EdgeKind
deriving DecidableEq

def h54HasSpoke (h k : Nat) : Bool :=
  if h == 0 then (k <= 9) || (26 <= k && k <= 35)
  else if h == 1 then (16 <= k && k <= 45)
  else (k <= 19) || (41 <= k && k <= 50)

def h54VertexEdges (k : Nat) : List H54EdgeKind :=
  (if k > 0 then [.path] else []) ++
  (if h54HasSpoke 0 k then [.hub0] else []) ++
  (if h54HasSpoke 1 k then [.hub1] else []) ++
  (if h54HasSpoke 2 k then [.hub2] else [])

def h54EdgeSchedule : List H54EdgeKind :=
  (List.range 51).flatMap h54VertexEdges

theorem h54_edge_and_spoke_counts :
    h54EdgeSchedule.length = 130 ∧
    (h54EdgeSchedule.filter (· == .path)).length = 50 ∧
    (h54EdgeSchedule.filter (· == .hub0)).length = 20 ∧
    (h54EdgeSchedule.filter (· == .hub1)).length = 30 ∧
    (h54EdgeSchedule.filter (· == .hub2)).length = 30 := by
  decide

def applyH54Edge (num q : Nat) (v : Vec52) : H54EdgeKind → Vec52
  | .path => addVec52 (scaleVec52 q (mapForget v)) (scaleVec52 num v)
  | .hub0 => addVec52 (scaleVec52 num (mapHub0 v)) (scaleVec52 q v)
  | .hub1 => addVec52 (scaleVec52 num (mapHub1 v)) (scaleVec52 q v)
  | .hub2 => addVec52 (scaleVec52 num (mapHub2 v)) (scaleVec52 q v)

def runH54Schedule (num q : Nat) (v : Vec52) : List H54EdgeKind → Vec52
  | [] => v
  | e :: es => runH54Schedule num q (applyH54Edge num q v e) es

def h54InitVec : Vec52 := unitVec52 __INIT_IDX__

def runH54 (num q : Nat) : Vec52 :=
  runH54Schedule num q h54InitVec h54EdgeSchedule

private theorem mass_applyH54Edge (num q : Nat) (v : Vec52) (e : H54EdgeKind) :
    mass52 (applyH54Edge num q v e) = (num + q) * mass52 v := by
  cases e with
  | path =>
    unfold applyH54Edge
    rw [stepEdge_mass_conserved mapForget mass_mapForget q num v, Nat.add_comm]
  | hub0 => exact stepEdge_mass_conserved mapHub0 mass_mapHub0 num q v
  | hub1 => exact stepEdge_mass_conserved mapHub1 mass_mapHub1 num q v
  | hub2 => exact stepEdge_mass_conserved mapHub2 mass_mapHub2 num q v

private theorem mass_runH54Schedule (num q : Nat) (es : List H54EdgeKind) :
    ∀ v : Vec52, mass52 (runH54Schedule num q v es) = (num + q) ^ es.length * mass52 v := by
  induction es with
  | nil => intro v; simp [runH54Schedule]
  | cons e tl ih =>
    intro v
    simp only [runH54Schedule, List.length_cons]
    rw [ih, mass_applyH54Edge, Nat.pow_succ]
    grind

/-- Universal exact mass conservation `sum(D_50) = (num + q)^130` for ALL `num, q : Nat`. -/
theorem h54_mass_conservation_universal (num q : Nat) :
    mass52 (runH54 num q) = (num + q) ^ 130 := by
  unfold runH54
  rw [mass_runH54Schedule, h54_edge_and_spoke_counts.1]
  have h1 : mass52 h54InitVec = 1 := by decide
  rw [h1, Nat.mul_one]

/-- Exact 7-vertex glued graph connectivity for the `52 x 52` Bunkbed kernel `Q(i, j) ∈ {-1, 0, +1}`. -/
def glueAdj (p1 p2 : Nat × Nat × Nat × Nat × Nat) (u v : Nat) : Bool :=
  let g1 := fun x =>
    if x == 0 then p1.1 else if x == 1 then p1.2.1 else if x == 2 then p1.2.2.1
    else if x == 3 then p1.2.2.2.1 else p1.2.2.2.2
  let g2 := fun x =>
    if x == 0 then p2.1 else if x == 1 then p2.2.1 else if x == 2 then p2.2.2.1
    else if x == 5 then p2.2.2.2.1 else p2.2.2.2.2
  let in1 := u < 5 && v < 5 && (g1 u == g1 v)
  let in2 := (u < 3 || u == 5 || u == 6) && (v < 3 || v == 5 || v == 6) && (g2 u == g2 v)
  (u == v) || in1 || in2

def glueReach7 (p1 p2 : Nat × Nat × Nat × Nat × Nat) (src dst : Nat) : Bool :=
  let step (mask : List Bool) : List Bool :=
    (List.range 7).map (fun v =>
      (List.range 7).any (fun u => mask.getD u false && glueAdj p1 p2 u v))
  let m0 := (List.range 7).map (fun v => v == src)
  let m6 := step (step (step (step (step (step m0)))))
  m6.getD dst false

/-- `Q(i, j) = +1` (stay-only), `-1` (cross-only), `0` (neutral). -/
def h54KernelQ (i j : Nat) : Int :=
  let p1 := bell5States.getD i (0, 0, 0, 0, 0)
  let p2 := bell5States.getD j (0, 0, 0, 0, 0)
  let gp := glueReach7 p1 p2 3 4
  let gm := glueReach7 p1 p2 3 6
  if gp && !gm then 1 else if gm && !gp then -1 else 0

theorem h54_glue_kernel_Q_symmetric_and_counts :
    allRange 52 (fun i => allRange 52 (fun j => h54KernelQ i j == h54KernelQ j i)) = true ∧
    (List.range 52).foldl (fun acc i => acc + (List.range 52).foldl (fun a2 j =>
      if h54KernelQ i j == 1 then a2 + 1 else a2) 0) 0 = 691 ∧
    (List.range 52).foldl (fun acc i => acc + (List.range 52).foldl (fun a2 j =>
      if h54KernelQ i j == -1 then a2 + 1 else a2) 0) 0 = 329 ∧
    (List.range 52).foldl (fun acc i => acc + (List.range 52).foldl (fun a2 j =>
      if h54KernelQ i j == 0 then a2 + 1 else a2) 0) 0 = 1684 := by
  decide

/-- Precomputed sparse lists of `(i, j)` pairs where `Q(i, j) = +1` (`691` pairs) and `Q(i, j) = -1` (`329` pairs). -/
def h54StayPairs : List (Nat × Nat) :=
  (List.range 52).flatMap (fun i =>
    (List.range 52).filterMap (fun j => if h54KernelQ i j == 1 then some (i, j) else none))

def h54CrossPairs : List (Nat × Nat) :=
  (List.range 52).flatMap (fun i =>
    (List.range 52).filterMap (fun j => if h54KernelQ i j == -1 then some (i, j) else none))

def evalPairsSum (v : Vec52) (pairs : List (Nat × Nat)) : Nat :=
  let arr := (toList52 v).toArray
  pairs.foldl (fun acc p => acc + arr.getD p.1 0 * arr.getD p.2 0) 0

def h54Stay (num q : Nat) : Nat := evalPairsSum (runH54 num q) h54StayPairs
def h54Cross (num q : Nat) : Nat := evalPairsSum (runH54 num q) h54CrossPairs
def h54Gap (num q : Nat) : Int := (h54Stay num q : Int) - (h54Cross num q : Int)

theorem h54_p_half_exact_mass :
    mass52 (runH54 1 1) = 2 ^ 130 :=
  h54_mass_conservation_universal 1 1

/-- Kernel-checked discharge of the `H_54` exact gap at `p = 1/2` (0 `#guard`, 0 VM trust!). -/
theorem h54_p_half_exact_stay_and_cross_gap :
    h54Gap 1 1 = -44048346544912417043202761606423595644343 := by
  decide

theorem h54_p_half_refutes_bunkbed :
    h54Stay 1 1 < h54Cross 1 1 := by
  have h := h54_p_half_exact_stay_and_cross_gap
  unfold h54Gap at h
  omega

theorem h54_p_half_gap_tiny_relative_ratio :
    44048346544912417043202761606423595644343 * (4 * 10 ^ 37) < 2 ^ 260 := by
  decide

theorem h54_p_49_100_obeys_bunkbed :
    0 < h54Gap 49 51 := by
  decide

theorem h54_p_495_1000_obeys_bunkbed :
    0 < h54Gap 99 101 := by
  decide

theorem h54_p_51_100_refutes_bunkbed :
    h54Gap 51 49 < 0 := by
  decide

theorem h54_p_54_100_refutes_bunkbed :
    h54Gap 27 23 < 0 := by
  decide

theorem h54_p_545_1000_refutes_bunkbed :
    h54Gap 109 91 < 0 := by
  decide

theorem h54_p_55_100_obeys_bunkbed :
    0 < h54Gap 11 9 := by
  decide

/-- Exact `< 5.5%` phase-window sandwich `(0.495, 0.550)` enclosing `H_54`'s bunkbed refutation band. -/
theorem h54_narrow_phase_window_sandwich :
    0 < h54Gap 99 101 ∧ h54Gap 1 1 < 0 ∧ h54Gap 109 91 < 0 ∧ 0 < h54Gap 11 9 :=
  ⟨h54_p_495_1000_obeys_bunkbed,
   by rw [h54_p_half_exact_stay_and_cross_gap]; decide,
   h54_p_545_1000_refutes_bunkbed,
   h54_p_55_100_obeys_bunkbed⟩

-- -----------------------------------------------------------------------------
-- 2B. Lonely Runner k = 7, 1 <= v_i <= 10 (All 120 Subsets via 16 Rational Times)
-- -----------------------------------------------------------------------------

def lrWitnessPool16 : List (Nat × Nat) :=
  [(1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10), (1, 11),
   (1, 12), (2, 9), (3, 13), (3, 14), (4, 13), (5, 11), (5, 14), (6, 13)]

def lrSpeedOk (p q v : Nat) : Bool :=
  let r := (p * v) % q
  decide (q ≤ 8 * r ∧ q ≤ 8 * (q - r))

def lrSubsetOk (s : List Nat) (pq : Nat × Nat) : Bool :=
  s.all (lrSpeedOk pq.1 pq.2)

def enumSubsets (lo hi k : Nat) : List (List Nat) :=
  match k with
  | 0 => [[]]
  | k' + 1 =>
    if lo > hi then []
    else (List.range (hi + 1 - lo)).flatMap (fun d =>
      let x := lo + d
      (enumSubsets (x + 1) hi k').map (x :: ·))

def lrAllSubsets7_10 : List (List Nat) := enumSubsets 1 10 7

theorem lonelyRunner_pool_16_valid :
    lrWitnessPool16.length = 16 ∧
    lrWitnessPool16.all (fun pq => decide (1 ≤ pq.1 ∧ pq.1 < pq.2 ∧ pq.2 ≤ 14)) = true := by
  decide

theorem lonelyRunner_all_120_subsets_count :
    lrAllSubsets7_10.length = 120 := by
  decide

theorem lonelyRunner_120_pool_coverage :
    lrAllSubsets7_10.all (fun s => lrWitnessPool16.any (lrSubsetOk s)) = true := by
  decide

private theorem mem_range_iff_lt (n d : Nat) : d ∈ List.range n ↔ d < n :=
  List.mem_range

private theorem mem_enumSubsets {lo hi k : Nat} :
    ∀ s : List Nat, s.length = k →
      (∀ x, x ∈ s → lo ≤ x ∧ x ≤ hi) →
      (∀ i j, i < j → (hji : j < s.length) → s[i]'(by omega) < s[j]'hji) →
      s ∈ enumSubsets lo hi k := by
  induction k generalizing lo with
  | zero =>
    intro s hlen _ _
    cases s with
    | nil => simp [enumSubsets]
    | cons _ _ => simp at hlen
  | succ k' ih =>
    intro s hlen hbnd hinc
    cases s with
    | nil => simp at hlen
    | cons x xs =>
      have hx : lo ≤ x ∧ x ≤ hi := hbnd x (List.Mem.head xs)
      have hle : ¬ (lo > hi) := by omega
      simp only [enumSubsets, hle, ↓reduceIte, List.mem_flatMap, List.mem_map]
      refine ⟨x - lo, List.mem_range.mpr (by omega), xs, ?_, ?_⟩
      · have hxeq : lo + (x - lo) = x := by omega
        rw [hxeq]
        apply ih xs (by simpa using hlen)
        · intro y hy
          have hyhi := (hbnd y (List.Mem.tail x hy)).2
          have hy_idx : ∃ idx, ∃ hidx : idx < xs.length, xs[idx]'hidx = y := by
            clear ih hlen hbnd hinc hx hle hxeq hyhi
            induction xs with
            | nil => cases hy
            | cons a as ihas =>
              cases hy with
              | head => exact ⟨0, by simp, rfl⟩
              | tail _ htl =>
                rcases ihas htl with ⟨idx, hidx, hget⟩
                exact ⟨idx + 1, Nat.succ_lt_succ hidx, hget⟩
          rcases hy_idx with ⟨idx, hidx, hget⟩
          have hlt := hinc 0 (idx + 1) (by omega) (by simpa using Nat.succ_lt_succ hidx)
          simp [hget] at hlt
          omega
        · intro i j hij hji
          exact hinc (i + 1) (j + 1) (by omega) (by simpa using Nat.succ_lt_succ hji)
      · have hxeq : lo + (x - lo) = x := by omega
        simp [hxeq]

theorem lonelyRunner_mem_enum_complete (v1 v2 v3 v4 v5 v6 v7 : Nat)
    (h1 : 1 ≤ v1) (h12 : v1 < v2) (h23 : v2 < v3) (h34 : v3 < v4)
    (h45 : v4 < v5) (h56 : v5 < v6) (h67 : v6 < v7) (h7 : v7 ≤ 10) :
    [v1, v2, v3, v4, v5, v6, v7] ∈ lrAllSubsets7_10 := by
  apply mem_enumSubsets _ rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro i j hij hji
    simp only [List.length_cons, List.length_nil] at hji
    match i, j with
    | 0, 1 => exact h12
    | 0, 2 => omega
    | 0, 3 => omega
    | 0, 4 => omega
    | 0, 5 => omega
    | 0, 6 => omega
    | 1, 2 => exact h23
    | 1, 3 => omega
    | 1, 4 => omega
    | 1, 5 => omega
    | 1, 6 => omega
    | 2, 3 => exact h34
    | 2, 4 => omega
    | 2, 5 => omega
    | 2, 6 => omega
    | 3, 4 => exact h45
    | 3, 5 => omega
    | 3, 6 => omega
    | 4, 5 => exact h56
    | 4, 6 => omega
    | 5, 6 => exact h67

/-- Universal `LonelyRunner` theorem for all 7-runner speed sets in `{1..10}` (`q <= 14`). -/
theorem lonelyRunner_seven_le_10_universal (v1 v2 v3 v4 v5 v6 v7 : Nat)
    (h1 : 1 ≤ v1) (h12 : v1 < v2) (h23 : v2 < v3) (h34 : v3 < v4)
    (h45 : v4 < v5) (h56 : v5 < v6) (h67 : v6 < v7) (h7 : v7 ≤ 10) :
    ∃ p q, 1 ≤ p ∧ p < q ∧ q ≤ 14 ∧
      ∀ v, v ∈ [v1, v2, v3, v4, v5, v6, v7] →
        q ≤ 8 * ((p * v) % q) ∧ q ≤ 8 * (q - (p * v) % q) := by
  have hmem := lonelyRunner_mem_enum_complete v1 v2 v3 v4 v5 v6 v7 h1 h12 h23 h34 h45 h56 h67 h7
  have hcov := list_all_mem lonelyRunner_120_pool_coverage [v1, v2, v3, v4, v5, v6, v7] hmem
  have hex : ∃ pq, pq ∈ lrWitnessPool16 ∧ lrSubsetOk [v1, v2, v3, v4, v5, v6, v7] pq = true := by
    exact List.any_eq_true.mp hcov
  rcases hex with ⟨⟨p, q⟩, hpq_mem, hok⟩
  have hval := of_decide_eq_true (list_all_mem lonelyRunner_pool_16_valid.2 (p, q) hpq_mem)
  refine ⟨p, q, hval.1, hval.2.1, hval.2.2, ?_⟩
  intro v hv
  have hsp := list_all_mem hok v hv
  exact of_decide_eq_true hsp

-- =============================================================================
-- PILLAR 3 (U-3): SFT DIOPHANTINE PROBE SEPARATION LAW `(y+1)^k - y^k = 2^(k-1)`
-- =============================================================================

/-- Universal `k = 2` unique rational collision: `y = n / d = 1 / 2`. -/
theorem sft_k2_unique_rational_collision (n d : Nat) (hd : 0 < d) :
    (n + d) ^ 2 = n ^ 2 + 2 * d ^ 2 ↔ 2 * n = d := by
  have h1 : (n + d) ^ 2 = n * n + 2 * n * d + d * d := by grind
  have h2 : n ^ 2 + 2 * d ^ 2 = n * n + 2 * (d * d) := by grind
  rw [h1, h2]
  constructor
  · intro heq
    have hmul : 2 * n * d = d * d := by omega
    have hcancel : 2 * n = d := Nat.eq_of_mul_eq_mul_right hd hmul
    exact hcancel
  · intro h2n
    have hmul : 2 * n * d = d * d := by rw [h2n]
    omega

/-- Concrete `k = 2` collision: `x = 1/4` and `x = 3/4` fold identically under `F(x^2)`. -/
theorem sft_k2_quarter_three_quarter_collide :
    let fold16 (x : Nat) : Nat := if 2 * x ≤ 16 then 2 * x else 2 * (16 - x)
    fold16 (1 ^ 2) = 2 ∧ fold16 (3 ^ 2) = 14 ∧
    ((1 + 2) ^ 2 - 1 ^ 2 = 2 * 2 ^ 2) := by
  decide

/-- Universal algebraic identity for `k = 3`: reduces `(n+d)^3 - n^3 = 4 d^3` to `(2n+d)^2 = 5 d^2`. -/
theorem sft_k3_algebraic_identity (n d : Int) :
    4 * ((n + d) ^ 3 - n ^ 3 - 4 * d ^ 3) = 3 * d * ((2 * n + d) ^ 2 - 5 * d ^ 2) := by
  grind

/-- Universal `k = 3` rational separation: `P_3(x) = F(x^3)` already has NO rational collisions! -/
theorem sft_k3_no_rational_collision (n d : Nat) (hd : 0 < d) :
    (n + d) ^ 3 ≠ n ^ 3 + 4 * d ^ 3 := by
  intro heq
  have hsq : (2 * n + d) * (2 * n + d) = 5 * (d * d) := by
    have h1 : 4 * ((n + d) ^ 3 : Int) = 4 * ((n ^ 3 + 4 * d ^ 3 : Nat) : Int) := by
      exact congrArg (fun x : Nat => (4 : Int) * (x : Int)) heq
    have hid := sft_k3_algebraic_identity (n : Int) (d : Int)
    have hzero : (3 : Int) * (d : Int) * (((2 * (n : Int) + (d : Int)) ^ 2) - 5 * (d : Int) ^ 2) = 0 := by
      push_cast at h1 ⊢
      omega
    have h3d : (3 : Int) * (d : Int) ≠ 0 := by omega
    rcases Int.mul_eq_zero.mp hzero with h | h
    · exact absurd h h3d
    · have hz : (2 * (n : Int) + (d : Int)) * (2 * (n : Int) + (d : Int)) = 5 * ((d : Int) * (d : Int)) := by grind
      exact Int.ofNat.inj (by push_cast; exact hz)
  exact five_not_square_nat (2 * n + d) d hd hsq

/-- Exact cleared-integer golden-ratio collision bracket `y_3 ∈ (61803/100000, 61804/100000)` for `k = 3`. -/
theorem sft_k3_golden_real_collision_bracket :
    let q : Int := 100000
    let p3 (n : Int) : Int := n ^ 2 + n * q - q ^ 2
    p3 61803 < 0 ∧ 0 < p3 61804 := by
  decide

/-- Universal `k = 4` factorization showing exact `d`-cancellation. -/
theorem sft_k4_factorization_identity (n d : Int) :
    (n + d) ^ 4 - n ^ 4 - 8 * d ^ 4 = d * ((2 * n + d) * ((n + d) ^ 2 + n ^ 2) - 8 * d ^ 3) := by
  grind

/-- Before cancelling `d`, `(n + d)^4 - n^4 ≡ 8 d^4 (mod 5)` has `5` solutions `(n, 0)` on `Fin 5 x Fin 5`. -/
theorem sft_k4_mod5_uncancelled_has_5_solutions :
    ((List.range 5).flatMap (fun n =>
      (List.range 5).filter (fun d =>
        ((n + d) ^ 4 + 5 * 8 * d ^ 4 - n ^ 4) % 5 == (8 * d ^ 4) % 5))).length = 5 := by
  decide

/-- After cancelling `d`, `(2n + d)((n + d)^2 + n^2) ≡ 8 d^3 (mod 5)` has UNIQUE solution `(0, 0)` (`5 -> 1`). -/
theorem sft_k4_mod5_cancelled_unique_zero :
    allRange 5 (fun n => allRange 5 (fun d =>
      (((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) % 5 != (8 * d ^ 3) % 5) ||
      ((n == 0) && (d == 0)))) = true := by
  decide

/-- Universal mod-5 descent step for `k = 4`. -/
theorem sft_k4_mod5_forces_div5 (n d : Nat)
    (heq : (2 * n + d) * ((n + d) ^ 2 + n ^ 2) = 8 * d ^ 3) :
    n % 5 = 0 ∧ d % 5 = 0 := by
  have hmod : ((2 * (n % 5) + (d % 5)) * (((n % 5) + (d % 5)) ^ 2 + (n % 5) ^ 2)) % 5 =
      (8 * (d % 5) ^ 3) % 5 := by
    have h1 : ((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) % 5 = (8 * d ^ 3) % 5 := congrArg (· % 5) heq
    have hlhs : ((2 * n + d) * ((n + d) ^ 2 + n ^ 2)) % 5 =
        ((2 * (n % 5) + d % 5) * ((n % 5 + d % 5) ^ 2 + (n % 5) ^ 2)) % 5 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    have hrhs : (8 * d ^ 3) % 5 = (8 * (d % 5) ^ 3) % 5 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    omega
  have h := allRange_sound (allRange_sound sft_k4_mod5_cancelled_unique_zero
    (n % 5) (Nat.mod_lt n (by decide))) (d % 5) (Nat.mod_lt d (by decide))
  simp [hmod] at h
  exact h

/-- Universal `5`-adic descent proving SFT's `k = 4` quartic probe has NO rational collisions. -/
theorem sft_k4_no_rational_collision (n d : Nat) (hd : 0 < d) :
    (n + d) ^ 4 ≠ n ^ 4 + 8 * d ^ 4 := by
  have hcore : ∀ d', ∀ n', 0 < d' → (2 * n' + d') * ((n' + d') ^ 2 + n' ^ 2) ≠ 8 * d' ^ 3 := by
    intro d'
    induction d' using Nat.strong_induction_on with
    | h d' ih =>
      intro n' hd' heq
      have ⟨hn5, hd5⟩ := sft_k4_mod5_forces_div5 n' d' heq
      have hn_eq : n' = 5 * (n' / 5) := by omega
      have hd_eq : d' = 5 * (d' / 5) := by omega
      have hsub : (2 * (n' / 5) + (d' / 5)) * (((n' / 5) + (d' / 5)) ^ 2 + (n' / 5) ^ 2) =
          8 * (d' / 5) ^ 3 := by
        have h125 : 125 * ((2 * (n' / 5) + (d' / 5)) * (((n' / 5) + (d' / 5)) ^ 2 + (n' / 5) ^ 2)) =
            125 * (8 * (d' / 5) ^ 3) := by
          have hl : 125 * ((2 * (n' / 5) + (d' / 5)) * (((n' / 5) + (d' / 5)) ^ 2 + (n' / 5) ^ 2)) =
              (2 * (5 * (n' / 5)) + (5 * (d' / 5))) *
                (((5 * (n' / 5)) + (5 * (d' / 5))) ^ 2 + (5 * (n' / 5)) ^ 2) := by grind
          have hr : 125 * (8 * (d' / 5) ^ 3) = 8 * (5 * (d' / 5)) ^ 3 := by grind
          rw [hl, hr, ← hn_eq, ← hd_eq]
          exact heq
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 125) h125
      exact ih (d' / 5) (by omega) (n' / 5) (by omega) hsub
  intro heq
  have hcancel : (2 * n + d) * ((n + d) ^ 2 + n ^ 2) = 8 * d ^ 3 := by
    have hid := sft_k4_factorization_identity (n : Int) (d : Int)
    have h0 : ((n : Int) + (d : Int)) ^ 4 - (n : Int) ^ 4 - 8 * (d : Int) ^ 4 = 0 := by
      have hi : (((n + d) ^ 4 : Nat) : Int) = (((n ^ 4 + 8 * d ^ 4 : Nat) : Int)) := congrArg Int.ofNat heq
      push_cast at hi
      omega
    rw [h0] at hid
    rcases Int.mul_eq_zero.mp hid.symm with hdz | hfac
    · omega
    · have hz : ((2 * (n : Int) + (d : Int)) * (((n : Int) + (d : Int)) ^ 2 + (n : Int) ^ 2)) = 8 * (d : Int) ^ 3 := by omega
      exact Int.ofNat.inj (by push_cast; exact hz)
  exact hcore d n hd hcancel

/-- Exact real / cubic collision bracket `y_4 ∈ (69384/100000, 69385/100000)` breaking SFT's `k = 4` probe over `R`! -/
theorem sft_k4_cubic_real_collision_bracket :
    let q : Int := 100000
    let p4 (n : Int) : Int := 4 * n ^ 3 + 6 * n ^ 2 * q + 4 * n * q ^ 2 - 7 * q ^ 3
    p4 69384 < 0 ∧ 0 < p4 69385 := by
  decide

/-- Universal Rational Root Theorem denominator bound: `d ∣ k` for coprime solutions of `(n+d)^k = n^k + 2^(k-1) d^k`. -/
theorem sft_rrt_denom_divides_k (k n d : Nat) (hk : 2 ≤ k) (hcop : Nat.gcd d n = 1)
    (heq : (n + d) ^ k = n ^ k + 2 ^ (k - 1) * d ^ k) : d ∣ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases binomial_mod_d_sq m n d with ⟨q, hbin⟩
  rw [hbin] at heq
  have hm_pos : 1 ≤ m := by omega
  have hd_eq : (m + 1) * n ^ m * d + d * d * q = 2 ^ m * d ^ (m + 1) := by
    have hsub : (m + 1) - 1 = m := by omega
    rw [hsub] at heq
    omega
  have hd_pow : d ^ (m + 1) = d * d * d ^ (m - 1) := by
    have h1 : m + 1 = (m - 1) + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ]
    grind
  have hdvd_d2 : d * d ∣ (m + 1) * n ^ m * d := by
    refine ⟨2 ^ m * d ^ (m - 1) - q, ?_⟩
    have hge : d * d * q ≤ 2 ^ m * d ^ (m + 1) := by omega
    rw [hd_pow] at hge hd_eq
    have hge2 : q ≤ 2 ^ m * d ^ (m - 1) := by
      by_cases hd0 : d = 0
      · subst hd0; simp at hd_eq; omega
      · have hdd : 0 < d * d := Nat.mul_pos (by omega) (by omega)
        have hle : d * d * q ≤ d * d * (2 ^ m * d ^ (m - 1)) := by grind
        exact Nat.le_of_mul_le_mul_left hle hdd
    have hsub_mul : d * d * (2 ^ m * d ^ (m - 1) - q) = d * d * (2 ^ m * d ^ (m - 1)) - d * d * q :=
      Nat.mul_sub_left_distrib (d * d) (2 ^ m * d ^ (m - 1)) q
    rw [hsub_mul]
    grind
  have hdvd_prod : d ∣ n ^ m * (m + 1) := by
    rcases hdvd_d2 with ⟨t, ht⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hn1 : n = 1 := by simpa using hcop
      subst hn1; simp at hd_eq
    · refine ⟨t, ?_⟩
      have hmul : (n ^ m * (m + 1)) * d = (d * t) * d := by grind
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  exact nat_gcd_coprime_dvd_mul_left (nat_coprime_pow_right hcop m) hdvd_prod

/-- Universal Rational Root Theorem numerator bound: `n ∣ (2^(k-1) - 1)`. -/
theorem sft_rrt_numer_divides_pow2_sub_1 (k n d : Nat) (hk : 2 ≤ k) (hcop : Nat.gcd n d = 1)
    (heq : (n + d) ^ k = n ^ k + 2 ^ (k - 1) * d ^ k) : n ∣ (2 ^ (k - 1) - 1) := by
  rcases binomial_mod_n k n d with ⟨q, hbin⟩
  rw [hbin] at heq
  have hp2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
  have hpow_n : n ^ k = n * n ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk1, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hdvd_prod : n ∣ d ^ k * (2 ^ (k - 1) - 1) := by
    have hdiff : d ^ k * (2 ^ (k - 1) - 1) = 2 ^ (k - 1) * d ^ k - d ^ k := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
    refine ⟨q - n ^ (k - 1), ?_⟩
    have hge : n * n ^ (k - 1) ≤ n * q := by
      have : n ^ k + d ^ k ≤ n ^ k + 2 ^ (k - 1) * d ^ k := by
        have := Nat.mul_le_mul_right (d ^ k) hp2
        omega
      omega
    rw [hdiff]
    have hsub_n : n * (q - n ^ (k - 1)) = n * q - n * n ^ (k - 1) :=
      Nat.mul_sub_left_distrib n q (n ^ (k - 1))
    rw [hsub_n, ← hpow_n]
    omega
  exact nat_gcd_coprime_dvd_mul_left (nat_coprime_pow_right hcop k) hdvd_prod

/-- Kernel check of all `253` RRT candidates `(k, d, n)` across `3 <= k <= 40`. -/
theorem sft_k3_to_40_rrt_candidate_sweep :
    allRange 38 (fun idx =>
      let k := idx + 3
      let C := 2 ^ (k - 1) - 1
      allRange k (fun d0 =>
        let d := d0 + 1
        if k % d == 0 then
          allRange d (fun n0 =>
            let n := n0 + 1
            if C % n == 0 then
              (n + d) ^ k != n ^ k + 2 ^ (k - 1) * d ^ k
            else true)
        else true)) = true := by
  decide

/-- Universal infinite-domain theorem: NO rational `y = n / d ∈ (0, 1]` collides for ANY `k ∈ [3, 40]`! -/
theorem sft_k3_to_40_no_rational_collision_universal (k : Nat) (hk3 : 3 ≤ k) (hk40 : k ≤ 40)
    (n d : Nat) (hn : 0 < n) (hnd : n ≤ d) :
    (n + d) ^ k ≠ n ^ k + 2 ^ (k - 1) * d ^ k := by
  intro heq
  let g := Nat.gcd n d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  let n' := n / g
  let d' := d / g
  have hn_eq : n = g * n' := (Nat.mul_div_cancel' hgn).symm
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' hgd).symm
  have hcop : Nat.gcd n' d' = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hn
  have hcop_symm : Nat.gcd d' n' = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hn'_pos : 0 < n' := Nat.div_gcd_pos_of_pos_left d hn
  have hd'_pos : 0 < d' := Nat.div_gcd_pos_of_pos_right n (by omega)
  have hnd' : n' ≤ d' := Nat.div_le_div_right hnd
  have heq' : (n' + d') ^ k = n' ^ k + 2 ^ (k - 1) * d' ^ k := by
    have hgk_pos : 0 < g ^ k := Nat.pos_of_ne_zero (Nat.pow_ne_zero (by omega))
    have hmul : g ^ k * ((n' + d') ^ k) = g ^ k * (n' ^ k + 2 ^ (k - 1) * d' ^ k) := by
      have h1 : g ^ k * (n' + d') ^ k = (g * (n' + d')) ^ k := (Nat.mul_pow g (n' + d') k).symm
      have h2 : g * (n' + d') = n + d := by rw [Nat.mul_add, ← hn_eq, ← hd_eq]
      have h3 : g ^ k * n' ^ k = n ^ k := by rw [← Nat.mul_pow, ← hn_eq]
      have h4 : g ^ k * (2 ^ (k - 1) * d' ^ k) = 2 ^ (k - 1) * d ^ k := by
        rw [Nat.mul_left_comm, ← Nat.mul_pow, ← hd_eq]
      rw [h1, h2, Nat.mul_add, h3, h4]
      exact heq
    exact Nat.eq_of_mul_eq_mul_left hgk_pos hmul
  have hd_dvd : d' ∣ k := sft_rrt_denom_divides_k k n' d' (by omega) hcop_symm heq'
  have hn_dvd : n' ∣ (2 ^ (k - 1) - 1) := sft_rrt_numer_divides_pow2_sub_1 k n' d' (by omega) hcop heq'
  have hd_le_k : d' ≤ k := Nat.le_of_dvd (by omega) hd_dvd
  have hchk1 := allRange_sound sft_k3_to_40_rrt_candidate_sweep (k - 3) (by omega)
  have hk_eq : k - 3 + 3 = k := by omega
  simp only [hk_eq] at hchk1
  have hchk2 := allRange_sound hchk1 (d' - 1) (by omega)
  have hd'_eq : d' - 1 + 1 = d' := by omega
  have hkd_mod : k % d' = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  simp only [hd'_eq, hkd_mod, beq_self_eq_true, ↓reduceIte] at hchk2
  have hchk3 := allRange_sound hchk2 (n' - 1) (by omega)
  have hn'_eq : n' - 1 + 1 = n' := by omega
  have hcn_mod : (2 ^ (k - 1) - 1) % n' = 0 := Nat.mod_eq_zero_of_dvd hn_dvd
  simp only [hn'_eq, hcn_mod, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchk3
  exact hchk3 heq'

/-- Universal IVT endpoint sign-change: for EVERY `k >= 2`, `1 < 2^(k-1) < 2^k - 1`, forcing a real collision in `(0, 1)`. -/
theorem sft_ivt_endpoints_universal (k : Nat) (hk : 2 ≤ k) :
    (0 + 1) ^ k < 0 ^ k + 2 ^ (k - 1) ∧ (1 + 1) ^ k > 1 ^ k + 2 ^ (k - 1) := by
  have hk1 : k = (k - 1) + 1 := by omega
  have hp2 : 2 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have h0k : 0 ^ k = 0 := Nat.zero_pow (by omega)
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by conv => lhs; rw [hk1, Nat.pow_succ]
  simp only [Nat.zero_add, Nat.one_pow, h0k, Nat.zero_add]
  constructor
  · omega
  · show 1 + 2 ^ (k - 1) < 2 ^ k
    omega

end Space8E8H54Bell5Sft
'''

    for k, v in [
        ("__SPACE8_PTS__", space8_pts_lean),
        ("__SPHERE3_PTS__", sphere3_pts_lean),
        ("__REF3_LEAN__", ref3_lean),
        ("__G449_ORIG_CHUNKS__", g449_orig_chunks_lean),
        ("__G449_ADJ_CHUNKS__", g449_adj_chunks_lean),
        ("__BELL5_LIST__", bell5_list_lean),
        ("__VEC52_FIELDS__", vec52_fields),
        ("__VEC52_MASS__", vec52_mass),
        ("__VEC52_ADD__", vec52_add),
        ("__VEC52_SCALE__", vec52_scale),
        ("__VEC52_TOLIST__", vec52_toList),
        ("__VEC52_UNIT__", vec52_unit),
        ("__MAP_FORGET__", map_forget_lean),
        ("__MAP_HUB0__", map_hub0_lean),
        ("__MAP_HUB1__", map_hub1_lean),
        ("__MAP_HUB2__", map_hub2_lean),
        ("__INIT_IDX__", str(init_idx)),
    ]:
        lean_code = lean_code.replace(k, v)

    lean_path = OUT_DIR / "Space8E8H54Bell5SftCore.lean"
    lean_path.write_text(lean_code)

    # Extract all non-private public theorems in exact order for check_axioms.lean!
    pub_thms = re.findall(r'^theorem\s+([A-Za-z0-9_]+)', lean_code, flags=re.MULTILINE)
    print(f"Wrote {lean_path} ({len(lean_code.splitlines())} lines, {len(pub_thms)} public theorems)")

    axiom_lines = [
        "import Space8E8H54Bell5SftCore",
        "",
        "open Space8E8H54Bell5Sft",
        "",
    ] + [f"#print axioms {t}" for t in pub_thms] + [""]
    ax_path = OUT_DIR / "check_axioms.lean"
    ax_path.write_text("\n".join(axiom_lines))
    print(f"Wrote {ax_path} ({len(pub_thms)} #print axioms lines)")


if __name__ == "__main__":
    generate_all()
