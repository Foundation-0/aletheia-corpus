import Init

set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-!
Signed complete-complex torsion universality and the unique 8-vertex
Bochner-2-flat twisted torus `(K_{2,2,2,2}, σ)`. Pure `Init`.
-/

namespace SignedComplexTorsionUniversality

/-- Negative edges of the canonical twisted torus on `K_{2,2,2,2}`. -/
def negEdges : List (Nat × Nat) :=
  [(1, 4), (1, 5), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)]

def partOf (v : Nat) : Nat := v / 2

def k2222Edges : List (Nat × Nat) :=
  ((List.range 8).flatMap fun u =>
    (List.range 8).filterMap fun v =>
      if u < v ∧ partOf u ≠ partOf v then some (u, v) else none)

theorem k2222_edge_count : k2222Edges.length = 24 := by decide

theorem k2222_neg_count : negEdges.length = 8 := by decide

def edgeSign (e : Nat × Nat) : Int :=
  if negEdges.contains e then -1 else 1

/-- `∂₁(e_uv) = v - σ_uv · u` on vertex coefficients. -/
def d1Coeff (u v vert : Nat) : Int :=
  if vert = v then 1
  else if vert = u then -edgeSign (u, v)
  else 0

/-- `∂₂(u,v,w) = σ_vw · e_uv - e_uw + e_vw`. -/
def d2OnEdge (u v w a b : Nat) : Int :=
  if a = u ∧ b = v then edgeSign (v, w)
  else if a = u ∧ b = w then -1
  else if a = v ∧ b = w then 1
  else 0

theorem sign_square_one (s : Int) (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with rfl | rfl <;> rfl

theorem balanced_recovers_third (suv svw suw : Int)
    (hu : suv = 1 ∨ suv = -1) (hv : svw = 1 ∨ svw = -1) (hw : suw = 1 ∨ suw = -1)
    (hbal : suv * svw * suw = 1) : suw = suv * svw := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    first | rfl | (simp at hbal)

/-- Vertex `u` coefficient of `∂₁∂₂` on a balanced triangle. -/
theorem d1d2_at_u (suv svw suw : Int)
    (hu : suv = 1 ∨ suv = -1) (hv : svw = 1 ∨ svw = -1) (hw : suw = 1 ∨ suw = -1)
    (hbal : suv * svw * suw = 1) :
    suw + svw * (-suv) = 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · omega
  · simp at hbal
  · simp at hbal
  · omega
  · simp at hbal
  · omega
  · omega
  · simp at hbal

theorem d1d2_at_v (svw : Int) : svw + -svw = 0 := by omega

theorem d1d2_at_w : (-1 : Int) + 1 = 0 := by omega

/-- Forward step of `max(·, c)` is `0` before the kink and `1` after it. -/
theorem max_succ_diff (c u : Int) :
    max (u + 1) c - max u c = if u < c then 0 else 1 := by
  by_cases h : u < c
  · have h1 : u + 1 ≤ c := by omega
    have h0 : u ≤ c := by omega
    simp [max, h1, h0, h]
  · have hc : c ≤ u := by omega
    have h1 : ¬ u + 1 ≤ c := by omega
    simp [max, hc, h1, h]
    omega

/-- One max-plus ramp has forward slope in `{0, 1}`. -/
theorem ramp_slope (c u : Int) :
    let d := max (u + 1) c - max u c
    d = 0 ∨ d = 1 := by
  have h := max_succ_diff c u
  by_cases hc : u < c
  · simp [h, hc]
  · simp [h, hc]

/-- Difference of two ramps has forward slope in `{-1, 0, 1}`. -/
theorem row_slope (p q u : Int) :
    let d := (max (u + 1) p - max u p) - (max (u + 1) q - max u q)
    d = -1 ∨ d = 0 ∨ d = 1 := by
  have hp := max_succ_diff p u
  have hq := max_succ_diff q u
  by_cases h1 : u < p <;> by_cases h2 : u < q
  · simp [hp, hq, h1, h2]
  · simp [hp, hq, h1, h2]
  · simp [hp, hq, h1, h2]
  · simp [hp, hq, h1, h2]

/-- A `d = 2` signed tropical step, two rows, has forward slope in `{-2,…,2}`. -/
theorem tropical_d2_slope (p1 q1 p2 q2 u : Int) :
    let d1 := (max (u + 1) p1 - max u p1) - (max (u + 1) q1 - max u q1)
    let d2 := (max (u + 1) p2 - max u p2) - (max (u + 1) q2 - max u q2)
    let d := d1 - d2
    d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
  have h1 := row_slope p1 q1 u
  have h2 := row_slope p2 q2 u
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    simp [h1, h2] <;> decide

theorem max_add (s p q : Int) : max (s + p) (s + q) = s + max p q := by
  by_cases h : p ≤ q
  · have hs : s + p ≤ s + q := by omega
    simp [max, h, hs]
  · have hq : q < p := by omega
    have hs : ¬ s + p ≤ s + q := by omega
    simp [max, h, hs]

/-- `(A ⊗ x) - (B ⊗ x)` depends on the state only through `x₁ - x₂`. -/
theorem tropical_difference_reduction
    (a1 a2 b1 b2 x1 x2 : Int) :
    max (a1 + x1) (a2 + x2) - max (b1 + x1) (b2 + x2) =
      max (a1 + (x1 - x2)) (a2 + 0) - max (b1 + (x1 - x2)) (b2 + 0) := by
  have ha : max (a1 + x1) (a2 + x2) =
      x2 + max (a1 + (x1 - x2)) a2 := by
    have e1 : a1 + x1 = x2 + (a1 + (x1 - x2)) := by omega
    have e2 : a2 + x2 = x2 + a2 := by omega
    rw [e1, e2, max_add]
  have hb : max (b1 + x1) (b2 + x2) =
      x2 + max (b1 + (x1 - x2)) b2 := by
    have e1 : b1 + x1 = x2 + (b1 + (x1 - x2)) := by omega
    have e2 : b2 + x2 = x2 + b2 := by omega
    rw [e1, e2, max_add]
  omega

def clamp1 (u : Int) : Int := max (-1) (min 1 u)

/-- Identity exchange pair: output is `(s, -s)` with `s = clamp(u)` on `ℤ`. -/
theorem exchange_output (u : Int) :
    max (u + 1) 0 - max u 1 = clamp1 u ∧
    max u 1 - max (u + 1) 0 = -clamp1 u := by
  by_cases h1 : u ≤ -1
  · have ha : u + 1 ≤ 0 := by omega
    have hb : u ≤ 1 := by omega
    have hc : u ≤ 0 := by omega
    simp [clamp1, min, max, h1, ha, hb, hc]
    omega
  · by_cases h2 : u ≤ 1
    · have hnot : ¬ u ≤ -1 := h1
      by_cases h0 : u ≤ 0
      · have ha : ¬ u + 1 ≤ 0 := by omega
        simp [clamp1, min, max, h2, h0, ha, hnot]
        omega
      · have ha : ¬ u + 1 ≤ 0 := by omega
        have hb : ¬ u ≤ 0 := h0
        simp [clamp1, min, max, h2, ha, hb, hnot]
        omega
    · have ha : ¬ u + 1 ≤ 0 := by omega
      have hb : ¬ u ≤ 1 := h2
      have hc : ¬ u ≤ 0 := by omega
      simp [clamp1, min, max, ha, hb, hc]
      omega

theorem clamp_double_inside (u : Int) (hl : -1 ≤ u) (hr : u ≤ 1) :
    2 * clamp1 u = 2 * u := by
  have hclamp : clamp1 u = u := by
    rw [clamp1, Int.min_def]
    by_cases h : 1 ≤ u
    · have hu : u = 1 := by omega
      rw [ite_eq_left h, hu, Int.max_def]
      exact ite_eq_left (by decide : (-1 : Int) ≤ 1)
    · rw [ite_eq_right h, Int.max_def, ite_eq_left hl]
  rw [hclamp]

/-- Numerators of `2^{-k}, 2^{1-k}, …` under exact doubling. -/
def nIter : Nat → Int
  | 0 => 1
  | t + 1 => 2 * nIter t

def nPow : Nat → Nat
  | 0 => 1
  | t + 1 => 2 * nPow t

theorem nPow_eq (t : Nat) : nPow t = 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [nPow, ih, Nat.pow_succ, Nat.mul_comm]

theorem nIter_as_nat (t : Nat) : nIter t = ((nPow t : Nat) : Int) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [nIter, nPow, ih]
    omega

/-- From `2^{-k}` the orbit reaches magnitude `1` at step `k` and `2` at step `k + 1`. -/
theorem transient_length (k : Nat) :
    nIter (k + 1) = 2 * nIter k ∧ nPow k = 2 ^ k ∧ nPow (k + 1) = 2 * nPow k := by
  exact ⟨rfl, nPow_eq k, rfl⟩

theorem transient_examples :
    nIter 1 = 2 ∧ nIter 5 = 32 ∧ nIter 20 = 1048576 ∧
    nIter 21 = 2097152 := by
  decide

/-- Scaled clamp: denominator `s > 0`, numerator doubled while `|n| ≤ s`. -/
def scaledStep (s n : Int) : Int :=
  2 * max (-s) (min s n)

theorem scaled_step_doubles (s n : Int) (hl : -s ≤ n) (hr : n ≤ s) :
    scaledStep s n = 2 * n := by
  rw [scaledStep, Int.min_def]
  by_cases h : s ≤ n
  · have hn : n = s := by omega
    rw [ite_eq_left h, hn, Int.max_def]
    have hs : -s ≤ s := by omega
    rw [ite_eq_left hs]
  · rw [ite_eq_right h, Int.max_def, ite_eq_left hl]

theorem fixed_point_two :
    scaledStep 1 2 = 2 ∧ scaledStep 1 (-2) = -2 := by
  decide

theorem swapped_two_cycle :
    let f : Int → Int := fun n => scaledStep 1 (-n)
    f 2 = -2 ∧ f (-2) = 2 := by
  decide

-- 8-vertex boundary matrix, mod-p rank

def modp (p : Nat) (z : Int) : Nat :=
  let r := z % (p : Int)
  if r < 0 then (r + (p : Int)).toNat else r.toNat

/-- Inverse on the two primes used for the 8-vertex ranks: `2` and `3`. -/
def invSmall (p a : Nat) : Nat :=
  if p = 2 then 1 else if a % 3 = 1 then 1 else 2

theorem inv_units :
    invSmall 2 1 = 1 ∧ (1 * invSmall 2 1) % 2 = 1 ∧
    invSmall 3 1 = 1 ∧ (1 * invSmall 3 1) % 3 = 1 ∧
    invSmall 3 2 = 2 ∧ (2 * invSmall 3 2) % 3 = 1 := by
  decide

def subScale (p f : Nat) (piv row : List Nat) : List Nat :=
  (piv.zip row).map fun pr => (pr.2 + p - (f * pr.1) % p) % p

def scaleRow (p inv : Nat) (row : List Nat) : List Nat :=
  row.map fun v => (v * inv) % p

def findPivot : List Nat → Nat → Option Nat
  | [], _ => none
  | 0 :: vs, i => findPivot vs (i + 1)
  | _ :: _, i => some i

def elimPivots (p : Nat) (row : List Nat) (pivs : List (Nat × List Nat)) : List Nat :=
  pivs.foldl (fun r pv =>
    let f := r.getD pv.1 0
    if f = 0 then r else subScale p f pv.2 r) row

def rankGo (p : Nat) : List (List Nat) → List (Nat × List Nat) → Nat
  | [], pivs => pivs.length
  | row :: rs, pivs =>
    let red := elimPivots p row pivs
    match findPivot red 0 with
    | none => rankGo p rs pivs
    | some col =>
      let inv := invSmall p (red.getD col 0)
      rankGo p rs (pivs.concat (col, scaleRow p inv red))

def rankMod (p : Nat) (rows : List (List Nat)) : Nat :=
  rankGo p rows []

def triList : List (Nat × Nat × Nat) :=
  ((List.range 8).flatMap fun u =>
    (List.range 8).flatMap fun v =>
      (List.range 8).filterMap fun w =>
        if u < v ∧ v < w ∧ partOf u ≠ partOf v ∧ partOf v ≠ partOf w ∧ partOf u ≠ partOf w then
          let s := edgeSign (u, v) * edgeSign (v, w) * edgeSign (u, w)
          if s == 1 then some (u, v, w) else none
        else none)

theorem tri_count : triList.length = 16 := by decide

def edgeIndex (a b : Nat) : Nat :=
  k2222Edges.findIdx (· == (a, b))

def d2Row (t : Nat × Nat × Nat) : List Nat :=
  let u := t.1
  let v := t.2.1
  let w := t.2.2
  (List.range 24).map fun j =>
    let e := k2222Edges.getD j (0, 0)
    modp 2 (d2OnEdge u v w e.1 e.2)

def d2Rows2 : List (List Nat) :=
  triList.map d2Row

theorem rank_d2_f2 : rankMod 2 d2Rows2 = 15 := by decide

def d2Row3 (t : Nat × Nat × Nat) : List Nat :=
  let u := t.1
  let v := t.2.1
  let w := t.2.2
  (List.range 24).map fun j =>
    let e := k2222Edges.getD j (0, 0)
    modp 3 (d2OnEdge u v w e.1 e.2)

def d2Rows3 : List (List Nat) :=
  triList.map d2Row3

theorem rank_d2_q : rankMod 3 d2Rows3 = 16 := by decide

/-- Full rank over `𝔽₃` forces rank `16` over `ℚ`, so `β₂^σ(ℚ) = 0`.
    Rank `15` over `𝔽₂` forces `β₂^σ(𝔽₂) = 1`. -/
theorem beta2_separation :
    16 - rankMod 3 d2Rows3 = 0 ∧ 16 - rankMod 2 d2Rows2 = 1 := by
  decide

def d1Row (vert : Nat) : List Nat :=
  (List.range 24).map fun j =>
    let e := k2222Edges.getD j (0, 0)
    modp 3 (d1Coeff e.1 e.2 vert)

def d1Rows3 : List (List Nat) :=
  (List.range 8).map d1Row

def d1Row2 (vert : Nat) : List Nat :=
  (List.range 24).map fun j =>
    let e := k2222Edges.getD j (0, 0)
    modp 2 (d1Coeff e.1 e.2 vert)

def d1Rows2 : List (List Nat) :=
  (List.range 8).map d1Row2

theorem rank_d1_q : rankMod 3 d1Rows3 = 8 := by decide

theorem rank_d1_f2 : rankMod 2 d1Rows2 = 7 := by decide

/-- `β₁^σ(ℚ) = 0` and `β₁^σ(𝔽₂) = 2`. -/
theorem beta1_separation :
    (24 - rankMod 3 d1Rows3) - rankMod 3 d2Rows3 = 0 ∧
    (24 - rankMod 2 d1Rows2) - rankMod 2 d2Rows2 = 2 := by
  decide

def gramEntry (i j : Nat) : Int :=
  (List.range 24).foldl (fun s e =>
    let col : Nat → Int := fun tix =>
      let t := triList.getD tix (0, 0, 0)
      d2OnEdge t.1 t.2.1 t.2.2 (k2222Edges.getD e (0, 0)).1 (k2222Edges.getD e (0, 0)).2
    s + col i * col j) 0

def formanMargin (i : Nat) : Int :=
  gramEntry i i - (List.range 16).foldl (fun s j =>
    if j = i then s else s + (gramEntry i j).natAbs) 0

theorem bochner2_flat :
    (List.range 16).all (fun i => formanMargin i == 0) = true := by
  decide

def edgeTriCount (e : Nat) : Nat :=
  (List.range 16).foldl (fun s i =>
    let t := triList.getD i (0, 0, 0)
    let ab := k2222Edges.getD e (0, 0)
    if (ab.1 = t.1 ∧ ab.2 = t.2.1) ∨ (ab.1 = t.1 ∧ ab.2 = t.2.2) ∨ (ab.1 = t.2.1 ∧ ab.2 = t.2.2)
      then s + 1 else s) 0

theorem every_edge_two_triangles :
    (List.range 24).all (fun e => edgeTriCount e == 2) = true := by
  decide

/-- Every balanced triangle meets three edges of link `2`. -/
def triangleLinksOk : Bool :=
  triList.all fun t =>
    edgeTriCount (edgeIndex t.1 t.2.1) == 2 &&
      edgeTriCount (edgeIndex t.1 t.2.2) == 2 &&
        edgeTriCount (edgeIndex t.2.1 t.2.2) == 2

def degOf (v : Nat) : Nat :=
  k2222Edges.foldl (fun s e => if e.1 = v ∨ e.2 = v then s + 1 else s) 0

theorem every_degree_six :
    (List.range 8).all (fun v => degOf v == 6) = true := by
  decide

/-- `F₁^σ(e) = 4 - deg u - deg v + 3 t_bal(e) = -2` on every edge. -/
theorem bochner1_margin :
    (List.range 24).all (fun i =>
      let e := k2222Edges.getD i (0, 0)
      (4 : Int) - degOf e.1 - degOf e.2 + 3 * edgeTriCount i == -2) = true := by
  decide

theorem euler_torus :
    k2222Edges.length = 24 ∧ triList.length = 16 ∧
      (8 : Int) - k2222Edges.length + triList.length = 0 := by
  decide

/-- No balanced tetrahedron: every 4-set fails at least one face. -/
def tetCount : Nat :=
  ((List.range 8).flatMap fun a =>
    (List.range 8).flatMap fun b =>
      (List.range 8).flatMap fun c =>
        (List.range 8).filterMap fun d =>
          if a < b ∧ b < c ∧ c < d then
            let faces := [(a, b, c), (a, b, d), (a, c, d), (b, c, d)]
            if faces.all (fun t => triList.contains t) then some () else none
          else none).length

theorem no_balanced_tet : tetCount = 0 := by decide

theorem forman_formula_from_counts : tetCount = 0 ∧ triangleLinksOk = true := by
  decide

def composeAt (vert : Nat) (t : Nat × Nat × Nat) : Int :=
  let u := t.1
  let v := t.2.1
  let w := t.2.2
  (List.range 24).foldl (fun s j =>
    let e := k2222Edges.getD j (0, 0)
    s + d2OnEdge u v w e.1 e.2 * d1Coeff e.1 e.2 vert) 0

theorem boundary_squares :
    (triList.all fun t => (List.range 8).all fun vert => composeAt vert t == 0) = true := by
  decide

-- Cubical subdivision of the minimal 6-vertex triangulation of `ℝP²`.

def rp2Faces : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
   (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3)]

def rp2Edges : List (Nat × Nat) :=
  ((List.range 6).flatMap fun u =>
    (List.range 6).filterMap fun v =>
      if u < v ∧ rp2Faces.any (fun f =>
          (f.1 = u ∨ f.2.1 = u ∨ f.2.2 = u) ∧ (f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v))
        then some (u, v) else none)

theorem rp2_edge_face_count : rp2Edges.length = 15 ∧ rp2Faces.length = 10 := by decide

def edgeInFace (e : Nat × Nat) (f : Nat × Nat × Nat) : Bool :=
  let vs := [f.1, f.2.1, f.2.2]
  vs.contains e.1 && vs.contains e.2

/-- Left side `V ⊔ F` indexed `0..5` vertices and `6..15` faces. Right side is the 15 edges. -/
def leftIncident (left right : Nat) : Bool :=
  if left < 6 then
    let e := rp2Edges.getD right (0, 0)
    e.1 = left ∨ e.2 = left
  else
    let f := rp2Faces.getD (left - 6) (0, 0, 0)
    edgeInFace (rp2Edges.getD right (0, 0)) f

def commonRights (l1 l2 : Nat) : Nat :=
  (List.range 15).foldl (fun s r =>
    if leftIncident l1 r && leftIncident l2 r then s + 1 else s) 0

/-- Every pair of left vertices spans at most two edges, and exactly 30 pairs span two. -/
theorem cubical_c4_count :
    ((List.range 16).flatMap fun i =>
      (List.range 16).filterMap fun j =>
        if i < j && commonRights i j = 2 then some () else none).length = 30 ∧
    ((List.range 16).all fun i =>
      (List.range 16).all fun j =>
        i = j || commonRights i j ≤ 2) = true := by
  decide

/-- A corner `C4` is one vertex of a face together with that face. -/
theorem cubical_c4_are_corners :
    ((List.range 16).flatMap fun i =>
      (List.range 16).filterMap fun j =>
        if i < j && commonRights i j = 2 then some (i, j) else none).all
      (fun p =>
        (p.1 < 6 ∧ 6 ≤ p.2 ∧ p.2 < 16 ∧
          let f := rp2Faces.getD (p.2 - 6) (0, 0, 0)
          p.1 = f.1 ∨ p.1 = f.2.1 ∨ p.1 = f.2.2) ||
        (p.2 < 6 ∧ 6 ≤ p.1 ∧ p.1 < 16 ∧
          let f := rp2Faces.getD (p.1 - 6) (0, 0, 0)
          p.2 = f.1 ∨ p.2 = f.2.1 ∨ p.2 = f.2.2)) = true := by
  decide

theorem cubical_vertex_count :
    rp2Edges.length = 15 ∧ rp2Faces.length = 10 ∧
      6 + rp2Edges.length + rp2Faces.length = 31 := by
  decide

/-- Boundary of an oriented 4-cycle is a cycle: the cubical face relation `∂₁∂₂ = 0`. -/
theorem cubical_cycle_boundary (a b c d : Int) :
    (b - a) + (c - b) + (d - c) + (a - d) = 0 := by
  omega

-- K₁₁ witness counts. Homology rank of this complex is checked in the Python verifier.

def h10Edges : List (Nat × Nat) :=
  [(0, 3), (1, 2), (1, 4), (1, 9), (2, 5), (2, 8), (3, 4), (3, 5), (3, 8), (3, 9),
   (4, 5), (4, 6), (5, 7), (6, 7), (6, 8), (7, 9), (8, 9)]

theorem h10_edge_count : h10Edges.length = 17 := by decide

def k11Sign (a b : Nat) : Int :=
  if a = 0 ∨ b = 0 then 1
  else if h10Edges.contains (a - 1, b - 1) || h10Edges.contains (b - 1, a - 1) then -1
  else 1

def k11BalancedTris : Nat :=
  ((List.range 11).flatMap fun u =>
    (List.range 11).flatMap fun v =>
      (List.range 11).filterMap fun w =>
        if u < v ∧ v < w then
          let s := k11Sign u v * k11Sign v w * k11Sign u w
          if s == 1 then some () else none
        else none).length

theorem k11_balanced_triangles : k11BalancedTris = 96 := by decide

-- K₂₃ and K₅₀ witness edge lists (bipartite / radial). Ranks live in the verifier.

def h22Edges : List (Nat × Nat) :=
  [(0, 8), (0, 11), (0, 12), (0, 15), (0, 17), (0, 21),
   (1, 8), (1, 9), (1, 12), (1, 13), (1, 15), (1, 16),
   (2, 9), (2, 10), (2, 11), (2, 13), (2, 14), (2, 17),
   (3, 8), (3, 9), (3, 10), (3, 18), (3, 19), (3, 20), (3, 21),
   (4, 10), (4, 11), (4, 12), (4, 18),
   (5, 12), (5, 13), (5, 14), (5, 18), (5, 19),
   (6, 11), (6, 14), (6, 15), (6, 16), (6, 19), (6, 20),
   (7, 13), (7, 16), (7, 17), (7, 20), (7, 21)]

theorem h22_edge_count : h22Edges.length = 45 := by decide

theorem h22_bipartite :
    h22Edges.all (fun e => e.1 < 8 ∧ 8 ≤ e.2 ∧ e.2 < 22) = true := by
  decide

def m5Faces : List (Nat × Nat × Nat) :=
  ((List.range 5).flatMap fun k =>
    let p := 3 + 2 * k
    let q := 3 + 2 * k + 1
    let r := 3 + (2 * k + 2) % 10
    [(0, 1, p), (1, p, q), (1, 2, q), (2, q, r), (2, 0, r)]) ++
  ((List.range 10).map fun i => (13, 3 + i, 3 + (i + 1) % 10))

theorem m5_face_count : m5Faces.length = 35 := by decide

/-- Radial graph on `14 + 35 = 49` vertices: each face-vertex meets the three corners. -/
def h49Edges : List (Nat × Nat) :=
  (List.range m5Faces.length).flatMap fun i =>
    let f := m5Faces.getD i (0, 0, 0)
    [(f.1, 14 + i), (f.2.1, 14 + i), (f.2.2, 14 + i)]

theorem h49_vertex_edge_count : 14 + 35 = 49 ∧ h49Edges.length = 105 := by decide

theorem witness_sizes :
    h10Edges.length = 17 ∧ h22Edges.length = 45 ∧ h49Edges.length = 105 ∧
      m5Faces.length = 35 := by
  decide

#print axioms d1d2_at_u
#print axioms tropical_d2_slope
#print axioms tropical_difference_reduction
#print axioms exchange_output
#print axioms transient_length
#print axioms beta2_separation
#print axioms beta1_separation
#print axioms bochner2_flat
#print axioms boundary_squares
#print axioms cubical_c4_are_corners
#print axioms k11_balanced_triangles
#print axioms h22_bipartite
#print axioms h49_vertex_edge_count

end SignedComplexTorsionUniversality
