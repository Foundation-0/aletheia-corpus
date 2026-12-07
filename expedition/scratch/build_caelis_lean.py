# SPDX-License-Identifier: Apache-2.0
"""Assemble CaelisCayleyTriangle.lean from verified pure-Init core + Caelis 3-body theorems."""

from pathlib import Path
import re

src_core = (
    Path.home() / "Projects/expedition/studies/continuum-silisphere-v1/lean/ContinuumExtranumeric.lean"
).read_text(encoding="utf-8").splitlines()
# Lines 15..866 (1-indexed) -> indices 14..866
core_lines = src_core[14:866]

header = """/-
  SPDX-License-Identifier: Apache-2.0
  CaelisCayleyTriangle.lean
  Pure-Init Lean 4.36.0 Theory for Caelis (3-Body Cayley Triangle Relational Lift)
  Zero Mathlib, zero external packages, zero sorry, zero axiom,
  literal [] axiom set on every public theorem.
-/

namespace CaelisCayleyTriangle

/-! =========================================================================
    SECTION 0: AXIOM-FREE INTEGER ARITHMETIC, ORDER, FINITE SUMS & VECTORS
    ========================================================================= -/
"""

body = r"""
/-! =========================================================================
    SECTION 0b: ADDITIONAL ORDER, CANCELLATION & VECTOR HELPERS
    ========================================================================= -/

def eyeMat : Mat := fun i j => if Nat.beq i j then 1 else 0
def basisVec (k : Nat) : Vec := fun i => if Nat.beq i k then 1 else 0

theorem ile_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (izdiff_le_iff_nonneg 0 (b - a)).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  apply (izdiff_le_iff_nonneg a b).2
  exists k
  have h1 : a + (b - a) = a + Int.ofNat k := congrArg (fun t => a + t) hk
  rw [isub_eq, iadd_comm b (-a), ← iadd_assoc, iadd_neg_right, izero_add] at h1
  exact h1

theorem int_zero_or_pos_of_nonneg {a : Int} (h : 0 ≤ a) : a = 0 ∨ 1 ≤ a := by
  rcases (izdiff_le_iff_nonneg 0 a).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  cases k with
  | zero => exact Or.inl hk
  | succ m =>
    apply Or.inr
    apply (izdiff_le_iff_nonneg 1 a).2
    exists m
    rw [hk]
    have h1 : Int.ofNat (m + 1) = (1 : Int) + Int.ofNat m := by
      rw [Nat.add_comm m 1]
      rfl
    exact h1

theorem int_mul_pos_of_pos {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  rcases (izdiff_le_iff_nonneg 1 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 1 b).1 hb with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg 1 (a * b)).2
  exists (k1 + k2 + k1 * k2)
  rw [hk1, hk2, imul_add, iadd_mul, iadd_mul, imul_one, ione_mul, imul_one]
  rw [iadd_assoc (1 : Int) (Int.ofNat k1) (Int.ofNat k2 + Int.ofNat k1 * Int.ofNat k2)]
  rw [← iadd_assoc (Int.ofNat k1) (Int.ofNat k2) (Int.ofNat k1 * Int.ofNat k2)]
  rfl

theorem int_nonneg_of_mul_pos_left {c x : Int} (hc : 1 ≤ c) (h : 0 ≤ c * x) : 0 ≤ x := by
  rcases (izdiff_le_iff_nonneg 1 c).1 hc with ⟨k, hk⟩
  have hck : c = Int.ofNat (k + 1) := by
    rw [hk, Nat.add_comm k 1]
    rfl
  cases x with
  | ofNat n =>
    apply (izdiff_le_iff_nonneg 0 (Int.ofNat n)).2
    exists n
    rw [izero_add]
  | negSucc m =>
    rw [hck] at h
    rcases (izdiff_le_iff_nonneg 0 (Int.ofNat (k + 1) * Int.negSucc m)).1 h with ⟨r, hr⟩
    rw [izero_add] at hr
    have hprod : Int.ofNat (k + 1) * Int.negSucc m = Int.negSucc (k * (m + 1) + m) := by
      change Int.negSucc ((k + 1) * (m + 1) - 1) = Int.negSucc (k * (m + 1) + m)
      have hpos : (k + 1) * (m + 1) = (k * (m + 1) + m) + 1 := by
        rw [nat_add_mul_af k 1 (m + 1), Nat.one_mul, ← Nat.add_assoc]
      rw [hpos]
      rfl
    rw [hprod] at hr
    exact False.elim (Int.noConfusion hr)

theorem int_nonneg_of_two_mul {x : Int} (h : 0 ≤ 2 * x) : 0 ≤ x := by
  have h2 : (1 : Int) ≤ 2 := by
    apply (izdiff_le_iff_nonneg 1 2).2
    exists 1
  exact int_nonneg_of_mul_pos_left h2 h

theorem int_eq_zero_of_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  rcases (izdiff_le_iff_nonneg 0 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  rw [hk1, hk2] at hab
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat 0 := hab
  have hsum : k1 + k2 = 0 := Int.ofNat.inj hnat
  cases k1 with
  | zero =>
    rw [Nat.zero_add] at hsum
    exact ⟨hk1, by rw [hk2, hsum]; rfl⟩
  | succ m =>
    rw [Nat.succ_add] at hsum
    exact False.elim (Nat.noConfusion hsum)

theorem int_eq_zero_of_sq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat n =>
    have hn : n * n = 0 := Int.ofNat.inj h
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.succ_mul, Nat.add_succ] at hn
      exact False.elim (Nat.noConfusion hn)
  | negSucc n =>
    have hn : (n + 1) * (n + 1) = 0 := Int.ofNat.inj h
    rw [Nat.succ_mul, Nat.add_succ] at hn
    exact False.elim (Nat.noConfusion hn)

theorem normSq_scale (d : Nat) (c : Int) (x : Vec) :
    normSq d (vecScale c x) = (c * c) * normSq d x := by
  unfold normSq
  rw [dot_scale_left, dot_scale_right, ← imul_assoc]

theorem normSq_zero_entry (d : Nat) (v : Vec) (h : normSq d v = 0) :
    ∀ i, i < d → v i = 0 := by
  induction d with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have hsplit : normSq n v + v n * v n = 0 := h
    have hboth := int_eq_zero_of_add_nonneg (normSq_nonneg n v) (isq_nonneg_af (v n)) hsplit
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq =>
      rw [heq]
      exact int_eq_zero_of_sq_zero hboth.2
    | inr hlt => exact ih hboth.1 i hlt

theorem dot_zero_of_normSq_zero (d : Nat) (u v : Vec) (h : normSq d v = 0) :
    dot d u v = 0 := by
  unfold dot
  have h0 : finSum d (fun i => u i * v i) = finSum d (fun _ => 0) := by
    apply finSum_ext
    intro i hi
    rw [normSq_zero_entry d v h i hi, imul_zero]
  rw [h0, finSum_zero]

/-! =========================================================================
    SECTION 1: ARBITRARY-DIMENSION LAGRANGE IDENTITY & CAUCHY-SCHWARZ
    ========================================================================= -/

def lagrangeSum (d : Nat) (u v : Vec) : Int :=
  finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i)))

theorem lagrangeSum_nonneg (d : Nat) (u v : Vec) : 0 ≤ lagrangeSum d u v := by
  unfold lagrangeSum
  apply finSum_nonneg
  intro i _
  apply finSum_nonneg
  intro j _
  exact isq_nonneg_af (u i * v j - u j * v i)

theorem lagrange_term_expand (ui uj vi vj : Int) :
    (ui * vj - uj * vi) * (ui * vj - uj * vi) =
    ((ui * ui) * (vj * vj) - 2 * ((ui * vi) * (uj * vj))) + (uj * uj) * (vi * vi) := by
  rw [i_sub_sq]
  rw [imul_four_swap ui vj ui vj, imul_four_swap uj vi uj vi]
  have hmid : (ui * vj) * (uj * vi) = (ui * vi) * (uj * vj) := by
    rw [imul_four_swap ui vj uj vi, imul_comm vj vi, imul_four_swap ui uj vi vj]
  rw [hmid, isub_eq, isub_eq]
  rw [iadd_assoc ((ui * ui) * (vj * vj)) ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [iadd_comm ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [← iadd_assoc]

theorem lagrange_identity (d : Nat) (u v : Vec) :
    lagrangeSum d u v = 2 * (normSq d u * normSq d v - dot d u v * dot d u v) := by
  unfold lagrangeSum
  have hexp :
      finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => finSum_ext d _ _ (fun j _ => lagrange_term_expand (u i) (u j) (v i) (v j)))
  rw [hexp]
  have hsplit1 :
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) =
      finSum d (fun i =>
        (finSum d (fun j => (u i * u i) * (v j * v j)) -
         finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) +
        finSum d (fun j => (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => by rw [finSum_add, finSum_sub])
  rw [hsplit1, finSum_add, finSum_sub]
  have hT1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
      normSq d u * normSq d v := by
    have h1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
        finSum d (fun i => (u i * u i) * normSq d v) :=
      finSum_ext d _ _ (fun i _ => finSum_scale d (u i * u i) (fun j => v j * v j))
    rw [h1, finSum_scale_right]
    rfl
  have hT3 : finSum d (fun i => finSum d (fun j => (u j * u j) * (v i * v i))) =
      normSq d u * normSq d v := by
    rw [finSum_swap]
    have h1 : finSum d (fun j => finSum d (fun i => (u j * u j) * (v i * v i))) =
        finSum d (fun j => (u j * u j) * normSq d v) :=
      finSum_ext d _ _ (fun j _ => finSum_scale d (u j * u j) (fun i => v i * v i))
    rw [h1, finSum_scale_right]
    rfl
  have hT2 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
      2 * (dot d u v * dot d u v) := by
    have h1 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
        finSum d (fun i => 2 * ((u i * v i) * dot d u v)) :=
      finSum_ext d _ _ (fun i _ => by rw [finSum_scale, finSum_scale]; rfl)
    rw [h1, finSum_scale, finSum_scale_right]
    rfl
  rw [hT1, hT2, hT3]
  rw [isub_eq, iadd_assoc, iadd_comm (-(2 * (dot d u v * dot d u v))) (normSq d u * normSq d v)]
  rw [← iadd_assoc, ← itwo_mul, ← isub_eq, ← imul_sub]

theorem gramDet2_nonneg (d : Nat) (u v : Vec) :
    0 ≤ normSq d u * normSq d v - dot d u v * dot d u v := by
  apply int_nonneg_of_two_mul
  rw [← lagrange_identity d u v]
  exact lagrangeSum_nonneg d u v

theorem cauchy_schwarz_int (d : Nat) (u v : Vec) :
    dot d u v * dot d u v ≤ normSq d u * normSq d v :=
  ile_of_sub_nonneg (gramDet2_nonneg d u v)

/-! =========================================================================
    SECTION 2: EXACT O(d)/SO(d), SCALED-ORTHOGONAL & RESCALING INVARIANCE
    ========================================================================= -/

def IsScaledOrthogonal (d : Nat) (c : Int) (Q : Mat) : Prop :=
  ∀ x y : Vec, dot d (matVec d Q x) (matVec d Q y) = c * dot d x y

def IsOrthogonal (d : Nat) (Q : Mat) : Prop :=
  ∀ x y : Vec, dot d (matVec d Q x) (matVec d Q y) = dot d x y

theorem orth_is_scaled_orth_one (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) :
    IsScaledOrthogonal d 1 Q := by
  intro x y
  rw [ione_mul]
  exact hQ x y

theorem matT_mul_eq_scaled_eye_implies_scaled_orth (d : Nat) (c : Int) (Q : Mat)
    (hM : ∀ i j, i < d → j < d → matMul d (matT Q) Q i j = c * eyeMat i j) :
    IsScaledOrthogonal d c Q := by
  intro x y
  rw [dot_matVec_transpose]
  have hvec : ∀ i, i < d → matVec d (matT Q) (matVec d Q y) i = c * y i := by
    intro i hi
    rw [← matVec_mul_assoc]
    unfold matVec
    have h1 : finSum d (fun j => matMul d (matT Q) Q i j * y j) =
        finSum d (fun j => if Nat.beq j i then c * y i else 0) := by
      apply finSum_ext
      intro j hj
      rw [hM i j hi hj]
      unfold eyeMat
      cases hb : Nat.beq i j with
      | true =>
        have heq : i = j := nat_beq_true_eq_af hb
        rw [heq, nat_beq_self_af]
        change (c * 1) * y j = c * y j
        rw [imul_one]
      | false =>
        have hne : j ≠ i := by
          intro hji
          rw [hji, nat_beq_self_af] at hb
          exact Bool.noConfusion hb
        rw [nat_beq_false_of_ne_af hne]
        change (c * 0) * y j = 0
        rw [imul_zero, izero_mul]
    rw [h1]
    exact finSum_delta d i hi (c * y i)
  unfold dot
  have h2 : finSum d (fun i => x i * matVec d (matT Q) (matVec d Q y) i) =
      finSum d (fun i => c * (x i * y i)) := by
    apply finSum_ext
    intro i hi
    rw [hvec i hi, imul_comm (x i) (c * y i), imul_assoc, imul_comm (y i) (x i)]
  rw [h2, finSum_scale]

theorem matT_mul_eq_eye_implies_orth (d : Nat) (Q : Mat)
    (hM : ∀ i j, i < d → j < d → matMul d (matT Q) Q i j = eyeMat i j) :
    IsOrthogonal d Q := by
  have hs := matT_mul_eq_scaled_eye_implies_scaled_orth d 1 Q (fun i j hi hj => by
    rw [ione_mul]; exact hM i j hi hj)
  intro x y
  rw [hs x y, ione_mul]

/-- Exact cyclic triple Gram product p_{ijk} = <u,v><v,w><w,u>. -/
def tripleProd (d : Nat) (u v w : Vec) : Int :=
  dot d u v * dot d v w * dot d w u

/-- Exact 3x3 Gram determinant det G(u, v, w) in arbitrary dimension d. -/
def gramDet3 (d : Nat) (u v w : Vec) : Int :=
  normSq d u * normSq d v * normSq d w
  + 2 * (dot d u v * dot d v w * dot d w u)
  - normSq d u * (dot d v w * dot d v w)
  - normSq d v * (dot d w u * dot d w u)
  - normSq d w * (dot d u v * dot d u v)

/-- Spherical equal-norm specialization det G_{ijk} on S^{d-1}(S). -/
def sphereGramDet3 (S a b c : Int) : Int :=
  S * S * S + 2 * (a * b * c) - S * (a * a + b * b + c * c)

theorem poly_sphereGramDet3 (S a b c : Int) :
    S * S * S + 2 * (a * b * c) - S * (b * b) - S * (c * c) - S * (a * a) =
    sphereGramDet3 S a b c := by
  unfold sphereGramDet3
  rw [imul_add, imul_add]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_add]
  rw [iadd_assoc (S * S * S + 2 * (a * b * c)) (-(S * (b * b))) (-(S * (c * c)))]
  rw [iadd_assoc (S * S * S + 2 * (a * b * c)) (-(S * (b * b)) + -(S * (c * c))) (-(S * (a * a)))]
  rw [iadd_comm (-(S * (b * b)) + -(S * (c * c))) (-(S * (a * a)))]
  rw [← iadd_assoc (-(S * (a * a))) (-(S * (b * b))) (-(S * (c * c)))]

theorem gramDet3_eq_sphereGramDet3 (d : Nat) (S : Int) (u v w : Vec)
    (hu : normSq d u = S) (hv : normSq d v = S) (hw : normSq d w = S) :
    gramDet3 d u v w = sphereGramDet3 S (dot d u v) (dot d v w) (dot d w u) := by
  unfold gramDet3
  rw [hu, hv, hw]
  exact poly_sphereGramDet3 S (dot d u v) (dot d v w) (dot d w u)

theorem dot_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v : Vec) :
    dot d (matVec d Q u) (matVec d Q v) = dot d u v :=
  hQ u v

theorem normSq_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u : Vec) :
    normSq d (matVec d Q u) = normSq d u :=
  hQ u u

theorem tripleProd_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    tripleProd d (matVec d Q u) (matVec d Q v) (matVec d Q w) = tripleProd d u v w := by
  unfold tripleProd
  rw [hQ u v, hQ v w, hQ w u]

theorem tripleProd_orth_zero_drift (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    tripleProd d (matVec d Q u) (matVec d Q v) (matVec d Q w) - tripleProd d u v w = 0 := by
  rw [tripleProd_orth_invariant d Q hQ u v w, isub_self]

theorem gramDet3_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) = gramDet3 d u v w := by
  unfold gramDet3 normSq
  rw [hQ u u, hQ v v, hQ w w, hQ u v, hQ v w, hQ w u]

theorem gramDet3_orth_zero_drift (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) - gramDet3 d u v w = 0 := by
  rw [gramDet3_orth_invariant d Q hQ u v w, isub_self]

theorem tripleProd_scaled_orth (d : Nat) (c : Int) (Q : Mat) (hQ : IsScaledOrthogonal d c Q)
    (u v w : Vec) :
    tripleProd d (matVec d Q u) (matVec d Q v) (matVec d Q w) =
    (c * c * c) * tripleProd d u v w := by
  unfold tripleProd
  rw [hQ u v, hQ v w, hQ w u]
  rw [imul_four_swap c (dot d u v) c (dot d v w)]
  rw [imul_four_swap (c * c) (dot d u v * dot d v w) c (dot d w u)]

theorem poly_gramDet3_scaled (c su sv sw a b g : Int) :
    (c * su) * (c * sv) * (c * sw)
    + 2 * ((c * a) * (c * b) * (c * g))
    - (c * su) * ((c * b) * (c * b))
    - (c * sv) * ((c * g) * (c * g))
    - (c * sw) * ((c * a) * (c * a)) =
    (c * c * c) * (su * sv * sw + 2 * (a * b * g) - su * (b * b) - sv * (g * g) - sw * (a * a)) := by
  have h1 : (c * su) * (c * sv) * (c * sw) = (c * c * c) * (su * sv * sw) := by
    rw [imul_four_swap c su c sv, imul_four_swap (c * c) (su * sv) c sw]
  have h2 : 2 * ((c * a) * (c * b) * (c * g)) = (c * c * c) * (2 * (a * b * g)) := by
    rw [imul_four_swap c a c b, imul_four_swap (c * c) (a * b) c g]
    rw [← imul_assoc 2 (c * c * c) (a * b * g), imul_comm 2 (c * c * c), imul_assoc]
  have h3 : (c * su) * ((c * b) * (c * b)) = (c * c * c) * (su * (b * b)) := by
    rw [imul_four_swap c b c b, imul_four_swap c su (c * c) (b * b), imul_comm c (c * c)]
  have h4 : (c * sv) * ((c * g) * (c * g)) = (c * c * c) * (sv * (g * g)) := by
    rw [imul_four_swap c g c g, imul_four_swap c sv (c * c) (g * g), imul_comm c (c * c)]
  have h5 : (c * sw) * ((c * a) * (c * a)) = (c * c * c) * (sw * (a * a)) := by
    rw [imul_four_swap c a c a, imul_four_swap c sw (c * c) (a * a), imul_comm c (c * c)]
  rw [h1, h2, h3, h4, h5, ← imul_add, ← imul_sub, ← imul_sub, ← imul_sub]

theorem gramDet3_scaled_orth (d : Nat) (c : Int) (Q : Mat) (hQ : IsScaledOrthogonal d c Q)
    (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) =
    (c * c * c) * gramDet3 d u v w := by
  unfold gramDet3 normSq
  rw [hQ u u, hQ v v, hQ w w, hQ u v, hQ v w, hQ w u]
  exact poly_gramDet3_scaled c (dot d u u) (dot d v v) (dot d w w) (dot d u v) (dot d v w) (dot d w u)

theorem poly_triple_scale_coeff (r1 r2 r3 : Int) :
    ((r1 * r2) * (r2 * r3)) * (r3 * r1) = (r1 * r1) * (r2 * r2) * (r3 * r3) := by
  have h1 : (r1 * r2) * (r2 * r3) = (r1 * r3) * (r2 * r2) := by
    rw [imul_four_swap r1 r2 r2 r3, imul_comm r1 r2, imul_four_swap r2 r1 r2 r3]
    rw [imul_comm (r2 * r2) (r1 * r3)]
  rw [h1, imul_comm r3 r1, imul_assoc (r1 * r3) (r2 * r2) (r1 * r3)]
  rw [imul_comm (r2 * r2) (r1 * r3), ← imul_assoc (r1 * r3) (r1 * r3) (r2 * r2)]
  rw [imul_four_swap r1 r3 r1 r3]
  rw [imul_assoc (r1 * r1) (r3 * r3) (r2 * r2), imul_comm (r3 * r3) (r2 * r2)]
  rw [← imul_assoc (r1 * r1) (r2 * r2) (r3 * r3)]

theorem tripleProd_scale (d : Nat) (r1 r2 r3 : Int) (u v w : Vec) :
    tripleProd d (vecScale r1 u) (vecScale r2 v) (vecScale r3 w) =
    ((r1 * r1) * (r2 * r2) * (r3 * r3)) * tripleProd d u v w := by
  unfold tripleProd
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [← imul_assoc r1 r2 (dot d u v), ← imul_assoc r2 r3 (dot d v w), ← imul_assoc r3 r1 (dot d w u)]
  rw [imul_four_swap (r1 * r2) (dot d u v) (r2 * r3) (dot d v w)]
  rw [imul_four_swap ((r1 * r2) * (r2 * r3)) (dot d u v * dot d v w) (r3 * r1) (dot d w u)]
  rw [poly_triple_scale_coeff r1 r2 r3]

theorem poly_gramDet3_scale_triple (r1 r2 r3 su sv sw a b g : Int) :
    ((r1 * r1) * su) * ((r2 * r2) * sv) * ((r3 * r3) * sw)
    + 2 * ((r1 * (r2 * a)) * (r2 * (r3 * b)) * (r3 * (r1 * g)))
    - ((r1 * r1) * su) * ((r2 * (r3 * b)) * (r2 * (r3 * b)))
    - ((r2 * r2) * sv) * ((r3 * (r1 * g)) * (r3 * (r1 * g)))
    - ((r3 * r3) * sw) * ((r1 * (r2 * a)) * (r1 * (r2 * a))) =
    ((r1 * r1) * (r2 * r2) * (r3 * r3)) *
      (su * sv * sw + 2 * (a * b * g) - su * (b * b) - sv * (g * g) - sw * (a * a)) := by
  have h1 : ((r1 * r1) * su) * ((r2 * r2) * sv) * ((r3 * r3) * sw) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (su * sv * sw) := by
    rw [imul_four_swap (r1 * r1) su (r2 * r2) sv]
    rw [imul_four_swap ((r1 * r1) * (r2 * r2)) (su * sv) (r3 * r3) sw]
  have h2 : 2 * ((r1 * (r2 * a)) * (r2 * (r3 * b)) * (r3 * (r1 * g))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (2 * (a * b * g)) := by
    rw [← imul_assoc r1 r2 a, ← imul_assoc r2 r3 b, ← imul_assoc r3 r1 g]
    rw [imul_four_swap (r1 * r2) a (r2 * r3) b]
    rw [imul_four_swap ((r1 * r2) * (r2 * r3)) (a * b) (r3 * r1) g]
    rw [poly_triple_scale_coeff r1 r2 r3]
    rw [← imul_assoc 2 ((r1 * r1) * (r2 * r2) * (r3 * r3)) (a * b * g)]
    rw [imul_comm 2 ((r1 * r1) * (r2 * r2) * (r3 * r3)), imul_assoc]
  have h3 : ((r1 * r1) * su) * ((r2 * (r3 * b)) * (r2 * (r3 * b))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (su * (b * b)) := by
    rw [← imul_assoc r2 r3 b, imul_four_swap (r2 * r3) b (r2 * r3) b]
    rw [imul_four_swap r2 r3 r2 r3]
    rw [imul_four_swap (r1 * r1) su ((r2 * r2) * (r3 * r3)) (b * b), ← imul_assoc (r1 * r1) (r2 * r2) (r3 * r3)]
  have h4 : ((r2 * r2) * sv) * ((r3 * (r1 * g)) * (r3 * (r1 * g))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (sv * (g * g)) := by
    rw [← imul_assoc r3 r1 g, imul_four_swap (r3 * r1) g (r3 * r1) g]
    rw [imul_four_swap r3 r1 r3 r1]
    rw [imul_four_swap (r2 * r2) sv ((r3 * r3) * (r1 * r1)) (g * g)]
    have hc : (r2 * r2) * ((r3 * r3) * (r1 * r1)) = (r1 * r1) * (r2 * r2) * (r3 * r3) := by
      rw [imul_comm (r3 * r3) (r1 * r1), ← imul_assoc (r2 * r2) (r1 * r1) (r3 * r3)]
      rw [imul_comm (r2 * r2) (r1 * r1)]
    rw [hc]
  have h5 : ((r3 * r3) * sw) * ((r1 * (r2 * a)) * (r1 * (r2 * a))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (sw * (a * a)) := by
    rw [← imul_assoc r1 r2 a, imul_four_swap (r1 * r2) a (r1 * r2) a]
    rw [imul_four_swap r1 r2 r1 r2]
    rw [imul_four_swap (r3 * r3) sw ((r1 * r1) * (r2 * r2)) (a * a)]
    rw [imul_comm (r3 * r3) ((r1 * r1) * (r2 * r2))]
  rw [h1, h2, h3, h4, h5, ← imul_add, ← imul_sub, ← imul_sub, ← imul_sub]

theorem gramDet3_scale (d : Nat) (r1 r2 r3 : Int) (u v w : Vec) :
    gramDet3 d (vecScale r1 u) (vecScale r2 v) (vecScale r3 w) =
    ((r1 * r1) * (r2 * r2) * (r3 * r3)) * gramDet3 d u v w := by
  unfold gramDet3
  rw [normSq_scale, normSq_scale, normSq_scale]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  exact poly_gramDet3_scale_triple r1 r2 r3 (normSq d u) (normSq d v) (normSq d w)
    (dot d u v) (dot d v w) (dot d w u)

/-- Cleared-denominator exact scale invariance of normalized det G / (||u||^2 ||v||^2 ||w||^2). -/
theorem gramDet3_positive_rescale_ratio_exact (d : Nat) (r1 r2 r3 : Int) (u v w : Vec) :
    gramDet3 d (vecScale r1 u) (vecScale r2 v) (vecScale r3 w) *
      (normSq d u * normSq d v * normSq d w) =
    gramDet3 d u v w *
      (normSq d (vecScale r1 u) * normSq d (vecScale r2 v) * normSq d (vecScale r3 w)) := by
  rw [gramDet3_scale, normSq_scale, normSq_scale, normSq_scale]
  rw [imul_four_swap (r1 * r1) (normSq d u) (r2 * r2) (normSq d v)]
  rw [imul_four_swap ((r1 * r1) * (r2 * r2)) (normSq d u * normSq d v) (r3 * r3) (normSq d w)]
  rw [imul_comm (gramDet3 d u v w) (((r1 * r1) * (r2 * r2) * (r3 * r3)) * (normSq d u * normSq d v * normSq d w))]
  rw [imul_assoc ((r1 * r1) * (r2 * r2) * (r3 * r3)) (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]
  rw [imul_assoc ((r1 * r1) * (r2 * r2) * (r3 * r3)) (normSq d u * normSq d v * normSq d w) (gramDet3 d u v w)]
  rw [imul_comm (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]

/-- Joint O(d) x (R_{>0})^3 exact cleared-denominator invariance (0 residual). -/
theorem gramDet3_orth_and_rescale_ratio_exact (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q)
    (r1 r2 r3 : Int) (u v w : Vec) :
    gramDet3 d (matVec d Q (vecScale r1 u)) (matVec d Q (vecScale r2 v)) (matVec d Q (vecScale r3 w)) *
      (normSq d u * normSq d v * normSq d w) -
    gramDet3 d u v w *
      (normSq d (matVec d Q (vecScale r1 u)) * normSq d (matVec d Q (vecScale r2 v)) *
       normSq d (matVec d Q (vecScale r3 w))) = 0 := by
  rw [gramDet3_orth_invariant d Q hQ]
  rw [normSq_orth_invariant d Q hQ, normSq_orth_invariant d Q hQ, normSq_orth_invariant d Q hQ]
  rw [gramDet3_positive_rescale_ratio_exact d r1 r2 r3 u v w, isub_self]

/-- Cleared-denominator exact invariance of normalized det G under scaled-orthogonal maps (e.g. Had_d). -/
theorem gramDet3_scaled_orth_ratio_exact (d : Nat) (c : Int) (Q : Mat)
    (hQ : IsScaledOrthogonal d c Q) (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) *
      (normSq d u * normSq d v * normSq d w) =
    gramDet3 d u v w *
      (normSq d (matVec d Q u) * normSq d (matVec d Q v) * normSq d (matVec d Q w)) := by
  rw [gramDet3_scaled_orth d c Q hQ]
  have hu : normSq d (matVec d Q u) = c * normSq d u := hQ u u
  have hv : normSq d (matVec d Q v) = c * normSq d v := hQ v v
  have hw : normSq d (matVec d Q w) = c * normSq d w := hQ w w
  rw [hu, hv, hw]
  rw [imul_four_swap c (normSq d u) c (normSq d v)]
  rw [imul_four_swap (c * c) (normSq d u * normSq d v) c (normSq d w)]
  rw [imul_comm (gramDet3 d u v w) ((c * c * c) * (normSq d u * normSq d v * normSq d w))]
  rw [imul_assoc (c * c * c) (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]
  rw [imul_assoc (c * c * c) (normSq d u * normSq d v * normSq d w) (gramDet3 d u v w)]
  rw [imul_comm (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]

/-! =========================================================================
    SECTION 3: UNCONDITIONAL GRAM PSD NON-NEGATIVITY (det G_{ijk} >= 0)
    ========================================================================= -/

/-- Orthogonal projection of u perpendicular to v (cleared-denominator exact Int). -/
def projPerp (d : Nat) (u v : Vec) : Vec :=
  vecSub (vecScale (normSq d v) u) (vecScale (dot d u v) v)

theorem dot_projPerp_v (d : Nat) (u v : Vec) :
    dot d (projPerp d u v) v = 0 := by
  unfold projPerp
  rw [dot_sub_left, dot_scale_left, dot_scale_left]
  change normSq d v * dot d u v - dot d u v * normSq d v = 0
  rw [imul_comm (dot d u v) (normSq d v), isub_self]

theorem poly_normSq_projPerp (su sv a : Int) :
    (sv * (sv * su) - sv * (a * a)) - (a * (sv * a) - a * (a * sv)) =
    sv * (su * sv - a * a) := by
  have h1 : sv * (sv * su) - sv * (a * a) = sv * (su * sv - a * a) := by
    rw [imul_comm sv su, ← imul_sub]
  have h2 : a * (sv * a) - a * (a * sv) = 0 := by
    rw [imul_comm sv a, isub_self]
  rw [h1, h2, isub_eq]
  have hneg0 : -(0 : Int) = 0 := rfl
  rw [hneg0, iadd_zero]

theorem normSq_projPerp (d : Nat) (u v : Vec) :
    normSq d (projPerp d u v) =
    normSq d v * (normSq d u * normSq d v - dot d u v * dot d u v) := by
  unfold normSq projPerp
  rw [dot_sub_left, dot_sub_right, dot_sub_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_comm d v u]
  exact poly_normSq_projPerp (dot d u u) (dot d v v) (dot d u v)

theorem dot_projPerp_projPerp (d : Nat) (u v w : Vec) :
    dot d (projPerp d u v) (projPerp d w v) =
    normSq d v * (normSq d v * dot d u w - dot d u v * dot d w v) := by
  unfold projPerp
  rw [dot_sub_left, dot_sub_right, dot_sub_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_comm d v w]
  change (normSq d v * (normSq d v * dot d u w) - normSq d v * (dot d w v * dot d u v)) -
         (dot d u v * (normSq d v * dot d w v) - dot d u v * (dot d w v * normSq d v)) =
         normSq d v * (normSq d v * dot d u w - dot d u v * dot d w v)
  have hcancel : dot d u v * (normSq d v * dot d w v) - dot d u v * (dot d w v * normSq d v) = 0 := by
    rw [imul_comm (normSq d v) (dot d w v), isub_self]
  rw [hcancel, isub_eq]
  have hneg0 : -(0 : Int) = 0 := rfl
  rw [hneg0, iadd_zero, imul_comm (dot d w v) (dot d u v), ← imul_sub]

theorem poly_gramDet3_schur (su sv sw a b c : Int) :
    sv * (su * sv * sw + 2 * (a * b * c) - su * (b * b) - sv * (c * c) - sw * (a * a)) =
    (su * sv - a * a) * (sw * sv - b * b) - (sv * c - a * b) * (sv * c - a * b) := by
  rw [isub_mul, imul_sub, imul_sub, i_sub_sq]
  rw [imul_sub, imul_sub, imul_sub, imul_add]
  have r1 : (su * sv) * (sw * sv) = sv * (su * sv * sw) := by
    rw [imul_four_swap su sv sw sv, imul_comm (su * sw) (sv * sv)]
    rw [imul_assoc sv sv (su * sw), imul_comm sv (su * sw), imul_assoc su sw sv]
    rw [imul_comm sw sv, ← imul_assoc su sv sw]
  have r2 : (su * sv) * (b * b) = sv * (su * (b * b)) := by
    rw [imul_comm su sv, imul_assoc]
  have r3 : (a * a) * (sw * sv) = sv * (sw * (a * a)) := by
    rw [imul_comm sw sv, imul_comm (a * a) (sv * sw), imul_assoc]
  have r4 : (a * a) * (b * b) = (a * b) * (a * b) := (imul_four_swap a b a b).symm
  have r5 : (sv * c) * (sv * c) = sv * (sv * (c * c)) := by
    rw [imul_four_swap sv c sv c, imul_assoc]
  have r6 : 2 * ((sv * c) * (a * b)) = sv * (2 * (a * b * c)) := by
    rw [imul_comm (sv * c) (a * b), imul_comm sv c, ← imul_assoc (a * b) c sv]
    rw [imul_comm (a * b * c) sv, ← imul_assoc 2 sv (a * b * c), imul_comm 2 sv, imul_assoc]
  rw [r1, r2, r3, r4, r5, r6]
  have hfin : ∀ T1 T2 T3 T4 T5 K : Int,
      T1 + T2 - T3 - T4 - T5 =
      ((T1 - T3) - (T5 - K)) - (T4 + K - T2) := by
    intro T1 T2 T3 T4 T5 K
    rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
    rw [ineg_add, ineg_add, ineg_add, ineg_neg, ineg_neg]
    rw [← iadd_assoc (T1 + -T3) (-T5) K]
    rw [iadd_assoc (-T4) (-K) T2, iadd_comm (-K) T2, ← iadd_assoc (-T4) T2 (-K)]
    rw [iadd_four_swap ((T1 + -T3) + -T5) K (-T4 + T2) (-K)]
    rw [iadd_neg_right K, iadd_zero]
    rw [iadd_comm (-T4) T2]
    rw [iadd_assoc (T1 + -T3) (-T5) (T2 + -T4)]
    rw [iadd_comm (-T5) (T2 + -T4)]
    rw [← iadd_assoc (T1 + -T3) (T2 + -T4) (-T5)]
    rw [iadd_four_swap T1 (-T3) T2 (-T4)]
    rw [← iadd_assoc (T1 + T2) (-T3) (-T4)]
  exact hfin (sv * (su * sv * sw)) (sv * (2 * (a * b * c))) (sv * (su * (b * b)))
    (sv * (sv * (c * c))) (sv * (sw * (a * a))) ((a * b) * (a * b))

/-- Exact polynomial Schur-complement factorization:
    (||v||^2)^3 * det G(u,v,w) = ||projPerp u v||^2 ||projPerp w v||^2 - <projPerp u v, projPerp w v>^2. -/
theorem gramDet3_schur_identity (d : Nat) (u v w : Vec) :
    normSq d v * normSq d v * normSq d v * gramDet3 d u v w =
    normSq d (projPerp d u v) * normSq d (projPerp d w v) -
    dot d (projPerp d u v) (projPerp d w v) * dot d (projPerp d u v) (projPerp d w v) := by
  rw [normSq_projPerp d u v, normSq_projPerp d w v, dot_projPerp_projPerp d u v w]
  unfold gramDet3
  rw [dot_comm d w v, dot_comm d u w]
  rw [imul_four_swap (normSq d v) (normSq d u * normSq d v - dot d u v * dot d u v)
        (normSq d v) (normSq d w * normSq d v - dot d v w * dot d v w)]
  rw [imul_four_swap (normSq d v) (normSq d v * dot d w u - dot d u v * dot d v w)
        (normSq d v) (normSq d v * dot d w u - dot d u v * dot d v w)]
  rw [← imul_sub (normSq d v * normSq d v)]
  rw [imul_assoc (normSq d v * normSq d v) (normSq d v)]
  apply congrArg (fun t => (normSq d v * normSq d v) * t)
  exact poly_gramDet3_schur (normSq d u) (normSq d v) (normSq d w) (dot d u v) (dot d v w) (dot d w u)

/-- Unconditional Gram PSD non-negativity det G(u, v, w) >= 0 in arbitrary dimension d. -/
theorem gramDet3_nonneg (d : Nat) (u v w : Vec) : 0 ≤ gramDet3 d u v w := by
  cases int_zero_or_pos_of_nonneg (normSq_nonneg d v) with
  | inl hv0 =>
    have huv : dot d u v = 0 := dot_zero_of_normSq_zero d u v hv0
    have hvw : dot d v w = 0 := by rw [dot_comm]; exact dot_zero_of_normSq_zero d w v hv0
    have hdet0 : gramDet3 d u v w = 0 := by
      unfold gramDet3
      rw [hv0, huv, hvw]
      rw [imul_zero, izero_mul, izero_mul, izero_mul, imul_zero]
      rw [imul_zero, izero_mul, imul_zero]
      rw [iadd_zero, isub_self, isub_self, isub_self]
    rw [hdet0]
    exact ile_refl_af 0
  | inr hvpos =>
    have hcube : 1 ≤ normSq d v * normSq d v * normSq d v :=
      int_mul_pos_of_pos (int_mul_pos_of_pos hvpos hvpos) hvpos
    apply int_nonneg_of_mul_pos_left hcube
    rw [gramDet3_schur_identity d u v w]
    exact gramDet2_nonneg d (projPerp d u v) (projPerp d w v)

theorem sphereGramDet3_nonneg (d : Nat) (S : Int) (u v w : Vec)
    (hu : normSq d u = S) (hv : normSq d v = S) (hw : normSq d w = S) :
    0 ≤ sphereGramDet3 S (dot d u v) (dot d v w) (dot d w u) := by
  rw [← gramDet3_eq_sphereGramDet3 d S u v w hu hv hw]
  exact gramDet3_nonneg d u v w

/-! =========================================================================
    SECTION 4: CAYLEY-MENGER CHORD IDENTITIES, S_3 SYMMETRY & WITNESSES
    ========================================================================= -/

def chordSq (d : Nat) (u v : Vec) : Int := normSq d (vecSub u v)

theorem chordSq_eq (d : Nat) (u v : Vec) :
    chordSq d u v = normSq d u + normSq d v - 2 * dot d u v := by
  unfold chordSq normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm d v u]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
  rw [iadd_assoc (dot d u u) (-(dot d u v)) (-(dot d u v) + dot d v v)]
  rw [← iadd_assoc (-(dot d u v)) (-(dot d u v)) (dot d v v)]
  rw [← ineg_add, ← itwo_mul]
  rw [iadd_comm (-(2 * dot d u v)) (dot d v v), ← iadd_assoc]

theorem chordSq_sphere_eq (d : Nat) (S : Int) (u v : Vec)
    (hu : normSq d u = S) (hv : normSq d v = S) :
    chordSq d u v = 2 * (S - dot d u v) := by
  rw [chordSq_eq, hu, hv, ← itwo_mul, ← imul_sub]

theorem chordSq_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v : Vec) :
    chordSq d (matVec d Q u) (matVec d Q v) = chordSq d u v := by
  rw [chordSq_eq, chordSq_eq, normSq_orth_invariant d Q hQ u, normSq_orth_invariant d Q hQ v, hQ u v]

/-- 4x4 Heron / Cayley-Menger triangle determinant (= 16 * Area(u,v,w)^2). -/
def cm3 (d12 d23 d31 : Int) : Int :=
  2 * (d12 * d23 + d23 * d31 + d31 * d12) - (d12 * d12 + d23 * d23 + d31 * d31)

theorem poly_cm3_heron (A B P : Int) :
    cm3 A (A + B - 2 * P) B = 4 * (A * B - P * P) := by
  unfold cm3
  have hAB : (A + B - 2 * P) * (A + B - 2 * P) =
      (A + B) * (A + B) + (2 * P) * (2 * P) - 2 * ((A + B) * (2 * P)) := i_sub_sq (A + B) (2 * P)
  have hsqAB : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [iadd_mul, imul_add, imul_add, imul_comm B A, iadd_assoc (A * A) (A * B)]
    rw [← iadd_assoc (A * B) (A * B) (B * B), ← itwo_mul, ← iadd_assoc]
  have h4P : (2 * P) * (2 * P) = 4 * (P * P) := by
    rw [imul_four_swap 2 P 2 P]
    rfl
  rw [hAB, hsqAB, h4P, imul_sub 4 (A * B) (P * P)]
  rw [imul_sub A (A + B) (2 * P), isub_mul (A + B) (2 * P) B]
  rw [imul_add A A B, iadd_mul A B B, imul_comm B A]
  have hP1 : A * (2 * P) + 2 * P * B = (A + B) * (2 * P) := by
    rw [iadd_mul, imul_comm (2 * P) B]
  have h2l : 2 * ((A * A + A * B - A * (2 * P)) + (A * B + B * B - 2 * P * B) + A * B) =
      2 * (A * A) + 2 * (B * B) + 6 * (A * B) - 2 * ((A + B) * (2 * P)) := by
    rw [isub_eq, isub_eq]
    rw [iadd_four_swap (A * A + A * B) (-(A * (2 * P))) (A * B + B * B) (-(2 * P * B))]
    rw [← ineg_add, hP1]
    rw [iadd_assoc ((A * A + A * B) + (A * B + B * B)) (-((A + B) * (2 * P))) (A * B)]
    rw [iadd_comm (-((A + B) * (2 * P))) (A * B)]
    rw [← iadd_assoc ((A * A + A * B) + (A * B + B * B)) (A * B) (-((A + B) * (2 * P)))]
    rw [← isub_eq, imul_sub]
    apply congrArg (fun t => t - 2 * ((A + B) * (2 * P)))
    rw [iadd_comm (A * B) (B * B), iadd_four_swap (A * A) (A * B) (B * B) (A * B)]
    rw [← itwo_mul (A * B)]
    rw [iadd_assoc (A * A + B * B) (2 * (A * B)) (A * B)]
    have h3 : 2 * (A * B) + A * B = 3 * (A * B) := by
      have h3n : (3 : Int) = 2 + 1 := rfl
      rw [h3n, iadd_mul, ione_mul]
    rw [h3, imul_add, imul_add]
    have h6 : 2 * (3 * (A * B)) = 6 * (A * B) := by
      rw [← imul_assoc]
      rfl
    rw [h6]
  have h2r :
      A * A + (A * A + 2 * (A * B) + B * B + 4 * (P * P) - 2 * ((A + B) * (2 * P))) + B * B =
      (2 * (A * A) + 2 * (B * B) + 2 * (A * B) - 2 * ((A + B) * (2 * P))) + 4 * (P * P) := by
    rw [isub_eq, isub_eq]
    rw [iadd_assoc (A * A + 2 * (A * B) + B * B) (4 * (P * P)) (-(2 * ((A + B) * (2 * P))))]
    rw [iadd_comm (4 * (P * P)) (-(2 * ((A + B) * (2 * P))))]
    rw [← iadd_assoc (A * A + 2 * (A * B) + B * B) (-(2 * ((A + B) * (2 * P)))) (4 * (P * P))]
    rw [← iadd_assoc (A * A) (A * A + 2 * (A * B) + B * B + -(2 * ((A + B) * (2 * P)))) (4 * (P * P))]
    rw [iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B + -(2 * ((A + B) * (2 * P))))) (4 * (P * P)) (B * B)]
    rw [iadd_comm (4 * (P * P)) (B * B)]
    rw [← iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B + -(2 * ((A + B) * (2 * P))))) (B * B) (4 * (P * P))]
    apply congrArg (fun t => t + 4 * (P * P))
    rw [← iadd_assoc (A * A) (A * A + 2 * (A * B) + B * B) (-(2 * ((A + B) * (2 * P))))]
    rw [iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B)) (-(2 * ((A + B) * (2 * P)))) (B * B)]
    rw [iadd_comm (-(2 * ((A + B) * (2 * P)))) (B * B)]
    rw [← iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B)) (B * B) (-(2 * ((A + B) * (2 * P))))]
    apply congrArg (fun t => t + -(2 * ((A + B) * (2 * P))))
    rw [← iadd_assoc (A * A) (A * A + 2 * (A * B)) (B * B)]
    rw [← iadd_assoc (A * A) (A * A) (2 * (A * B)), ← itwo_mul (A * A)]
    rw [iadd_assoc (2 * (A * A) + 2 * (A * B)) (B * B) (B * B), ← itwo_mul (B * B)]
    rw [iadd_assoc (2 * (A * A)) (2 * (A * B)) (2 * (B * B)), iadd_comm (2 * (A * B)) (2 * (B * B))]
    rw [← iadd_assoc]
  rw [h2l, h2r]
  have h6_2 : 6 * (A * B) = 2 * (A * B) + 4 * (A * B) := by
    have h6n : (6 : Int) = 2 + 4 := rfl
    rw [h6n, iadd_mul]
  rw [h6_2]
  have hcancel : ∀ X Y Q R : Int,
      ((X + (Q + R)) - Y) - (((X + Q) - Y) + (4 * (P * P))) = R - 4 * (P * P) := by
    intro X Y Q R
    rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_add, ineg_neg]
    rw [← iadd_assoc X Q R, iadd_assoc (X + Q) R (-Y), iadd_comm R (-Y), ← iadd_assoc (X + Q) (-Y) R]
    have hneg : -((X + Q) + -Y) = -(X + Q) + Y := by
      rw [ineg_add (X + Q) (-Y), ineg_neg]
    rw [← hneg]
    rw [iadd_assoc ((X + Q) + -Y) R (-((X + Q) + -Y) + -(4 * (P * P)))]
    rw [iadd_comm R (-((X + Q) + -Y) + -(4 * (P * P)))]
    rw [iadd_assoc (-((X + Q) + -Y)) (-(4 * (P * P))) R]
    rw [← iadd_assoc ((X + Q) + -Y) (-((X + Q) + -Y)) (-(4 * (P * P)) + R)]
    rw [iadd_neg_right, izero_add, iadd_comm]
  exact hcancel (2 * (A * A) + 2 * (B * B)) (2 * ((A + B) * (2 * P))) (2 * (A * B)) (4 * (A * B))

theorem cm3_eq_4_gramDet2_diff (d : Nat) (u v w : Vec) :
    cm3 (chordSq d u v) (chordSq d v w) (chordSq d w u) =
    4 * (normSq d (vecSub v u) * normSq d (vecSub w u) -
         dot d (vecSub v u) (vecSub w u) * dot d (vecSub v u) (vecSub w u)) := by
  have h12 : chordSq d u v = normSq d (vecSub v u) := by
    rw [chordSq_eq]
    unfold normSq
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm d v u]
    rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [iadd_assoc (dot d v v) (-(dot d u v)) (-(dot d u v) + dot d u u)]
    rw [← iadd_assoc (-(dot d u v)) (-(dot d u v)) (dot d u u)]
    rw [← ineg_add, ← itwo_mul]
    rw [iadd_comm (-(2 * dot d u v)) (dot d u u), ← iadd_assoc, iadd_comm (dot d v v) (dot d u u)]
  have h31 : chordSq d w u = normSq d (vecSub w u) := rfl
  have h23 : chordSq d v w =
      normSq d (vecSub v u) + normSq d (vecSub w u) - 2 * dot d (vecSub v u) (vecSub w u) := by
    have hdiff : ∀ i, vecSub v w i = vecSub (vecSub v u) (vecSub w u) i := by
      intro i
      unfold vecSub
      rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
      rw [iadd_assoc (v i) (-(u i)) (-(w i) + u i)]
      rw [iadd_comm (-(w i)) (u i), ← iadd_assoc (-(u i)) (u i) (-(w i)), iadd_neg_left, izero_add]
    have hns : chordSq d v w = chordSq d (vecSub v u) (vecSub w u) := by
      unfold chordSq normSq dot
      exact finSum_ext d _ _ (fun i _ => by rw [hdiff i])
    rw [hns, chordSq_eq]
  rw [h12, h23, h31]
  exact poly_cm3_heron (normSq d (vecSub v u)) (normSq d (vecSub w u)) (dot d (vecSub v u) (vecSub w u))

theorem cm3_nonneg (d : Nat) (u v w : Vec) :
    0 ≤ cm3 (chordSq d u v) (chordSq d v w) (chordSq d w u) := by
  rw [cm3_eq_4_gramDet2_diff]
  have h4 : (0 : Int) ≤ 4 := by
    apply (izdiff_le_iff_nonneg 0 4).2
    exists 4
  exact imul_nonneg_af h4 (gramDet2_nonneg d (vecSub v u) (vecSub w u))

theorem cm3_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    cm3 (chordSq d (matVec d Q u) (matVec d Q v))
        (chordSq d (matVec d Q v) (matVec d Q w))
        (chordSq d (matVec d Q w) (matVec d Q u)) =
    cm3 (chordSq d u v) (chordSq d v w) (chordSq d w u) := by
  rw [chordSq_orth_invariant d Q hQ u v, chordSq_orth_invariant d Q hQ v w,
      chordSq_orth_invariant d Q hQ w u]

/-- 5x5 origin-tetrahedron Cayley-Menger determinant in terms of squared norms and chord lengths. -/
def cm4Origin (d : Nat) (u v w : Vec) : Int :=
  8 * (normSq d u * normSq d v * normSq d w)
  + 2 * ((normSq d u + normSq d v - chordSq d u v) *
         (normSq d v + normSq d w - chordSq d v w) *
         (normSq d w + normSq d u - chordSq d w u))
  - 2 * normSq d u * ((normSq d v + normSq d w - chordSq d v w) * (normSq d v + normSq d w - chordSq d v w))
  - 2 * normSq d v * ((normSq d w + normSq d u - chordSq d w u) * (normSq d w + normSq d u - chordSq d w u))
  - 2 * normSq d w * ((normSq d u + normSq d v - chordSq d u v) * (normSq d u + normSq d v - chordSq d u v))

theorem poly_cm4Origin_eq_8 (s1 s2 s3 a b c : Int) :
    8 * (s1 * s2 * s3) + 2 * ((2 * a) * (2 * b) * (2 * c))
    - 2 * s1 * ((2 * b) * (2 * b)) - 2 * s2 * ((2 * c) * (2 * c)) - 2 * s3 * ((2 * a) * (2 * a)) =
    8 * (s1 * s2 * s3 + 2 * (a * b * c) - s1 * (b * b) - s2 * (c * c) - s3 * (a * a)) := by
  have h8a : (2 : Int) * 2 * 2 = 8 := rfl
  have h8b : (2 : Int) * (2 * 2) = 8 := rfl
  have t2 : 2 * (2 * a * (2 * b) * (2 * c)) = 8 * (2 * (a * b * c)) := by
    rw [imul_four_swap 2 a 2 b, imul_four_swap (2 * 2) (a * b) 2 c]
    rw [← imul_assoc 2 (2 * 2 * 2) (a * b * c), imul_comm 2 (2 * 2 * 2), imul_assoc, h8a]
  have t3 : 2 * s1 * (2 * b * (2 * b)) = 8 * (s1 * (b * b)) := by
    rw [imul_four_swap 2 b 2 b, imul_four_swap 2 s1 (2 * 2) (b * b), h8b]
  have t4 : 2 * s2 * (2 * c * (2 * c)) = 8 * (s2 * (c * c)) := by
    rw [imul_four_swap 2 c 2 c, imul_four_swap 2 s2 (2 * 2) (c * c), h8b]
  have t5 : 2 * s3 * (2 * a * (2 * a)) = 8 * (s3 * (a * a)) := by
    rw [imul_four_swap 2 a 2 a, imul_four_swap 2 s3 (2 * 2) (a * a), h8b]
  rw [t2, t3, t4, t5, ← imul_add, ← imul_sub, ← imul_sub, ← imul_sub]

/-- Exact identity: 5x5 origin-tetrahedron Cayley-Menger determinant equals 8 * det G(u,v,w). -/
theorem cm4Origin_eq_8_gramDet3 (d : Nat) (u v w : Vec) :
    cm4Origin d u v w = 8 * gramDet3 d u v w := by
  unfold cm4Origin gramDet3
  have h12 : normSq d u + normSq d v - chordSq d u v = 2 * dot d u v := by
    rw [chordSq_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [← iadd_assoc (normSq d u + normSq d v) (-(normSq d u + normSq d v)) (2 * dot d u v)]
    rw [iadd_neg_right, izero_add]
  have h23 : normSq d v + normSq d w - chordSq d v w = 2 * dot d v w := by
    rw [chordSq_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [← iadd_assoc (normSq d v + normSq d w) (-(normSq d v + normSq d w)) (2 * dot d v w)]
    rw [iadd_neg_right, izero_add]
  have h31 : normSq d w + normSq d u - chordSq d w u = 2 * dot d w u := by
    rw [chordSq_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [← iadd_assoc (normSq d w + normSq d u) (-(normSq d w + normSq d u)) (2 * dot d w u)]
    rw [iadd_neg_right, izero_add]
  rw [h12, h23, h31]
  exact poly_cm4Origin_eq_8 (normSq d u) (normSq d v) (normSq d w) (dot d u v) (dot d v w) (dot d w u)

theorem cm4Origin_nonneg (d : Nat) (u v w : Vec) : 0 ≤ cm4Origin d u v w := by
  rw [cm4Origin_eq_8_gramDet3]
  have h8 : (0 : Int) ≤ 8 := by
    apply (izdiff_le_iff_nonneg 0 8).2
    exists 8
  exact imul_nonneg_af h8 (gramDet3_nonneg d u v w)

theorem cm4Origin_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    cm4Origin d (matVec d Q u) (matVec d Q v) (matVec d Q w) = cm4Origin d u v w := by
  rw [cm4Origin_eq_8_gramDet3, cm4Origin_eq_8_gramDet3, gramDet3_orth_invariant d Q hQ]

/- Full S_3 triangle symmetry of tripleProd and gramDet3 -/

theorem tripleProd_swap_uv (d : Nat) (u v w : Vec) :
    tripleProd d v u w = tripleProd d u v w := by
  unfold tripleProd
  rw [dot_comm d v u, dot_comm d u w, dot_comm d w v]
  rw [imul_assoc (dot d u v) (dot d w u) (dot d v w), imul_comm (dot d w u) (dot d v w)]
  rw [← imul_assoc]

theorem tripleProd_swap_vw (d : Nat) (u v w : Vec) :
    tripleProd d u w v = tripleProd d u v w := by
  unfold tripleProd
  rw [dot_comm d u w, dot_comm d w v, dot_comm d v u]
  rw [imul_assoc (dot d w u) (dot d v w) (dot d u v), imul_comm (dot d w u) (dot d v w * dot d u v)]
  rw [imul_comm (dot d v w) (dot d u v)]

theorem tripleProd_cycle (d : Nat) (u v w : Vec) :
    tripleProd d v w u = tripleProd d u v w := by
  unfold tripleProd
  rw [imul_comm (dot d v w * dot d w u) (dot d u v), ← imul_assoc]

theorem gramDet3_swap_uv (d : Nat) (u v w : Vec) :
    gramDet3 d v u w = gramDet3 d u v w := by
  unfold gramDet3
  rw [dot_comm d v u, dot_comm d u w, dot_comm d w v]
  rw [imul_comm (normSq d v) (normSq d u)]
  have ht : dot d u v * dot d w u * dot d v w = dot d u v * dot d v w * dot d w u := by
    rw [imul_assoc, imul_comm (dot d w u) (dot d v w), ← imul_assoc]
  rw [ht]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
  rw [iadd_assoc (normSq d u * normSq d v * normSq d w + 2 * (dot d u v * dot d v w * dot d w u))
        (-(normSq d v * (dot d w u * dot d w u))) (-(normSq d u * (dot d v w * dot d v w)))]
  rw [iadd_comm (-(normSq d v * (dot d w u * dot d w u))) (-(normSq d u * (dot d v w * dot d v w)))]
  rw [← iadd_assoc]

theorem gramDet3_swap_vw (d : Nat) (u v w : Vec) :
    gramDet3 d u w v = gramDet3 d u v w := by
  unfold gramDet3
  rw [dot_comm d u w, dot_comm d w v, dot_comm d v u]
  rw [imul_assoc (normSq d u) (normSq d w) (normSq d v), imul_comm (normSq d w) (normSq d v),
      ← imul_assoc (normSq d u) (normSq d v) (normSq d w)]
  have ht : dot d w u * dot d v w * dot d u v = dot d u v * dot d v w * dot d w u := by
    rw [imul_assoc, imul_comm (dot d w u) (dot d v w * dot d u v), imul_comm (dot d v w) (dot d u v)]
  rw [ht]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
  rw [iadd_assoc ((normSq d u * normSq d v * normSq d w + 2 * (dot d u v * dot d v w * dot d w u)) +
        -(normSq d u * (dot d v w * dot d v w)))
        (-(normSq d w * (dot d u v * dot d u v))) (-(normSq d v * (dot d w u * dot d w u)))]
  rw [iadd_comm (-(normSq d w * (dot d u v * dot d u v))) (-(normSq d v * (dot d w u * dot d w u)))]
  rw [← iadd_assoc]

theorem gramDet3_cycle (d : Nat) (u v w : Vec) :
    gramDet3 d v w u = gramDet3 d u v w := by
  rw [gramDet3_swap_vw d v u w, gramDet3_swap_uv d u v w]

theorem poly_gramDet3_coplanar_aux (α β su sv a p q : Int)
    (hp : p = α * su + β * a) (hq : q = α * a + β * sv) :
    su * sv * (α * p + β * q) + 2 * (a * q * p) - su * (q * q) - sv * (p * p) -
    (α * p + β * q) * (a * a) = 0 := by
  have hL1 : su * q - a * p = β * (su * sv - a * a) := by
    rw [hp, hq, imul_add, imul_add, imul_comm su (α * a), imul_comm a (α * su)]
    rw [imul_assoc α a su, imul_comm a su, ← imul_assoc α su a]
    rw [isub_eq, ineg_add, iadd_assoc (α * su * a) (su * (β * sv)) (-(α * su * a) + -(a * (β * a)))]
    rw [iadd_comm (su * (β * sv)) (-(α * su * a) + -(a * (β * a)))]
    rw [iadd_assoc (-(α * su * a)) (-(a * (β * a))) (su * (β * sv))]
    rw [← iadd_assoc (α * su * a) (-(α * su * a)) (-(a * (β * a)) + su * (β * sv))]
    rw [iadd_neg_right, izero_add, iadd_comm, ← isub_eq]
    rw [imul_comm su (β * sv), imul_assoc β sv su, imul_comm sv su]
    rw [imul_comm a (β * a), imul_assoc β a a, ← imul_sub]
  have hL2 : sv * p - a * q = α * (su * sv - a * a) := by
    rw [hp, hq, imul_add, imul_add, imul_comm sv (β * a), imul_comm a (β * sv)]
    rw [imul_assoc β a sv, imul_comm a sv, ← imul_assoc β sv a]
    rw [isub_eq, ineg_add]
    rw [iadd_four_swap (sv * (α * su)) (β * sv * a) (-(a * (α * a))) (-(β * sv * a))]
    rw [iadd_neg_right, iadd_zero, ← isub_eq]
    rw [imul_comm sv (α * su), imul_assoc α su sv]
    rw [imul_comm a (α * a), imul_assoc α a a, ← imul_sub]
  have hcomb : su * (q * q) + sv * (p * p) - 2 * (a * q * p) =
      (α * p + β * q) * (su * sv - a * a) := by
    have hsplit : su * (q * q) + sv * (p * p) - 2 * (a * q * p) =
        q * (su * q - a * p) + p * (sv * p - a * q) := by
      rw [imul_sub, imul_sub, imul_comm q (su * q), imul_assoc su q q]
      rw [imul_comm p (sv * p), imul_assoc sv p p]
      have hqp1 : q * (a * p) = a * q * p := by
        rw [imul_comm q (a * p), imul_assoc a p q, imul_comm p q, ← imul_assoc]
      have hqp2 : p * (a * q) = a * q * p := imul_comm p (a * q)
      rw [hqp1, hqp2]
      rw [isub_eq, isub_eq, isub_eq, iadd_four_swap (su * (q * q)) (-(a * q * p)) (sv * (p * p)) (-(a * q * p))]
      rw [← ineg_add, ← itwo_mul]
    rw [hsplit, hL1, hL2, iadd_mul]
    rw [imul_comm q (β * (su * sv - a * a)), imul_assoc β (su * sv - a * a) q]
    rw [imul_comm (su * sv - a * a) q, ← imul_assoc β q (su * sv - a * a)]
    rw [imul_comm p (α * (su * sv - a * a)), imul_assoc α (su * sv - a * a) p]
    rw [imul_comm (su * sv - a * a) p, ← imul_assoc α p (su * sv - a * a)]
    rw [iadd_comm]
  have hrew : ∀ M1 M2 M3 M4 M5 : Int,
      M1 + M2 - M3 - M4 - M5 = (M1 - M5) - (M3 + M4 - M2) := by
    intro M1 M2 M3 M4 M5
    rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
    rw [ineg_add, ineg_add, ineg_neg]
    rw [iadd_assoc (M1 + M2 + -M3) (-M4) (-M5), iadd_comm (-M4) (-M5), ← iadd_assoc (M1 + M2 + -M3) (-M5) (-M4)]
    rw [iadd_assoc (M1 + M2) (-M3) (-M5), iadd_comm (-M3) (-M5), ← iadd_assoc (M1 + M2) (-M5) (-M3)]
    rw [iadd_assoc M1 M2 (-M5), iadd_comm M2 (-M5), ← iadd_assoc M1 (-M5) M2]
    rw [iadd_assoc (M1 + -M5) M2 (-M3), iadd_assoc (M1 + -M5) (M2 + -M3) (-M4)]
    rw [iadd_comm M2 (-M3), iadd_assoc (-M3) M2 (-M4), iadd_comm M2 (-M4), ← iadd_assoc (-M3) (-M4) M2]
  rw [hrew (su * sv * (α * p + β * q)) (2 * (a * q * p)) (su * (q * q)) (sv * (p * p)) ((α * p + β * q) * (a * a))]
  rw [hcomb, imul_comm (su * sv) (α * p + β * q), ← imul_sub, isub_self]

theorem poly_gramDet3_coplanar (α β su sv a : Int) :
    su * sv * (α * (α * su + β * a) + β * (α * a + β * sv))
    + 2 * (a * (α * a + β * sv) * (α * su + β * a))
    - su * ((α * a + β * sv) * (α * a + β * sv))
    - sv * ((α * su + β * a) * (α * su + β * a))
    - (α * (α * su + β * a) + β * (α * a + β * sv)) * (a * a) = 0 :=
  poly_gramDet3_coplanar_aux α β su sv a (α * su + β * a) (α * a + β * sv) rfl rfl

/-- Coplanar / linear-dependence degeneracy theorem: if w = alpha*u + beta*v, det G(u,v,w) = 0. -/
theorem gramDet3_coplanar_zero (d : Nat) (α β : Int) (u v : Vec) :
    gramDet3 d u v (vecAdd (vecScale α u) (vecScale β v)) = 0 := by
  have hwu : dot d (vecAdd (vecScale α u) (vecScale β v)) u = α * normSq d u + β * dot d u v := by
    unfold normSq
    rw [dot_add_left, dot_scale_left, dot_scale_left, dot_comm d v u]
  have hvw : dot d v (vecAdd (vecScale α u) (vecScale β v)) = α * dot d u v + β * normSq d v := by
    unfold normSq
    rw [dot_add_right, dot_scale_right, dot_scale_right, dot_comm d v u]
  have hsw : normSq d (vecAdd (vecScale α u) (vecScale β v)) =
      α * (α * normSq d u + β * dot d u v) + β * (α * dot d u v + β * normSq d v) := by
    change dot d (vecAdd (vecScale α u) (vecScale β v)) (vecAdd (vecScale α u) (vecScale β v)) = _
    rw [dot_add_left, dot_scale_left, dot_scale_left]
    rw [dot_comm d u (vecAdd (vecScale α u) (vecScale β v)), hwu, hvw]
  unfold gramDet3
  rw [hsw, hwu, hvw]
  exact poly_gramDet3_coplanar α β (normSq d u) (normSq d v) (dot d u v)

/-- Orthogonal triad maximizer: pairwise orthogonal vectors achieve det G = ||u||^2 ||v||^2 ||w||^2. -/
theorem gramDet3_orthogonal_eq_prod (d : Nat) (u v w : Vec)
    (h1 : dot d u v = 0) (h2 : dot d v w = 0) (h3 : dot d w u = 0) :
    gramDet3 d u v w = normSq d u * normSq d v * normSq d w := by
  unfold gramDet3
  rw [h1, h2, h3, izero_mul, izero_mul, imul_zero, imul_zero, imul_zero, imul_zero]
  rw [iadd_zero, isub_eq, isub_eq, isub_eq]
  have hneg0 : -(0 : Int) = 0 := rfl
  rw [hneg0, iadd_zero, iadd_zero, iadd_zero]

/- Concrete 3D witnesses: orthogonal triad (det G = 1, CM4 = 8) vs coplanar triad (det G = 0). -/

theorem witness_orth_triad_gramDet3 :
    gramDet3 3 (basisVec 0) (basisVec 1) (basisVec 2) = 1 := rfl

theorem witness_orth_triad_cm4Origin :
    cm4Origin 3 (basisVec 0) (basisVec 1) (basisVec 2) = 8 := rfl

theorem witness_coplanar_triad_gramDet3 :
    gramDet3 3 (basisVec 0) (basisVec 1) (vecAdd (basisVec 0) (basisVec 1)) = 0 := rfl

theorem witness_orth_vs_coplanar_separation :
    gramDet3 3 (basisVec 0) (basisVec 1) (basisVec 2) ≠
    gramDet3 3 (basisVec 0) (basisVec 1) (vecAdd (basisVec 0) (basisVec 1)) := by
  intro h
  have h10 : (1 : Int) = 0 := h
  exact Nat.noConfusion (Int.ofNat.inj h10)

/-! =========================================================================
    SECTION 5: 3-BODY TRIANGLE ASSOCIATIVITY SEPARATION (SHATTERING E1 WALL)
    ========================================================================= -/

abbrev Magma4 := Nat → Nat → Nat

def all4 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3
def all3 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2
def sum4 (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3

def isComm4Bool (m : Magma4) : Bool :=
  all4 (fun a => all4 (fun b => Nat.beq (m a b) (m b a)))

def isAssoc4Bool (m : Magma4) : Bool :=
  all4 (fun a => all4 (fun b => all4 (fun c => Nat.beq (m (m a b) c) (m a (m b c)))))

/-- Canonical order-4 associative commutative group Z_4. -/
def z4Magma : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 0
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

/-- Canonical order-4 associative commutative Klein four-group V_4. -/
def v4Magma : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

/-- Commutative NON-associative Latin-square quasigroup matching Z_4's full 1-hop node summary. -/
def nonAssocQuasigroup4 : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 3
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

theorem z4_is_comm : isComm4Bool z4Magma = true := rfl
theorem z4_is_assoc : isAssoc4Bool z4Magma = true := rfl
theorem v4_is_comm : isComm4Bool v4Magma = true := rfl
theorem v4_is_assoc : isAssoc4Bool v4Magma = true := rfl
theorem nonAssoc_is_comm : isComm4Bool nonAssocQuasigroup4 = true := rfl
theorem nonAssoc_not_assoc : isAssoc4Bool nonAssocQuasigroup4 = false := rfl

theorem nonAssoc_explicit_witness :
    nonAssocQuasigroup4 (nonAssocQuasigroup4 0 2) 3 ≠
    nonAssocQuasigroup4 0 (nonAssocQuasigroup4 2 3) := by
  intro h
  exact Nat.noConfusion h

/-- Extract slot alpha in {0,1,2} from triple (a, b, m a b). -/
def tripleSlot (m : Magma4) (a b slot : Nat) : Nat :=
  match slot with
  | 0 => a
  | 1 => b
  | _ => m a b

/-- 1-hop pairwise degree count for triple (a,b) on channel (alpha, beta). -/
def pairwiseDegree (m : Magma4) (a b alpha beta : Nat) : Nat :=
  sum4 (fun x => sum4 (fun y => if Nat.beq (tripleSlot m a b alpha) (tripleSlot m x y beta) then 1 else 0))

/-- Check whether every triple in m has uniform degree 4 across all 9 pairwise slot channels. -/
def allPairwiseDegreesEq4 (m : Magma4) : Bool :=
  all4 (fun a => all4 (fun b => all3 (fun alpha => all3 (fun beta => Nat.beq (pairwiseDegree m a b alpha beta) 4))))

/-- 1-hop self-match counts across the 16 triples for each pattern class 0..4. -/
def selfMatchClass (m : Magma4) (a b : Nat) : Nat :=
  let c := m a b
  let ab := Nat.beq a b
  let ac := Nat.beq a c
  let bc := Nat.beq b c
  if ab && ac then 0
  else if ab then 1
  else if ac then 2
  else if bc then 3
  else 4

def selfMatchClassCount (m : Magma4) (cls : Nat) : Nat :=
  sum4 (fun a => sum4 (fun b => if Nat.beq (selfMatchClass m a b) cls then 1 else 0))

def selfMatchHistogram (m : Magma4) : Nat × Nat × Nat × Nat × Nat :=
  (selfMatchClassCount m 0, selfMatchClassCount m 1, selfMatchClassCount m 2,
   selfMatchClassCount m 3, selfMatchClassCount m 4)

/-- Exact 3-body Cayley triangle associativity match count (64 iff associative). -/
def assocTriangleMatchCount (m : Magma4) : Nat :=
  sum4 (fun a => sum4 (fun b => sum4 (fun c => if Nat.beq (m (m a b) c) (m a (m b c)) then 1 else 0)))

def assocViolationCount (m : Magma4) : Nat :=
  64 - assocTriangleMatchCount m

theorem z4_all_pairwise_degrees_eq_4 : allPairwiseDegreesEq4 z4Magma = true := rfl
theorem nonAssoc_all_pairwise_degrees_eq_4 : allPairwiseDegreesEq4 nonAssocQuasigroup4 = true := rfl

theorem z4_vs_nonAssoc_identical_self_match_histogram :
    selfMatchHistogram z4Magma = selfMatchHistogram nonAssocQuasigroup4 := rfl

theorem z4_assoc_triangle_count : assocTriangleMatchCount z4Magma = 64 := rfl
theorem v4_assoc_triangle_count : assocTriangleMatchCount v4Magma = 64 := rfl
theorem nonAssoc_assoc_triangle_count : assocTriangleMatchCount nonAssocQuasigroup4 = 32 := rfl
theorem nonAssoc_violation_count : assocViolationCount nonAssocQuasigroup4 = 32 := rfl

theorem triangle_lift_separates_z4_nonAssoc :
    assocTriangleMatchCount z4Magma ≠ assocTriangleMatchCount nonAssocQuasigroup4 := by
  intro h
  have h1 : (64 : Nat) = 32 := h
  have h2 : (32 : Nat) = 0 := nat_add_left_cancel_af (k := 32) h1
  exact Nat.noConfusion h2

theorem triangle_lift_separation_gap_32 :
    assocTriangleMatchCount z4Magma - assocTriangleMatchCount nonAssocQuasigroup4 = 32 := rfl

/-- Symbol bijection conjugation of an order-4 magma by permutation p with inverse pinv. -/
def conjMagma (m : Magma4) (p pinv : Nat → Nat) : Magma4 :=
  fun a b => p (m (pinv a) (pinv b))

theorem conj_preserves_comm (m : Magma4) (p pinv : Nat → Nat)
    (hcomm : ∀ a b, m a b = m b a) :
    ∀ a b, conjMagma m p pinv a b = conjMagma m p pinv b a := by
  intro a b
  unfold conjMagma
  rw [hcomm (pinv a) (pinv b)]

theorem conj_preserves_assoc (m : Magma4) (p pinv : Nat → Nat)
    (hinv : ∀ x, pinv (p x) = x)
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c)) :
    ∀ a b c, conjMagma m p pinv (conjMagma m p pinv a b) c =
             conjMagma m p pinv a (conjMagma m p pinv b c) := by
  intro a b c
  unfold conjMagma
  rw [hinv, hinv, hassoc]

theorem conj_preserves_nonassoc (m : Magma4) (p pinv : Nat → Nat)
    (hleft : ∀ x, pinv (p x) = x)
    (a b c : Nat) (hneq : m (m a b) c ≠ m a (m b c)) :
    conjMagma m p pinv (conjMagma m p pinv (p a) (p b)) (p c) ≠
    conjMagma m p pinv (p a) (conjMagma m p pinv (p b) (p c)) := by
  intro heq
  unfold conjMagma at heq
  rw [hleft a, hleft b, hleft c, hleft (m a b), hleft (m b c)] at heq
  have h1 : pinv (p (m (m a b) c)) = pinv (p (m a (m b c))) := congrArg pinv heq
  rw [hleft, hleft] at h1
  exact hneq h1

end CaelisCayleyTriangle
"""

lean_dir = Path.home() / "Projects/expedition/studies/caelis-v1/lean"
full_text = header + "\n" + "\n".join(core_lines) + "\n" + body.lstrip("\n")
(lean_dir / "CaelisCayleyTriangle.lean").write_text(full_text, encoding="utf-8")

thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", full_text, re.MULTILINE)
va_lines = ["import CaelisCayleyTriangle", ""] + [f"#print axioms CaelisCayleyTriangle.{t}" for t in thms]
(lean_dir / "VerifyAxioms.lean").write_text("\n".join(va_lines) + "\n", encoding="utf-8")
print(f"Wrote CaelisCayleyTriangle.lean ({len(full_text.splitlines())} lines, {len(thms)} theorems)")
