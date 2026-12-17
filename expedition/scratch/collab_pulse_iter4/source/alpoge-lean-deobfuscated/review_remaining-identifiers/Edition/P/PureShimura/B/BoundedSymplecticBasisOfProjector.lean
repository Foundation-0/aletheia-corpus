/- Reading edition
Shows that a ψ-compatible rational idempotent of rank 2g splits off hyperbolic pairs one
at a time, yielding a symplectic basis whose denominators are polynomially bounded in the
denominators of ψ, ψ⁻¹ and the projector.
-/

import Mathlib
import P.PureShimura.T.ThetaPeriodMapFrameworkStatements

set_option autoImplicit false

namespace PureShimura2.SubdataAndModularForms
open Matrix

section ProjectionReduction
variable {m : ℕ}

def clearsDenom (q : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * a = z

theorem clears_denom_of_den_dvd {q : ℕ} {a : ℚ} (h : a.den ∣ q) : clearsDenom q a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have h1 : a * (a.den : ℚ) = a.num := Rat.mul_den_eq_num a
  rw [hk]; push_cast
  calc ((a.den : ℚ) * k) * a = k * (a * a.den) := by ring
    _ = k * a.num := by rw [h1]

theorem den_dvd_of_clears_denom {q : ℕ} {a : ℚ} (hq : 0 < q) (h : clearsDenom q a) : a.den ∣ q := by
  obtain ⟨z, hz⟩ := h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have ha : a = (z : ℚ) / (q : ℚ) := by
    rw [eq_div_iff hq', mul_comm]; exact hz
  have h2 := Rat.den_dvd z (q : ℤ)
  rw [Rat.divInt_eq_div] at h2
  push_cast at h2
  rw [← ha] at h2
  exact_mod_cast h2

theorem clears_denom_add {q : ℕ} {a b : ℚ} (ha : clearsDenom q a) (hb : clearsDenom q b) : clearsDenom q (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem clears_denom_sub {q : ℕ} {a b : ℚ} (ha : clearsDenom q a) (hb : clearsDenom q b) : clearsDenom q (a - b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by push_cast; rw [mul_sub, hx, hy]⟩

theorem clears_denom_neg {q : ℕ} {a : ℚ} (ha : clearsDenom q a) : clearsDenom q (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem clears_denom_mul {p r : ℕ} {a b : ℚ} (ha : clearsDenom p a) (hb : clearsDenom r b) : clearsDenom (p * r) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

theorem clears_denom_of_dvd {p r : ℕ} {a : ℚ} (h : p ∣ r) (ha : clearsDenom p a) : clearsDenom r a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨(k : ℤ) * x, by push_cast; rw [← hx]; ring⟩

theorem clears_denom_sum {q : ℕ} (f : Fin m → ℚ) (h : ∀ i, clearsDenom q (f i)) : clearsDenom q (∑ i, f i) :=
  Finset.sum_induction f (clearsDenom q) (fun _ _ => clears_denom_add) ⟨0, by simp⟩ (fun i _ => h i)

theorem clears_denom_mulVec {p r : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hA : ∀ i j, clearsDenom p (A i j)) (hWitness : ∀ i, clearsDenom r (v i)) (i : Fin m) : clearsDenom (p * r) ((A *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact clears_denom_sum _ fun j => clears_denom_mul (hA i j) (hWitness j)

theorem clears_denom_vecMul {p r : ℕ} (v : Fin m → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hWitness : ∀ i, clearsDenom r (v i)) (hA : ∀ i j, clearsDenom p (A i j)) (j : Fin m) : clearsDenom (r * p) ((v ᵥ* A) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact clears_denom_sum _ fun i => clears_denom_mul (hWitness i) (hA i j)

def sympForm (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ℚ := u ⬝ᵥ (ψ *ᵥ v)

theorem symp_form_antisymm {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u v : Fin m → ℚ) :
    sympForm ψ u v = - sympForm ψ v u := by
  unfold sympForm
  rw [dotProduct_mulVec u, dotProduct_comm, ← mulVec_transpose, hψ, neg_mulVec, dotProduct_neg]

theorem symp_form_self_eq_zero {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u : Fin m → ℚ) : sympForm ψ u u = 0 := by
  have := symp_form_antisymm hψ u u; linarith

theorem symp_form_adjoint_of_compatible {ψ e : Matrix (Fin m) (Fin m) ℚ} (h : eᵀ * ψ = ψ * e) (u v : Fin m → ℚ) :
    sympForm ψ (e *ᵥ u) v = sympForm ψ u (e *ᵥ v) := by
  unfold sympForm
  have h1 : (e *ᵥ u) ⬝ᵥ (ψ *ᵥ v) = u ⬝ᵥ (eᵀ *ᵥ (ψ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
  rw [h1, mulVec_mulVec, h, ← mulVec_mulVec]

theorem symp_form_linear_combo_right (ψ : Matrix (Fin m) (Fin m) ℚ) (u v w : Fin m → ℚ) (a b : ℚ) :
    sympForm ψ u (a • v - b • w) = a * sympForm ψ u v - b * sympForm ψ u w := by
  simp [sympForm, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem symp_form_zero_left (ψ : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : sympForm ψ 0 v = 0 := by
  simp [sympForm]

theorem vecMul_dot_eq_symp_form (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ∑ i, (u ᵥ* ψ) i * v i = sympForm ψ u v := by
  unfold sympForm; rw [dotProduct_mulVec]; rfl

def planeProjector (ψ : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  vecMulVec y (x ᵥ* ψ) - vecMulVec x (y ᵥ* ψ)

theorem vecMulVec_mulVec2 (u w v : Fin m → ℚ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vecMul_vecMulVec (w u t : Fin m → ℚ) : w ᵥ* vecMulVec u t = (w ⬝ᵥ u) • t := by
  funext j
  simp only [Matrix.vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem plane_projector_mulVec (ψ : Matrix (Fin m) (Fin m) ℚ) (x y v : Fin m → ℚ) :
    planeProjector ψ x y *ᵥ v = sympForm ψ x v • y - sympForm ψ y v • x := by
  unfold planeProjector sympForm
  rw [sub_mulVec, vecMulVec_mulVec2, vecMulVec_mulVec2, ← dotProduct_mulVec, ← dotProduct_mulVec]

theorem matrix_ext_of_mulVec2 {A B : Matrix (Fin m) (Fin m) ℚ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem rank_lt_of_missing_vector (A B : Matrix (Fin m) (Fin m) ℚ) (hBA : ∀ v, ∃ w, B *ᵥ v = A *ᵥ w) (x : Fin m → ℚ)
    (hx : ∃ w, x = A *ᵥ w) (hxB : ∀ w, x ≠ B *ᵥ w) : B.rank < A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, x, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    obtain ⟨w, hw⟩ := hBA v
    exact LinearMap.mem_range.2 ⟨w, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hw]⟩
  · obtain ⟨w, rfl⟩ := hx
    exact LinearMap.mem_range.2 ⟨w, Matrix.mulVecLin_apply _ _⟩
  · intro hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hz
    exact hxB w (by rw [← hw, Matrix.mulVecLin_apply])

theorem exists_bezout_gcd (v : Fin m → ℤ) (i0 : Fin m) (h0 : v i0 ≠ 0) :
    ∃ d : ℤ, ∃ a : Fin m → ℤ, d ≠ 0 ∧ (∀ i, d ∣ v i) ∧ ∑ i, a i * v i = d := by
  haveI := IsPrincipalIdealRing.principal (Ideal.span (Set.range v))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range v))
  have hmem : d ∈ Ideal.span (Set.range v) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have hDvdAll : ∀ i, d ∣ v i := fun i => by
    have h3 : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at h3
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨d, c, fun h => h0 ?_, hDvdAll, by simpa [smul_eq_mul] using hc⟩
  have h4 := hDvdAll i0
  rw [h] at h4
  exact zero_dvd_iff.1 h4

theorem exists_hyperbolic_pair_split (ψ : Matrix (Fin m) (Fin m) ℚ) (psiDenom psiInvDenom : ℕ) (hψ : ψᵀ = -ψ) (hd : ψ.det ≠ 0)
    (h1 : ∀ i j, clearsDenom psiDenom (ψ i j)) (h2 : ∀ i j, clearsDenom psiInvDenom (ψ⁻¹ i j))
    (e : Matrix (Fin m) (Fin m) ℚ) (expMap : ℕ) (hEDenomPos : 0 < expMap) (hIdem8 : e * e = e) (heψ : eᵀ * ψ = ψ * e)
    (he : ∀ i j, clearsDenom expMap (e i j)) (he0 : e ≠ 0) :
    ∃ x y : Fin m → ℚ, (∀ i, clearsDenom 1 (x i)) ∧ (∀ i, clearsDenom (expMap * psiInvDenom) (y i)) ∧ sympForm ψ x y = 1 ∧
      e *ᵥ x = x ∧ e *ᵥ y = y ∧
      (e - planeProjector ψ x y) * (e - planeProjector ψ x y) = e - planeProjector ψ x y ∧
      (e - planeProjector ψ x y)ᵀ * ψ = ψ * (e - planeProjector ψ x y) ∧
      (∀ i j, clearsDenom (expMap * psiDenom * psiInvDenom) ((e - planeProjector ψ x y) i j)) ∧
      (e - planeProjector ψ x y).rank < e.rank ∧ (e - planeProjector ψ x y) *ᵥ x = 0 ∧ (e - planeProjector ψ x y) *ᵥ y = 0 ∧
      e * (e - planeProjector ψ x y) = e - planeProjector ψ x y := by
  classical
  obtain ⟨i0, colIndex, hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (Matrix.ext fun i j => by simpa using hc i j)
  choose nn hnn using fun i => he i colIndex
  have hq : (expMap : ℚ) ≠ 0 := by positivity
  have hSelectedNeZero : nn i0 ≠ 0 := by
    intro h
    have h5 := hnn i0
    rw [h] at h5
    push_cast at h5
    exact hij ((mul_eq_zero.1 h5).resolve_left hq)
  obtain ⟨d, a, hDNeZero, hDvdAll, hsum⟩ := exists_bezout_gcd nn i0 hSelectedNeZero
  have hRatDNeZero : (d : ℚ) ≠ 0 := by exact_mod_cast hDNeZero
  obtain ⟨x, hxd⟩ : ∃ x : Fin m → ℚ, ∀ i, x i = ((nn i / d : ℤ) : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin m → ℚ, ∀ i, a' i = (a i : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨y, hYEq⟩ : ∃ y : Fin m → ℚ, y = e *ᵥ (ψ⁻¹ *ᵥ a') := ⟨_, rfl⟩
  have hxc : ∀ i, x i = (expMap : ℚ) / d * e i colIndex := by
    intro i; rw [hxd, Int.cast_div (hDvdAll i) hRatDNeZero, ← hnn]; ring
  have hcol : ∀ i, ∑ k, e i k * e k colIndex = e i colIndex := fun i => by
    have hSqEntryEq := congrFun (congrFun hIdem8 i) colIndex
    rwa [Matrix.mul_apply] at hSqEntryEq
  have hex : e *ᵥ x = x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hxc]
    rw [← hcol i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hBezoutQuotient : (∑ i, nn i / d * a i) = 1 := by
    have h3 : (∑ i, nn i / d * a i) * d = ∑ i, a i * nn i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (a i), mul_right_comm, Int.ediv_mul_cancel (hDvdAll i)]
    exact mul_right_cancel₀ hDNeZero (by rw [h3, hsum, one_mul])
  have hxa : x ⬝ᵥ a' = 1 := by
    have e1 : ((∑ i, nn i / d * a i : ℤ) : ℚ) = 1 := by rw [hBezoutQuotient]; simp
    rw [← e1]; push_cast
    simp only [dotProduct, hxd, ha']
  have hxIntegral3 : ∀ i, clearsDenom 1 (x i) := fun i => ⟨nn i / d, by rw [hxd]; simp⟩
  have hIntegralCoords : ∀ i, clearsDenom 1 (a' i) := fun i => ⟨a i, by rw [ha']; simp⟩
  have hyDenom : ∀ i, clearsDenom (expMap * psiInvDenom) (y i) := fun i => by
    have h7 := clears_denom_mulVec e _ he (clears_denom_mulVec ψ⁻¹ a' h2 hIntegralCoords) i
    rw [mul_one] at h7
    rw [hYEq]; exact h7
  have hDetPsiUnit : IsUnit ψ.det := isUnit_iff_ne_zero.2 hd
  have hPsiMulInv : ψ * ψ⁻¹ = 1 := Matrix.mul_nonsing_inv ψ hDetPsiUnit
  have heIdemVec : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [mulVec_mulVec, hIdem8]
  have hEFixY : e *ᵥ y = y := by rw [hYEq, heIdemVec]
  have hxy : sympForm ψ x y = 1 := by
    rw [hYEq, ← symp_form_adjoint_of_compatible heψ, hex]
    unfold sympForm
    rw [mulVec_mulVec, hPsiMulInv, one_mulVec, hxa]
  have hyx : sympForm ψ y x = -1 := by rw [symp_form_antisymm hψ, hxy]
  have hxx : sympForm ψ x x = 0 := symp_form_self_eq_zero hψ x
  have hyIsotropic : sympForm ψ y y = 0 := symp_form_self_eq_zero hψ y
  obtain ⟨P, hP⟩ : ∃ P, P = planeProjector ψ x y := ⟨_, rfl⟩
  have hPMulVec : ∀ v, P *ᵥ v = sympForm ψ x v • y - sympForm ψ y v • x := fun v => by rw [hP, plane_projector_mulVec]
  have hPx : P *ᵥ x = x := by rw [hPMulVec, hxx, hyx]; simp
  have hPFixesY : P *ᵥ y = y := by rw [hPMulVec, hxy, hyIsotropic]; simp
  have heFixP : ∀ v, e *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [hPMulVec, mulVec_sub, mulVec_smul, mulVec_smul, hex, hEFixY]
  have hPAbsorbsE : ∀ v, P *ᵥ (e *ᵥ v) = P *ᵥ v := fun v => by
    rw [hPMulVec, hPMulVec, ← symp_form_adjoint_of_compatible heψ x v, ← symp_form_adjoint_of_compatible heψ y v, hex, hEFixY]
  have hPIdemVec : ∀ v, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [hPMulVec v, hPMulVec, symp_form_linear_combo_right, symp_form_linear_combo_right, hxy, hxx, hyIsotropic, hyx]
    simp
  have hSubIdem : (e - P) * (e - P) = e - P := matrix_ext_of_mulVec2 fun v => by
    rw [← mulVec_mulVec]
    simp only [sub_mulVec, mulVec_sub, heIdemVec, heFixP, hPAbsorbsE, hPIdemVec]
    abel
  have hVecMulPsi : ∀ u : Fin m → ℚ, u ᵥ* ψ = -(ψ *ᵥ u) := fun u => by
    rw [← mulVec_transpose, hψ, neg_mulVec]
  have hPSelfAdjoint : Pᵀ * ψ = ψ * P := matrix_ext_of_mulVec2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, hPMulVec v, hP]
    unfold planeProjector
    rw [vecMul_sub, vecMul_vecMulVec, vecMul_vecMulVec, hVecMulPsi, hVecMulPsi, mulVec_sub, mulVec_smul, mulVec_smul]
    unfold sympForm
    rw [dotProduct_comm (ψ *ᵥ v) y, dotProduct_comm (ψ *ᵥ v) x]
    simp only [smul_neg, sub_neg_eq_add]
    abel
  have hSubSelfAdjoint : (e - P)ᵀ * ψ = ψ * (e - P) := by
    rw [transpose_sub, sub_mul, mul_sub, heψ, hPSelfAdjoint]
  have hSubEntryBound : ∀ i j, clearsDenom (expMap * psiDenom * psiInvDenom) ((e - P) i j) := fun i j => by
    rw [Matrix.sub_apply, hP]
    unfold planeProjector
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    refine clears_denom_sub (clears_denom_of_dvd ⟨psiDenom * psiInvDenom, by ring⟩ (he i j)) (clears_denom_sub ?_ ?_)
    · exact clears_denom_of_dvd ⟨1, by ring⟩ (clears_denom_mul (hyDenom i) (clears_denom_vecMul x ψ hxIntegral3 h1 j))
    · exact clears_denom_of_dvd ⟨1, by ring⟩ (clears_denom_mul (hxIntegral3 i) (clears_denom_vecMul y ψ hyDenom h1 j))
  have hSubKillX : (e - P) *ᵥ x = 0 := by rw [sub_mulVec, hex, hPx, sub_self]
  have hSubKillY : (e - P) *ᵥ y = 0 := by rw [sub_mulVec, hEFixY, hPFixesY, sub_self]
  have heFixSub : ∀ v, e *ᵥ ((e - P) *ᵥ v) = (e - P) *ᵥ v := fun v => by
    rw [sub_mulVec, mulVec_sub, heIdemVec, heFixP]
  have hee' : e * (e - P) = e - P := matrix_ext_of_mulVec2 fun v => by rw [← mulVec_mulVec, heFixSub]
  have hlt : (e - P).rank < e.rank := by
    refine rank_lt_of_missing_vector e (e - P) (fun v => ⟨(e - P) *ᵥ v, (heFixSub v).symm⟩) x ⟨x, hex.symm⟩ ?_
    intro w hw
    have hDiffFixesX : (e - P) *ᵥ x = x := by rw [hw, mulVec_mulVec, hSubIdem]
    rw [hSubKillX] at hDiffFixesX
    rw [← hDiffFixesX] at hxa
    simp at hxa
  subst hP
  exact ⟨x, y, hxIntegral3, hyDenom, hxy, hex, hEFixY, hSubIdem, hSubSelfAdjoint, hSubEntryBound, hlt, hSubKillX, hSubKillY, hee'⟩


theorem exists_bounded_symplectic_basis (ψ : Matrix (Fin m) (Fin m) ℚ) (psiDenom psiInvDenom : ℕ) (hPsiDenomPos : 0 < psiDenom) (hInvDenomPos : 0 < psiInvDenom) (hψ : ψᵀ = -ψ)
    (hd : ψ.det ≠ 0) (h1 : ∀ i j, clearsDenom psiDenom (ψ i j)) (h2 : ∀ i j, clearsDenom psiInvDenom (ψ⁻¹ i j)) :
    ∀ n (e : Matrix (Fin m) (Fin m) ℚ) (expMap : ℕ), 0 < expMap → e.rank ≤ n → e * e = e → eᵀ * ψ = ψ * e →
      (∀ i j, clearsDenom expMap (e i j)) →
      ∃ k, ∃ x y : Fin k → Fin m → ℚ, (∀ l i, clearsDenom 1 (x l i)) ∧
        (∀ l i, clearsDenom (expMap * (psiDenom * psiInvDenom) ^ n * psiInvDenom) (y l i)) ∧
        (∀ l l', sympForm ψ (x l) (x l') = 0) ∧ (∀ l l', sympForm ψ (y l) (y l') = 0) ∧
        (∀ l l', sympForm ψ (x l) (y l') = if l = l' then 1 else 0) ∧
        (∀ l, e *ᵥ x l = x l) ∧ (∀ l, e *ᵥ y l = y l) ∧ e = ∑ l, planeProjector ψ (x l) (y l) := by
  intro n
  induction n with
  | zero =>
    intro e expMap hEDenomPos hr hIdem8 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, hlt, -⟩ := exists_hyperbolic_pair_split ψ psiDenom psiInvDenom hψ hd h1 h2 e expMap hEDenomPos hIdem8 heψ he he0
      omega
  | succ n ih =>
    intro e expMap hEDenomPos hr hIdem8 heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    obtain ⟨x, y, hxIntegral3, hyDenom, hxy, hex, hEFixY, hSubIdem, hSubSelfAdjoint, hSubEntryBound, hlt, hSubKillX, hSubKillY, hee'⟩ :=
      exists_hyperbolic_pair_split ψ psiDenom psiInvDenom hψ hd h1 h2 e expMap hEDenomPos hIdem8 heψ he he0
    obtain ⟨k, X, Y, hXCoordNondeg, hYPos, hSqLe, hBoxLeft, hXY, heX, hEAux, hsum⟩ :=
      ih (e - planeProjector ψ x y) (expMap * psiDenom * psiInvDenom) (by positivity) (by omega) hSubIdem hSubSelfAdjoint hSubEntryBound
    have hKernelFixedOrthogonal : ∀ u v, (e - planeProjector ψ x y) *ᵥ u = 0 → (e - planeProjector ψ x y) *ᵥ v = v → sympForm ψ u v = 0 :=
      fun u v hu hWitness => by rw [← hWitness, ← symp_form_adjoint_of_compatible hSubSelfAdjoint, hu, symp_form_zero_left]
    have hKerImageOrthogonal : ∀ u v, (e - planeProjector ψ x y) *ᵥ u = 0 → (e - planeProjector ψ x y) *ᵥ v = v → sympForm ψ v u = 0 :=
      fun u v hu hWitness => by rw [symp_form_antisymm hψ, hKernelFixedOrthogonal u v hu hWitness, neg_zero]
    refine ⟨k + 1, Fin.cons x X, Fin.cons y Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hxIntegral3
      · simpa using hXCoordNondeg l
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · intro i
        simpa using clears_denom_of_dvd ⟨(psiDenom * psiInvDenom) ^ (n + 1), by ring⟩ (hyDenom i)
      · intro i
        simpa using clears_denom_of_dvd ⟨1, by ring⟩ (hYPos l i)
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using symp_form_self_eq_zero hψ x
      · simpa using hKernelFixedOrthogonal x (X l') hSubKillX (heX l')
      · simpa using hKerImageOrthogonal x (X l) hSubKillX (heX l)
      · simpa using hSqLe l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using symp_form_self_eq_zero hψ y
      · simpa using hKernelFixedOrthogonal y (Y l') hSubKillY (hEAux l')
      · simpa using hKerImageOrthogonal y (Y l) hSubKillY (hEAux l)
      · simpa using hBoxLeft l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using hxy
      · rw [if_neg (Fin.succ_ne_zero l').symm]
        simpa using hKernelFixedOrthogonal x (Y l') hSubKillX (hEAux l')
      · rw [if_neg (Fin.succ_ne_zero l)]
        simpa using hKerImageOrthogonal y (X l) hSubKillY (heX l)
      · simpa [Fin.succ_inj] using hXY l l'
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hex
      · simp only [Fin.cons_succ]
        rw [← heX l, mulVec_mulVec, hee']
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hEFixY
      · simp only [Fin.cons_succ]
        rw [← hEAux l, mulVec_mulVec, hee']
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      abel

theorem conj_form_entry_eq_symp_form {κ : Type} [Fintype κ] (ψ : Matrix (Fin m) (Fin m) ℚ) (M : Matrix (Fin m) κ ℚ) (a b : κ) :
    (Mᵀ * ψ * M) a b = sympForm ψ (fun i => M i a) (fun i => M i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sympForm, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ProjectionReduction

theorem fiber_factorization_holds : AuxiliaryPolynomialExistence4 := by
  intro m
  refine ⟨2 * m + 3, ?_⟩
  intro ψ e g B hψ hd hPolyMap hPsiBound heB hIdem8 heψ hr
  obtain ⟨psiDenom, hPsiDenomPos, hDenomBound, hPsiEntryBound⟩ := hPolyMap
  obtain ⟨psiInvDenom, hInvDenomPos, hProductAux, hQDegree⟩ := hPsiBound
  obtain ⟨expMap, hEDenomPos, hEDenomBound, hEEntryBound⟩ := heB
  have h1 : ∀ i j, clearsDenom psiDenom (ψ i j) := fun i j => clears_denom_of_den_dvd (hPsiEntryBound i j)
  have h2 : ∀ i j, clearsDenom psiInvDenom (ψ⁻¹ i j) := fun i j => clears_denom_of_den_dvd (hQDegree i j)
  have he : ∀ i j, clearsDenom expMap (e i j) := fun i j => clears_denom_of_den_dvd (hEEntryBound i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, hyIsotropic, hxy, hex, hEFixY, hsum⟩ :=
    exists_bounded_symplectic_basis ψ psiDenom psiInvDenom hPsiDenomPos hInvDenomPos hψ hd h1 h2 m e expMap hEDenomPos hrm hIdem8 heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have hSigmaMulSection : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, vecMul_dot_eq_symp_form, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [hyIsotropic]
    · rw [symp_form_antisymm hψ, neg_neg, hxy]; simp [eq_comm]
  have hSectionMulSigma : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, planeProjector, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have hPullbackPsiEqJ : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have hJBlocks : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [hJBlocks]
    ext a b
    rw [conj_form_entry_eq_symp_form]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using hyIsotropic l l'
    · rw [symp_form_antisymm hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [hSigmaMulSection, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [hSigmaMulSection, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← hSectionMulSigma]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have hRankELe : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [hSectionMulSigma]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have hDenomProductPos : 0 < expMap * (psiDenom * psiInvDenom) ^ m * psiInvDenom * psiDenom := by positivity
  have hDenomProductBound : expMap * (psiDenom * psiInvDenom) ^ m * psiInvDenom * psiDenom ≤ (B + 2) ^ (2 * m + 3) := by
    calc expMap * (psiDenom * psiInvDenom) ^ m * psiInvDenom * psiDenom ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', hSigmaMulSection, hSectionMulSigma, hPullbackPsiEqJ, ⟨_, hDenomProductPos, hDenomProductBound, fun a j => ?_⟩, ⟨_, hDenomProductPos, hDenomProductBound, fun i a => ?_⟩⟩
  · apply den_dvd_of_clears_denom hDenomProductPos
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact clears_denom_of_dvd ⟨expMap * (psiDenom * psiInvDenom) ^ m * psiInvDenom, by ring⟩ (clears_denom_vecMul (x l) ψ (hxi l) h1 j)
    · exact clears_denom_neg (clears_denom_vecMul (y l) ψ (hyi l) h1 j)
  · apply den_dvd_of_clears_denom hDenomProductPos
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact clears_denom_of_dvd ⟨psiDenom, rfl⟩ (hyi l i)
    · exact clears_denom_of_dvd (one_dvd _) (hxi l i)

end PureShimura2.SubdataAndModularForms
