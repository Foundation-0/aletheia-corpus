/- Reading edition
Constructs the formal Taylor power-series ring homomorphism for a derivation, develops
local power-series expansion rules for parameters and kernels, and combines off-diagonal
and diagonal cases to compute coefficients of regular kernel parts.
-/

module
public import P.Arithmetic.K.KernelExpansionsAndFiltrationReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open ArithmeticResults.Curves2 Finset PowerSeries

namespace RegularKernelPartExpansion

section Leibniz
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)

theorem iterate_sum {α : Type} (s : Finset α) (g : α → R) (n : ℕ) :
    (⇑D)^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, (⇑D)^[n] (g a) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem iterate_leibniz (n : ℕ) (a b : R) :
    (⇑D)^[n] (a * b) = ∑ indexPair8 ∈ antidiagonal n, n.choose indexPair8.1 • ((⇑D)^[indexPair8.1] a * (⇑D)^[indexPair8.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun indexPair8 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end Leibniz

section Taylor
variable {k R : Type} [CommRing k] [Field R] [CharZero R] [Algebra k R] (D : Derivation k R R)

def taylorSeries (f : R) : PowerSeries R := PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f

theorem coeff_taylor_series2 (f : R) (n : ℕ) : coeff n (taylorSeries D f) = ((n.factorial : ℚ)⁻¹) • (⇑D)^[n] f :=
  coeff_mk _ _

theorem taylor_series_of_deriv_eq_zero {c : R} (hc : D c = 0) : taylorSeries D c = C c := by
  ext (_ | n)
  · simp [coeff_taylor_series2]
  · simp [coeff_taylor_series2, Function.iterate_succ_apply, hc]

theorem taylor_series_add2 (f g : R) : taylorSeries D (f + g) = taylorSeries D f + taylorSeries D g := by
  ext n
  simp [coeff_taylor_series2, iterate_map_add, smul_add]

theorem taylor_series_mul2 (f g : R) : taylorSeries D (f * g) = taylorSeries D f * taylorSeries D g := by
  ext n
  rw [coeff_mul, coeff_taylor_series2, iterate_leibniz, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  have h : ((i + j).choose j : R) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose j : R) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  simp only [coeff_taylor_series2, Rat.smul_def, nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  rw [Nat.choose_symm_add, ← h]
  field_simp

def taylorRingHom : R →+* PowerSeries R where
  toFun := taylorSeries D
  map_one' := taylor_series_of_deriv_eq_zero D D.map_one_eq_zero
  map_mul' := taylor_series_mul2 D
  map_zero' := (taylor_series_of_deriv_eq_zero D (map_zero D)).trans (map_zero C)
  map_add' := taylor_series_add2 D

end Taylor

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)}

theorem iterate_pd_x (p : 𝓑.Index2 ⊕ ι) (f : K) (n : ℕ) :
    (⇑(P.pd p))^[n] (P.x p f) = P.x p ((⇑𝓑.D)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, P.pdOnVars, ↓reduceIte]

theorem pd_x_eq_zero_of_ne {p q : 𝓑.Index2 ⊕ ι} (h : p ≠ q) (f : K) : P.pd p (P.x q f) = 0 := by
  simp [P.pdOnVars, h]

theorem taylor_series_pd_x_eq_mk (p : 𝓑.Index2 ⊕ ι) (f : K) : taylorSeries (P.pd p) (P.x p f) = PowerSeries.mk (copyTaylorCoeff P p f) := by
  ext n
  rw [coeff_taylor_series2, coeff_mk, copyTaylorCoeff, iterate_pd_x]

theorem mk_taylor_coeff_t_eq_X_add_C (p : 𝓑.Index2 ⊕ ι) : PowerSeries.mk (copyTaylorCoeff P p 𝓑.t) = X + C (P.x p 𝓑.t) := by
  ext (_ | _ | n)
  · simp [copyTaylorCoeff]
  · simp [copyTaylorCoeff, 𝓑.hTrans4]
  · simp [copyTaylorCoeff, Function.iterate_succ_apply, 𝓑.hTrans4, coeff_X]

theorem sum_dual_mul_basis_eq_one [CharZero k] (𝓑 : IntegralBasisData k K) : ∑ l, 𝓑.dual l * 𝓑.ω l = 1 := by
  classical
  open IntermediateField in
  have : CharZero k⟮𝓑.t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮𝓑.t⟯).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have hReprTrace : ∀ (v : K) l, 𝓑.ω.repr v l = Algebra.trace k⟮𝓑.t⟯ K (v * 𝓑.dual l) := by
    intro v l
    conv_rhs => rw [← 𝓑.ω.sum_repr v]
    simp only [sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, 𝓑.deltaBound, smul_eq_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have hTraceDual : ∀ y : K, Algebra.trace k⟮𝓑.t⟯ K (y * ∑ l, 𝓑.dual l * 𝓑.ω l) = Algebra.trace k⟮𝓑.t⟯ K y := by
    intro y
    rw [Algebra.trace_eq_matrix_trace 𝓑.ω y, Matrix.trace]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hReprTrace, mul_sum, map_sum]
    exact sum_congr rfl fun l _ => by ring_nf
  by_contra hNonzero
  have h0 := hTraceDual (∑ l, 𝓑.dual l * 𝓑.ω l - 1)⁻¹
  rw [← sub_eq_zero, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 hNonzero), ← map_one (algebraMap k⟮𝓑.t⟯ K),
    Algebra.trace_algebraMap, Module.finrank_eq_card_basis 𝓑.ω, nsmul_eq_mul, mul_one] at h0
  exact (Nat.cast_ne_zero.2 (Fintype.card_ne_zero)) h0

end Points

section Series
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P}

def HasExpansion (𝒪 : KernelLocalData Y) (p : 𝓑.Index2 ⊕ ι) (f : Y.E) (F : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt p), 𝒪.tensorEval p ⟨f, h⟩ = F

variable {𝒪 : KernelLocalData Y} {p : 𝓑.Index2 ⊕ ι} {f g : Y.E} {F G : PowerSeries P.L}

theorem HasExpansion.coeff_eq3 (h : HasExpansion 𝒪 p f F) (n : ℕ) : 𝒪.coeff p n f = coeff n F := by
  obtain ⟨hf, rfl⟩ := h
  simp [KernelLocalData.coeff, hf]

theorem HasExpansion.unique2 (hF : HasExpansion 𝒪 p f F) (hG : HasExpansion 𝒪 p f G) : F = G := by
  obtain ⟨_, rfl⟩ := hF
  obtain ⟨_, rfl⟩ := hG
  rfl

theorem HasExpansion.add (hf : HasExpansion 𝒪 p f F) (hg : HasExpansion 𝒪 p g G) : HasExpansion 𝒪 p (f + g) (F + G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨add_mem hf hg, map_add (𝒪.tensorEval p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem HasExpansion.sub2 (hf : HasExpansion 𝒪 p f F) (hg : HasExpansion 𝒪 p g G) : HasExpansion 𝒪 p (f - g) (F - G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨sub_mem hf hg, map_sub (𝒪.tensorEval p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem HasExpansion.mul (hf : HasExpansion 𝒪 p f F) (hg : HasExpansion 𝒪 p g G) : HasExpansion 𝒪 p (f * g) (F * G) := by
  obtain ⟨hf, rfl⟩ := hf
  obtain ⟨hg, rfl⟩ := hg
  exact ⟨mul_mem hf hg, map_mul (𝒪.tensorEval p) ⟨f, hf⟩ ⟨g, hg⟩⟩

theorem HasExpansion.smul (c : P.L) (hf : HasExpansion 𝒪 p f F) : HasExpansion 𝒪 p (c • f) (c • F) := by
  obtain ⟨hf, rfl⟩ := hf
  exact ⟨Subalgebra.smul_mem _ hf c, map_smul (𝒪.tensorEval p) c ⟨f, hf⟩⟩

theorem has_expansion_one : HasExpansion 𝒪 p 1 1 := ⟨one_mem _, map_one _⟩

theorem has_expansion_algebraMap (c : P.L) : HasExpansion 𝒪 p (algebraMap P.L Y.E c) (C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, ((𝒪.tensorEval p).commutes c).trans (by simp)⟩

theorem HasExpansion.pow (hf : HasExpansion 𝒪 p f F) (N : ℕ) : HasExpansion 𝒪 p (f ^ N) (F ^ N) := by
  induction N with
  | zero => simpa using (has_expansion_one : HasExpansion 𝒪 p 1 1)
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem HasExpansion.sum2 {α : Type} (s : Finset α) {f : α → Y.E} {F : α → PowerSeries P.L}
    (h : ∀ a ∈ s, HasExpansion 𝒪 p (f a) (F a)) : HasExpansion 𝒪 p (∑ a ∈ s, f a) (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨zero_mem _, map_zero _⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

variable (𝒪 p)

theorem has_expansion_local_param : HasExpansion 𝒪 p (Y.chartDisplacement p) X := ⟨𝒪.paramValue_mem_coord_subalgebra p, 𝒪.tensorEval_param_eq_X p⟩

theorem has_expansion_basis_elem (l : Fin (𝓑.m + 1)) :
    HasExpansion 𝒪 p (Y.y (𝓑.ω l)) (PowerSeries.mk (copyTaylorCoeff P p (𝓑.ω l))) :=
  ⟨𝒪.hOmegaMem17 p l, by ext n; rw [𝒪.coeff_tensorEval, coeff_mk, copyTaylorCoeff]⟩

theorem has_expansion_shifted_param (q : 𝓑.Index2 ⊕ ι) :
    HasExpansion 𝒪 p (Y.chartDisplacement q) (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) := by
  have : Y.chartDisplacement q = Y.chartDisplacement p + algebraMap P.L Y.E (P.x p 𝓑.t - P.x q 𝓑.t) := by
    simp only [IndependentDifferentialExtension.chartDisplacement, map_sub]
    ring
  rw [this]
  exact (has_expansion_local_param 𝒪 p).add (has_expansion_algebraMap _)

theorem exists_has_expansion_inv_param {q : 𝓑.Index2 ⊕ ι} (h : p ≠ q) :
    ∃ G, HasExpansion 𝒪 p (Y.chartDisplacement q)⁻¹ G ∧ G * (X + C (P.x p 𝓑.t - P.x q 𝓑.t)) = 1 := by
  have hG : HasExpansion 𝒪 p (Y.chartDisplacement q)⁻¹ _ := ⟨𝒪.inv_mem p q h, rfl⟩
  refine ⟨_, hG, ?_⟩
  have h1 := hG.mul (has_expansion_shifted_param 𝒪 p q)
  rw [inv_mul_cancel₀ (𝒪.paramValue_ne_zero q)] at h1
  exact h1.unique2 has_expansion_one

variable {𝒪 p}

theorem HasExpansion.div_param (h : HasExpansion 𝒪 p f (X * G)) : HasExpansion 𝒪 p (f / Y.chartDisplacement p) G := by
  obtain ⟨hf, hfG⟩ := h
  have hmem := 𝒪.div_mem p ⟨f, hf⟩ (by rw [hfG]; simp)
  have h0 : HasExpansion 𝒪 p (f / Y.chartDisplacement p) (𝒪.tensorEval p ⟨_, hmem⟩) := ⟨hmem, rfl⟩
  have h1 := h0.mul (has_expansion_local_param 𝒪 p)
  rw [div_mul_cancel₀ _ (𝒪.paramValue_ne_zero p)] at h1
  refine ⟨hmem, mul_right_cancel₀ (X_ne_zero (R := P.L)) ?_⟩
  rw [(h1.unique2 ⟨hf, hfG⟩), mul_comm]

theorem HasExpansion.div_param_pow : ∀ (N : ℕ) {G : PowerSeries P.L}, HasExpansion 𝒪 p f (X ^ N * G) →
    HasExpansion 𝒪 p (f / Y.chartDisplacement p ^ N) G
  | 0, _, h => by simpa using h
  | N + 1, G, h => by
    have := (HasExpansion.div_param_pow N (G := X * G) (by rwa [← mul_assoc, ← pow_succ])).div_param
    rwa [div_div, ← pow_succ] at this

end Series

section LocalExpansion6
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P}

theorem pd_smul_of_pd_eq_zero (j : 𝓑.Index2 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) : Y.pd j (c • g) = P.pd j c • g := by
  rw [Algebra.smul_def, Derivation.leibniz, hg, smul_zero, zero_add, Y.pd_algebraMap, smul_eq_mul, Algebra.smul_def,
    mul_comm]

theorem iterate_pd_smul_of_pd_eq_zero (j : 𝓑.Index2 ⊕ ι) (c : P.L) {g : Y.E} (hg : Y.pd j g = 0) (n : ℕ) :
    (⇑(Y.pd j))^[n] (c • g) = ((⇑(P.pd j))^[n] c) • g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pd_smul_of_pd_eq_zero j _ hg, Function.iterate_succ_apply']

theorem pd_local_param (j p : 𝓑.Index2 ⊕ ι) : Y.pd j (Y.chartDisplacement p) = -algebraMap P.L Y.E (P.pd j (P.x p 𝓑.t)) := by
  rw [IndependentDifferentialExtension.chartDisplacement, map_sub, Y.hPdYZero, Y.pd_algebraMap, zero_sub]

theorem iterate_pd_inv_param2 {j p : 𝓑.Index2 ⊕ ι} (h : Y.pd j (Y.chartDisplacement p) = -1) (s : ℕ) :
    (⇑(Y.pd j))^[s] (Y.chartDisplacement p)⁻¹ = s.factorial • (Y.chartDisplacement p)⁻¹ ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv, h]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem pd_inr_kernel_inl_eq_zero (l : ι) (q : 𝓑.Index2) : Y.pd (.inr l) (Y.kernel (.inl q)) = 0 := by
  have hNonzero : (Sum.inr l : 𝓑.Index2 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  rw [IndependentDifferentialExtension.kernel, Derivation.leibniz_div, map_sum, pd_local_param, pd_x_eq_zero_of_ne hNonzero]
  simp [pd_smul_of_pd_eq_zero _ _ (Y.hPdYZero _ _), pd_x_eq_zero_of_ne hNonzero]

theorem coeff_eq_sum2 (l : ι) (n : ℕ) : Y.normalizedKernelTaylorCoeff l n = ∑ l', ∑ r ∈ range (n + 1), copyTaylorCoeff P (.inr l) (𝓑.dual l') r •
    (Y.y (𝓑.ω l') * (Y.chartDisplacement (.inr l))⁻¹ ^ (n - r + 1)) - ∑ j, kernelCorrectionTaylorCoeff P l n j • Y.kernel (.inl j) := by
  have hD : Y.pd (.inr l) (Y.chartDisplacement (.inr l)) = -1 := by
    rw [pd_local_param, P.pdOnVars]
    simp [𝓑.hTrans4]
  have hA : ∀ r, (⇑(Y.pd (.inr l)))^[r] (∑ l', P.x (.inr l) (𝓑.dual l') • Y.y (𝓑.ω l')) =
      ∑ l', P.x (.inr l) ((⇑𝓑.D)^[r] (𝓑.dual l')) • Y.y (𝓑.ω l') := fun r => by
    rw [iterate_sum]
    exact sum_congr rfl fun l' _ => by rw [iterate_pd_smul_of_pd_eq_zero _ _ (Y.hPdYZero _ _), iterate_pd_x]
  rw [IndependentDifferentialExtension.normalizedKernelTaylorCoeff, iterate_map_sub, iterate_sum, IndependentDifferentialExtension.kernel, div_eq_mul_inv, iterate_leibniz,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sub]
  simp only [hA, iterate_pd_inv_param2 hD, iterate_pd_smul_of_pd_eq_zero _ _ (pd_inr_kernel_inl_eq_zero l _)]
  congr 1
  · simp only [sum_mul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
    have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h : (n.choose r : Y.E) * r.factorial * (n - r).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
    have h1 : (r.factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((n - r).factorial : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : (n.choose r : Y.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hr).ne'
    simp only [copyTaylorCoeff, Algebra.smul_def, map_mul, map_inv₀, map_natCast, eq_natCast]
    rw [← h]
    field_simp
  · rw [smul_sum]
    exact sum_congr rfl fun j _ => by rw [kernelCorrectionTaylorCoeff, smul_assoc]

end LocalExpansion6

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P}

theorem pow_inv_linear_series_eq_mk {δ : P.L} {G : PowerSeries P.L} (hG : G * (X + C δ) = 1) (N : ℕ) :
    G ^ (N + 1) = PowerSeries.mk (inversePowerTaylorCoeff P δ (N + 1)) := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    have := congrArg constantCoeff hG
    simp at this
  have h0 := congrArg (rescale (-δ⁻¹)) (mk_add_choose_mul_one_sub_pow_eq_one (S := P.L) (d := N))
  rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h0
  have hH : PowerSeries.mk (inversePowerTaylorCoeff P δ (N + 1)) =
      C (δ⁻¹ ^ (N + 1)) * rescale (-δ⁻¹) (PowerSeries.mk fun b => ((N + b).choose N : P.L)) := by
    ext b
    rw [coeff_mk, coeff_C_mul, coeff_rescale, coeff_mk, inversePowerTaylorCoeff, Nat.choose_symm_add,
      show N + 1 + b - 1 = N + b by omega]
    ring
  have hX : (X + C δ) ^ (N + 1) = C (δ ^ (N + 1)) * (1 - C (-δ⁻¹) * X) ^ (N + 1) := by
    rw [map_pow, ← mul_pow, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hδ, map_neg,
      map_one]
    ring
  have hInvSeries : PowerSeries.mk (inversePowerTaylorCoeff P δ (N + 1)) * (X + C δ) ^ (N + 1) = 1 := by
    rw [hH, hX, mul_mul_mul_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, map_one, one_mul, h0]
  calc G ^ (N + 1) = G ^ (N + 1) * (PowerSeries.mk (inversePowerTaylorCoeff P δ (N + 1)) * (X + C δ) ^ (N + 1)) := by
        rw [hInvSeries, mul_one]
    _ = PowerSeries.mk (inversePowerTaylorCoeff P δ (N + 1)) * (G * (X + C δ)) ^ (N + 1) := by rw [mul_pow]; ring
    _ = PowerSeries.mk (inversePowerTaylorCoeff P δ (N + 1)) := by rw [hG, one_pow, mul_one]

theorem has_expansion_kernel_inl (𝒪 : KernelLocalData Y) (i : ι) (q : 𝓑.Index2) :
    HasExpansion 𝒪 (.inr i) (Y.kernel (.inl q)) (taylorSeries (P.pd (.inr i)) (dualBasisKernel P i q)) := by
  have hNonzero : (Sum.inr i : 𝓑.Index2 ⊕ ι) ≠ .inl q := Sum.inr_ne_inl
  obtain ⟨G, hG, hGX⟩ := exists_has_expansion_inv_param 𝒪 (.inr i) hNonzero
  have hδ : P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t ≠ 0 := by
    intro h
    have := congrArg constantCoeff hGX
    simp [h] at this
  have hk := (HasExpansion.sum2 univ fun l _ =>
    (has_expansion_basis_elem 𝒪 (.inr i) l).smul (P.x (.inl q) (𝓑.dual l))).mul hG
  rw [← div_eq_mul_inv, ← IndependentDifferentialExtension.kernel] at hk
  convert hk using 1
  have hc : ∀ f, taylorSeries (P.pd (.inr i)) (P.x (.inl q) f) = C (P.x (.inl q) f) :=
    fun f => taylor_series_of_deriv_eq_zero _ (pd_x_eq_zero_of_ne hNonzero f)
  have hPdMul : taylorSeries (P.pd (.inr i)) (dualBasisKernel P i q) * (X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) =
      ∑ l, P.x (.inl q) (𝓑.dual l) • PowerSeries.mk (copyTaylorCoeff P (.inr i) (𝓑.ω l)) := by
    have e1 := map_mul (taylorRingHom (P.pd (.inr i))) (dualBasisKernel P i q) (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)
    rw [dualBasisKernel, div_mul_cancel₀ _ hδ, map_sum, map_sub] at e1
    simp only [map_mul] at e1
    change _ = taylorSeries _ _ * (taylorSeries _ _ - taylorSeries _ _) at e1
    rw [hc, taylor_series_pd_x_eq_mk, mk_taylor_coeff_t_eq_X_add_C] at e1
    rw [← dualBasisKernel] at e1
    rw [map_sub, ← add_sub_assoc, ← e1]
    refine sum_congr rfl fun l _ => ?_
    change taylorSeries _ _ * taylorSeries _ _ = _
    rw [hc, taylor_series_pd_x_eq_mk, smul_eq_C_mul]
  calc taylorSeries (P.pd (.inr i)) (dualBasisKernel P i q)
      = taylorSeries (P.pd (.inr i)) (dualBasisKernel P i q) * ((X + C (P.x (.inr i) 𝓑.t - P.x (.inl q) 𝓑.t)) * G) := by
        rw [mul_comm _ G, hGX, mul_one]
    _ = _ := by rw [← mul_assoc, hPdMul]

end Expansion

section LocalCharts3
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type}
  [DecidableEq ι] {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P}

theorem coeff_regular_kernel_part_ne (𝒪 : KernelLocalData Y) {l i : ι} (hli : l ≠ i) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.regularKernelPart l n i) = regularKernelCoeff P l n i j := by
  have hNonzero : (Sum.inr i : 𝓑.Index2 ⊕ ι) ≠ .inr l := fun h => hli (Sum.inr_injective h).symm
  obtain ⟨G, hG, hGX⟩ := exists_has_expansion_inv_param 𝒪 (.inr i) hNonzero
  have hs := (HasExpansion.sum2 univ fun l' _ => HasExpansion.sum2 (range (n + 1)) fun r _ =>
      ((has_expansion_basis_elem 𝒪 (.inr i) l').mul (hG.pow (n - r + 1))).smul
        (copyTaylorCoeff P (.inr l) (𝓑.dual l') r)).sub2
    (HasExpansion.sum2 univ fun q _ => (has_expansion_kernel_inl 𝒪 i q).smul (kernelCorrectionTaylorCoeff P l n q))
  rw [← coeff_eq_sum2] at hs
  simp only [IndependentDifferentialExtension.regularKernelPart, hli, ↓reduceIte, sub_zero, hs.coeff_eq3, regularKernelCoeff]
  simp only [map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_taylor_series2, pow_inv_linear_series_eq_mk hGX, coeff_mul,
    coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem coeff_regular_kernel_part_self [CharZero k] (𝒪 : KernelLocalData Y) (i : ι) (n j : ℕ) :
    𝒪.coeff (.inr i) j (Y.regularKernelPart i n i) = regularKernelCoeff P i n i j := by
  have hπ : Y.chartDisplacement (.inr i) ≠ 0 := 𝒪.paramValue_ne_zero _
  set T := fun f => PowerSeries.mk (copyTaylorCoeff P (.inr i) f) with hT
  set Q := ∑ q, kernelCorrectionTaylorCoeff P i n q • (X ^ (n + 1) * taylorSeries (P.pd (.inr i)) (dualBasisKernel P i q)) with hQ
  set F := (∑ l', ∑ r ∈ range (n + 1), copyTaylorCoeff P (.inr i) (𝓑.dual l') r • (T (𝓑.ω l') * X ^ r)) - Q - 1
    with hF
  have hs : HasExpansion 𝒪 (.inr i) (Y.chartDisplacement (.inr i) ^ (n + 1) * Y.regularKernelPart i n i) F := by
    have h := ((HasExpansion.sum2 univ fun l' _ => HasExpansion.sum2 (range (n + 1)) fun r _ =>
      ((has_expansion_basis_elem 𝒪 (.inr i) l').mul ((has_expansion_local_param 𝒪 (.inr i)).pow r)).smul
        (copyTaylorCoeff P (.inr i) (𝓑.dual l') r)).sub2
      (HasExpansion.sum2 univ fun q _ => (((has_expansion_local_param 𝒪 (.inr i)).pow (n + 1)).mul
        (has_expansion_kernel_inl 𝒪 i q)).smul (kernelCorrectionTaylorCoeff P i n q))).sub2 has_expansion_one
    convert h using 1
    simp only [IndependentDifferentialExtension.regularKernelPart, ↓reduceIte, coeff_eq_sum2, mul_sub, mul_sum, mul_smul_comm]
    congr 1
    · congr 1
      refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
      have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
      rw [show n + 1 = r + (n - r + 1) by omega, pow_add, inv_pow]
      field_simp
    · rw [← mul_pow, mul_inv_cancel₀ hπ, one_pow]
  have hDualDvd : ∀ l', X ^ (n + 1) ∣ T (𝓑.dual l') -
      ∑ r ∈ range (n + 1), C (copyTaylorCoeff P (.inr i) (𝓑.dual l') r) * X ^ r := by
    intro l'
    rw [X_pow_dvd_iff]
    intro m hm
    simp [hT, mem_range.2 hm]
  have hDualSum : ∑ l', T (𝓑.dual l') * T (𝓑.ω l') = 1 := by
    have e := congrArg (taylorRingHom (P.pd (.inr i)) ∘ P.x (.inr i)) (sum_dual_mul_basis_eq_one 𝓑)
    simp only [Function.comp_apply, map_sum, map_mul, map_one] at e
    rw [← e]
    exact sum_congr rfl fun l' _ => by simp only [hT]; rw [← taylor_series_pd_x_eq_mk, ← taylor_series_pd_x_eq_mk]; rfl
  have hdvd : X ^ (n + 1) ∣ F := by
    have e : F = ∑ l', (∑ r ∈ range (n + 1), C (copyTaylorCoeff P (.inr i) (𝓑.dual l') r) * X ^ r -
        T (𝓑.dual l')) * T (𝓑.ω l') - Q := by
      simp only [hF, sub_mul, sum_sub_distrib, hDualSum, sum_mul]
      rw [sub_right_comm]
      congr 2
      exact sum_congr rfl fun l' _ => sum_congr rfl fun r _ => by rw [smul_eq_C_mul]; ring
    rw [e]
    refine dvd_sub (dvd_sum fun l' _ => dvd_mul_of_dvd_left ?_ _) (dvd_sum fun q _ => ?_)
    · rw [← dvd_neg, neg_sub]
      exact hDualDvd l'
    · rw [smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨F', hF'⟩ := hdvd
  have h := (hF' ▸ hs).div_param_pow (n + 1)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hπ)] at h
  rw [h.coeff_eq3, ← coeff_X_pow_mul F' (n + 1) j, ← hF', hF, hQ, regularKernelCoeff]
  simp only [↓reduceIte, map_sub, map_sum, coeff_smul, smul_eq_mul, coeff_X_pow_mul, coeff_taylor_series2, coeff_one,
    hT, coeff_mul_X_pow', coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
  congr 1
  refine sum_congr rfl fun l' _ => sum_congr rfl fun r hr => ?_
  have hr : r ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have hle : r ≤ j + (n + 1) := by omega
  simp only [hle, ↓reduceIte, show j + (n + 1) - r = j + n + 1 - r by omega]

end LocalCharts3

end RegularKernelPartExpansion

open RegularKernelPartExpansion in
theorem regular_kernel_part_coeff_spec : RegularKernelPartExpansion := by
  intro k K _ _ _ _ 𝓑 ι _ P Y 𝒪 l n i j
  by_cases h : l = i
  · subst h
    exact coeff_regular_kernel_part_self 𝒪 l n j
  · exact coeff_regular_kernel_part_ne 𝒪 h n j

end ArithmeticCore.HankelDeterminantsAndCurves
