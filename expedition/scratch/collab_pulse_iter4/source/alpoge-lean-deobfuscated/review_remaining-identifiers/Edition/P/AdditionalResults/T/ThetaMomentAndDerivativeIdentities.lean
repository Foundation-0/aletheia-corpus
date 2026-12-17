/- Reading edition
Establishes polynomial degree closure rules, exponential growth estimates and moment
identities, then derives higher derivative formulas for products and Gaussian
normalizations.
-/

import P.AdditionalResults.T.ThetaSeriesFrameworkStatements

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g : ℕ}

namespace Place2
variable {ν : Type} {φ : ν → Point3 g → ℂ} {b b' : ℕ} {f f' : Point3 g → ℂ}
theorem const (z : ℂ) : Place2 φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem coord3 (a : ν) : Place2 φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : Place2 φ b f) (hb : b ≤ b' := by norm_num) : Place2 φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : Place2 φ b f) (e : ∀ v ∈ LevelFunction g, f' v = f v) : Place2 φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v hWitness => (e v hWitness).trans (h2 v hWitness)⟩
theorem add (h : Place2 φ b f) (h' : Place2 φ b f') : Place2 φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v hWitness => by rw [map_add, ← h2 v hWitness, ← h4 v hWitness]⟩
theorem mul (h : Place2 φ b f) (h' : Place2 φ b' f') : Place2 φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v hWitness => by rw [map_mul, ← h2 v hWitness, ← h4 v hWitness]⟩
theorem computable_nat_mul (z : ℂ) (h : Place2 φ b f) : Place2 φ b fun v => z * f v := ((const z : Place2 φ 0 _).mul h).mono (by omega)
theorem neg2 (h : Place2 φ b f) : Place2 φ b fun v => -f v := (h.computable_nat_mul (-1)).congr fun _ _ => by ring
theorem sub2 (h : Place2 φ b f) (h' : Place2 φ b f') : Place2 φ b fun v => f v - f' v := (h.add h'.neg2).congr fun _ _ => by ring
theorem sum2 {ι : Type} (s : Finset ι) {F : ι → Point3 g → ℂ} (h : ∀ i, Place2 φ b (F i)) : Place2 φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem abelianProd {ι : Type} (s : Finset ι) {F : ι → Point3 g → ℂ} (h : ∀ i, Place2 φ b (F i)) :
    Place2 φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : Point3 g → Matrix n n ℂ} (h : ∀ i j, Place2 φ b fun v => A v i j) :
    Place2 φ (Fintype.card n * b) fun v => (A v).det :=
  (sum2 Finset.univ fun σ : Equiv.Perm n => (abelianProd Finset.univ fun i => h (σ i) i).computable_nat_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → Point3 g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : Place2 φ b f) : Place2 φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v hWitness => by
    rw [h2 v hWitness, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end Place2

namespace P
def FixesCombinedOffsets (profileMoment : ThetaAnalyticFoundations) (g : ℕ) : Subalgebra ℂ (sameValueAt g → ℂ) where
  carrier := {F | HasExpGrowthOnReals F}
  mul_mem' a b := ((profileMoment g).2.2.1 _ _ a b).2
  add_mem' a b := ((profileMoment g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (profileMoment g).1 z
section
variable (profileMoment : ThetaAnalyticFoundations)
include profileMoment
theorem exp_growth_const (z : ℂ) : HasExpGrowthOnReals fun _ : sameValueAt g => z := (profileMoment g).1 z
theorem exp_growth_one : HasExpGrowthOnReals (1 : sameValueAt g → ℂ) := (profileMoment g).1 1
theorem exp_growth_dot_product (w : sameValueAt g) : HasExpGrowthOnReals fun u => u ⬝ᵥ w := ((profileMoment g).2.1 w).1
theorem exp_growth_associated_function (w : sameValueAt g) : HasExpGrowthOnReals (expDot w) := ((profileMoment g).2.1 w).2
theorem exp_growth_coord (i : Fin g) : HasExpGrowthOnReals fun u : sameValueAt g => u i := by simpa using exp_growth_dot_product profileMoment (Pi.single i 1)
theorem exp_growth_mul {F F' : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (h' : HasExpGrowthOnReals F') : HasExpGrowthOnReals fun u => F u * F' u := (FixesCombinedOffsets profileMoment g).mul_mem h h'
theorem exp_growth_add {F F' : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (h' : HasExpGrowthOnReals F') : HasExpGrowthOnReals fun u => F u + F' u := (FixesCombinedOffsets profileMoment g).add_mem h h'
theorem exp_growth_sub {F F' : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (h' : HasExpGrowthOnReals F') : HasExpGrowthOnReals fun u => F u - F' u := (FixesCombinedOffsets profileMoment g).sub_mem h h'
theorem exp_growth_pow {F : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (k : ℕ) : HasExpGrowthOnReals fun u => F u ^ k := (FixesCombinedOffsets profileMoment g).pow_mem h k
theorem exp_growth_sum {ι : Type} (s : Finset ι) {F : ι → sameValueAt g → ℂ} (h : ∀ i, HasExpGrowthOnReals (F i)) : HasExpGrowthOnReals fun u => ∑ i ∈ s, F i u := by
  have : HasExpGrowthOnReals (∑ i ∈ s, F i) := (FixesCombinedOffsets profileMoment g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem exp_growth_inverse_column_form (M : ℕ) (v : Point3 g) (i : Fin g) : HasExpGrowthOnReals (hLt2 M v i) := exp_growth_dot_product profileMoment fun j => (firstMomentMatrix M v)⁻¹ j i
theorem mem_analytic_domain_of_mem_level_set {v : Point3 g} (h : v ∈ LevelFunction g) : v ∈ heightSubmodule g := (profileMoment g).2.2.2.1 h
theorem theta_moment_properties (M : ℕ) (c : LayeredIndex g M) : HeatEquationFunctional (InputCodeIndex M c) := ((profileMoment g).2.2.2.2.2.2.2 M c 0).1
theorem indexed_moment_properties {M : ℕ} (hM : BoxInputIndex g M) (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) : HeatEquationFunctional (thetaChar M k c) :=
  (profileMoment g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (sameValueAt g → ℂ) → Point3 g → ℂ} (hμ : HeatEquationFunctional μ) {v : Point3 g} (hWitness : v ∈ heightSubmodule g)
include hμ
omit profileMoment in
theorem HeatEquationFunctional.computable_nat_mul (z : ℂ) (F : sameValueAt g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include hWitness
omit profileMoment in
theorem HeatEquationFunctional.add' {F F' : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (h' : HasExpGrowthOnReals F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v hWitness
theorem HeatEquationFunctional.sub' {F F' : sameValueAt g → ℂ} (h : HasExpGrowthOnReals F) (h' : HasExpGrowthOnReals F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' hWitness (exp_growth_sub profileMoment h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem HeatEquationFunctional.sum2 {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → sameValueAt g → ℂ} (h : ∀ i, HasExpGrowthOnReals (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.computable_nat_mul (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' hWitness (exp_growth_mul profileMoment (exp_growth_const profileMoment _) (h a)) (exp_growth_sum profileMoment s fun i => exp_growth_mul profileMoment (exp_growth_const profileMoment _) (h i)), ih, hμ.computable_nat_mul]
end

theorem normalized_moment_matrix_symmetric (M : ℕ) (v : Point3 g) (i j : Fin g) : logHeight2 M v j i = logHeight2 M v i j := by
  have h : (mul_supported M v)ᵀ = mul_supported M v := by ext i j; simp [mul_supported, mul_comm]
  have : (logHeight2 M v)ᵀ = logHeight2 M v := by simp [logHeight2, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def LocalAlgebraicChart (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem fact_prime {G G' : ℕ → ℂ → ℂ} (h : LocalAlgebraicChart G 3) (h' : LocalAlgebraicChart G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem deriv_linear_combination {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem change_support_weight_bound {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : LocalAlgebraicChart a 4)
    (hb : LocalAlgebraicChart b 4) (hG : ∀ d, LocalAlgebraicChart (G d) 3) (hG' : ∀ d, LocalAlgebraicChart (G' d) 3) (exists_injective_family_of_distinct_fibers : b 0 0 = 1) (b2 : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have hProductFamily := fun s => deriv_linear_combination (deriv_linear_combination (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => fact_prime (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((fact_prime (hG d) (hG' d) 1 0 s (-1) t).fun_add ((fact_prime (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have hAZeroMulKEqSum : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [exists_injective_family_of_distinct_fibers] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have hFirstDeriv := deriv_linear_combination (deriv_linear_combination hAZeroMulKEqSum (A 0 (by norm_num)) fun d t => fact_prime (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((fact_prime (hG d) (hG' d) 1 0 0 1 t).fun_add ((fact_prime (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := hProductFamily s
    have h2 := hFirstDeriv s
    simp only [zero_add, one_add_one_eq_two, b2, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hSecondDeriv := deriv_linear_combination O (A 2 (by norm_num)) fun d t => fact_prime (hG d) (hG' d) 1 1 0 1 t
  have hThirdDerivAtZero := deriv_linear_combination hSecondDeriv (A 3 (by norm_num))
    (fun d t => ((fact_prime (hG d) (hG' d) 2 1 0 1 t).fun_add ((fact_prime (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using hSecondDeriv 0, hThirdDerivAtZero.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def prob (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem LocalAlgebraicChart.prob {a b : ℕ → ℂ → ℂ} (ha : LocalAlgebraicChart a 4) (hb : LocalAlgebraicChart b 4) : LocalAlgebraicChart (prob a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.prob]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.prob]; ring

def gaussianDeriv (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem LocalAlgebraicChart.gaussianDeriv (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : LocalAlgebraicChart (gaussianDeriv h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have hQuadraticDeriv := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have hCubicDeriv := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.gaussianDeriv]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gaussianDeriv]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (hQuadraticDeriv.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gaussianDeriv]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((hQuadraticDeriv.const_mul 3).fun_mul (hf 1 x))).fun_add (hCubicDeriv.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gaussianDeriv]; push_cast; ring

end P
end GrowthBounds
