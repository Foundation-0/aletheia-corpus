/- Reading edition
Combines analytic chart hypotheses with polynomial growth estimates, squared norm
identities and cancellation of logarithmic factors to derive a valuation bound.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open Metric Set

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma val_of_mem15 {s : K} (hs : s ∈ R) (φ : ComplexPoint R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [ComplexPoint.val, hs]

private lemma val_mul39 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : ComplexPoint R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_of_mem15 hs, val_of_mem15 ht, val_of_mem15 (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_pow_of_mem3 {s : K} (hs : s ∈ R) (e : ℕ) (φ : ComplexPoint R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [val_of_mem15 hs, val_of_mem15 (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  rw [val_of_mem15 R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma val_ne_zero_of_inv_mem {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (hNonzero : s ≠ 0) (φ : ComplexPoint R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := val_mul39 hs hi φ
  rw [mul_inv_cancel₀ hNonzero, val_one2, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma sq_norm_nonneg3 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma exists_norm_eval_le_pow_total_degree (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + normSq2 ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + normSq2 ξ := le_add_of_nonneg_right (sq_norm_nonneg3 ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + normSq2 ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ normSq2 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + normSq2 ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + normSq2 ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + normSq2 ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma growth_of_sq_norm_domination {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : BranchedDomain X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.IsRegularFunction (g i)) (hf : U.IsRegularAlong f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * normSq2 (fun i => g i x) ^ m) : U.IsRegularFunction f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := exists_norm_eval_le_pow_total_degree U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + normSq2 (U.p x) := fun x => le_add_of_nonneg_right (sq_norm_nonneg3 _)
  have hNormBound2 : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + normSq2 (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + normSq2 (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + normSq2 (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + normSq2 (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + normSq2 (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + normSq2 (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + normSq2 (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + normSq2 (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * normSq2 (fun i => g i x) ≤
      S * (1 + normSq2 (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show normSq2 (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + normSq2 (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hNormBound2 i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + normSq2 (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * normSq2 (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (sq_norm_nonneg3 _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * normSq2 (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + normSq2 (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (sq_norm_nonneg3 _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma sum_pow_le_card_pow_mul_sum_pow {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℕ) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma sq_norm_tensor_product {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    normSq2 (fun p : ι × κ => a p.1 * b p.2) = normSq2 a * normSq2 b := by
  simp only [normSq2, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

private lemma sq_norm_triple_tensor_product {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → ℂ) (b : κ → ℂ)
    (d : μ → ℂ) : normSq2 (fun p : ι × κ × μ => a p.1 * (b p.2.1 * d p.2.2)) = normSq2 a * (normSq2 b * normSq2 d) := by
  have h := sq_norm_tensor_product a (fun q : κ × μ => b q.1 * d q.2)
  rw [sq_norm_tensor_product b d] at h
  exact h

private lemma exp_log_weights_mul_powers {V X₀ X₁ X₄ Q : ℝ} (hV : 0 < V) (h₀ : 0 < X₀) (h₁ : 0 < X₁) (h₄ : 0 < X₄)
    (hQ : 0 < Q) (c M j e r : ℕ) :
    Real.exp ((M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄)) * (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) = V ^ M * X₁ ^ j * (1 + X₄) ^ r := by
  have hX4Pos : 0 < 1 + X₄ := by linarith
  have key : (M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄) =
        Real.log (V ^ M * X₁ ^ j * (1 + X₄) ^ r) - Real.log (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [key, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma norm_sq_pos_of_coord_inv_mem {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (hg : g i ∈ R) (hi : (g i)⁻¹ ∈ R)
    (hNonzero : g i ≠ 0) (φ : ComplexPoint R) : 0 < normSq2 (φ.evalFamily g) := by
  have h1 := Finset.single_le_sum (f := fun j => ‖φ.evalFamily g j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ h1
  have := val_ne_zero_of_inv_mem hg hi hNonzero φ
  simp only [ComplexPoint.evalFamily]
  positivity

private lemma norm_sq_eval_le_sq_norm {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (φ : ComplexPoint R) :
    ‖φ.val (g i)‖ ^ 2 ≤ normSq2 (φ.evalFamily g) :=
  Finset.single_le_sum (f := fun j => ‖φ.evalFamily g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Values

theorem valuation_bound_from_analytic_charts : ValuationBoundFromAnalyticCharts := by
  intro _ _ k K _ _ _ _ n c P A a ignoreExtra R U hMemAll hGlue hCoeffSpec _ hAdmissible hW2 hNormProd _ M j e r hex
  obtain ⟨h, ⟨hhPropOne, hhPropTwo, C, hC⟩, hNonzero⟩ := hex
  have hw : ∀ i, A.w i ∈ R := hAdmissible.1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have hRingLe : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (hAdmissible.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R := fun b i => hRingLe b ((A.chart2 b).2.mem i).1
  have hUnitMem : ∀ b, supportProduct (a b) (A.z b) ∈ R ∧ (supportProduct (a b) (A.z b))⁻¹ ∈ R := by
    intro b
    refine ⟨R.prod_mem fun i _ => hz b i, ?_⟩
    rw [supportProduct, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hAdmissible.2.2 b).2.2.2 i
  have hL : ∀ b, monomialVolumeRatio A a b ∈ R ∧ (monomialVolumeRatio A a b)⁻¹ ∈ R := by
    intro b
    have h1 := hAdmissible.2.2 b
    refine ⟨?_, ?_⟩
    · show A.volume3 b / supportProduct (a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (hUnitMem b).2
    · show (A.volume3 b / supportProduct (a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (hUnitMem b).1 h1.2.2.1
  set V : Fin A.N → K := fun b => A.σ b ^ c * monomialVolumeRatio A a b with hVDef
  have hS : ∀ b, V b ∈ R ∧ (V b)⁻¹ ∈ R ∧ V b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (hCoeffSpec b).1⟩
    show (A.σ b ^ c * monomialVolumeRatio A a b)⁻¹ ∈ R
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (hAdmissible.2.2 b).1 c) (hL b).2
  set W : Fin (P.len + 1) → K := Fin.cons 1 (P.w 4) with hCast2
  have hWMem : ∀ p, W p ∈ R := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · simp [W]
    · simpa [W] using (hW2 4 p).1
  obtain ⟨b₀, -⟩ := hGlue.1 ⊤ (fun _ => ValuationSubring.mem_top _)
  have hN : Nonempty (Fin A.N) := ⟨b₀⟩
  have hlen : Nonempty (Fin P.len) := ⟨ignoreExtra b₀ 0⟩
  have hu : ∀ φ : ComplexPoint R, normSq2 (φ.evalFamily (A.w ∘ A.o)) = 1 + normSq2 (U.p φ) := by
    intro φ
    rw [hNormProd.proj]
    simp only [normSq2, ComplexPoint.evalFamily, Fin.sum_univ_succ, Function.comp_apply, A.one, val_one2, norm_one, one_pow]
    rfl
  have hP : ∀ φ : ComplexPoint R, 0 < 1 + normSq2 (U.p φ) := fun φ =>
    add_pos_of_pos_of_nonneg one_pos (sq_norm_nonneg3 _)
  have hW : ∀ φ : ComplexPoint R, normSq2 (φ.evalFamily W) = 1 + normSq2 (φ.evalFamily (P.w 4)) := by
    intro φ
    simp only [normSq2, ComplexPoint.evalFamily, W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, val_one2, norm_one, one_pow]
  have hV : ∀ φ : ComplexPoint R, 0 < normSq2 (φ.evalFamily V) := fun φ => norm_sq_pos_of_coord_inv_mem V b₀ (hS b₀).1 (hS b₀).2.1 (hS b₀).2.2 φ
  have hpos : ∀ i (φ : ComplexPoint R), 0 < normSq2 (φ.evalFamily (P.w i)) := fun i φ =>
    norm_sq_pos_of_coord_inv_mem _ (ignoreExtra b₀ i) (hW2 i _).1 (hW2 i _).2 ((hMemAll b₀).1 i).1 φ
  obtain ⟨chartBound, hChartBoundNonneg, hChartBound⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ComplexPoint R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + normSq2 (U.p φ)) := by
    have := fun b => hNormProd.bounds2 (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP0 := (hP φ).le
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + normSq2 (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + normSq2 (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP0
  have hExpBound : ∀ φ : ComplexPoint R, Real.exp (target A P a U c M j e r φ) *
      (normSq2 (φ.evalFamily (P.w 0)) ^ j * normSq2 (φ.evalFamily (P.w 4)) ^ e * (1 + normSq2 (U.p φ)) ^ (c * M)) =
        normSq2 (φ.evalFamily V) ^ M * normSq2 (φ.evalFamily (P.w 1)) ^ j * (1 + normSq2 (φ.evalFamily (P.w 4))) ^ r := by
    intro φ
    have := exp_log_weights_mul_powers (hV φ) (hpos 0 φ) (hpos 1 φ) (hpos 4 φ) (hP φ) c M j e r
    simp only [target, weightedLogNorm, RepresentsUpperLevels.logNormSq, RepresentsUpperLevels.logOneAddNormSq, BranchedDomain.α, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have hNormBound : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 *
      (normSq2 (φ.evalFamily (P.w 0)) ^ j * normSq2 (φ.evalFamily (P.w 4)) ^ e * (1 + normSq2 (U.p φ)) ^ (c * M)) ≤
        max C 0 * (normSq2 (φ.evalFamily V) ^ M * normSq2 (φ.evalFamily (P.w 1)) ^ j * (1 + normSq2 (φ.evalFamily (P.w 4))) ^ r) := by
    intro φ hφ
    rw [← hExpBound φ, ← mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
      (pow_nonneg (hP φ).le _)
  set u : K := P.w 0 (ignoreExtra b₀ 0) ^ j * P.w 4 (ignoreExtra b₀ 4) ^ e with huEq
  have huMem : u ∈ R := R.mul_mem (R.pow_mem (hW2 0 _).1 _) (R.pow_mem (hW2 4 _).1 _)
  have huInvMem : u⁻¹ ∈ R := by
    rw [huEq, mul_inv, ← inv_pow, ← inv_pow]
    exact R.mul_mem (R.pow_mem (hW2 0 _).2 _) (R.pow_mem (hW2 4 _).2 _)
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ((hMemAll b₀).1 0).1) (pow_ne_zero _ ((hMemAll b₀).1 4).1)
  set G : Fin A.N ⊕ Fin P.len ⊕ Fin (P.len + 1) ⊕ Unit → K :=
    Sum.elim V (Sum.elim (P.w 1) (Sum.elim W fun _ => u⁻¹)) with hGEq2
  have hGMem : ∀ i, G i ∈ R := by
    rintro (b | p | p | -)
    · exact (hS b).1
    · exact (hW2 1 p).1
    · exact hWMem p
    · exact huInvMem
  have hNormSqG : ∀ φ : ComplexPoint R, normSq2 (fun i => φ.val (G i)) =
      normSq2 (φ.evalFamily V) + (normSq2 (φ.evalFamily (P.w 1)) + (normSq2 (φ.evalFamily W) + ‖φ.val u⁻¹‖ ^ 2)) := by
    intro φ
    simp only [normSq2, Fintype.sum_sum_type, G, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, ComplexPoint.evalFamily]
  have hHolo : U.IsRegularFunction h := by
    refine growth_of_sq_norm_domination U (fun i φ => φ.val (G i)) h (M + j + r + 1) (max C 0)
      (fun i => hNormProd.hData27 _ (hGMem i)) hhPropOne (fun φ hφ => ?_)
    set S := normSq2 (fun i => φ.val (G i))
    have hS0 : 0 ≤ S := sq_norm_nonneg3 _
    have hn1 := sq_norm_nonneg3 (φ.evalFamily V)
    have hn2 := sq_norm_nonneg3 (φ.evalFamily (P.w 1))
    have hn3 := sq_norm_nonneg3 (φ.evalFamily W)
    have hNonneg72 : 0 ≤ ‖φ.val u⁻¹‖ ^ 2 := sq_nonneg _
    have hsum := hNormSqG φ
    have hNormV : normSq2 (φ.evalFamily V) ≤ S := by linarith
    have hNormPOne : normSq2 (φ.evalFamily (P.w 1)) ≤ S := by linarith
    have hNormPFour : 1 + normSq2 (φ.evalFamily (P.w 4)) ≤ S := by rw [← hW φ]; linarith
    have hiS : ‖φ.val u⁻¹‖ ^ 2 ≤ S := by linarith
    have hUnitProd : ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← val_mul39 huMem huInvMem, mul_inv_cancel₀ hu0, val_one2, norm_one, one_pow]
    have hhuBound : ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 ≤
        max C 0 * (normSq2 (φ.evalFamily V) ^ M * normSq2 (φ.evalFamily (P.w 1)) ^ j * (1 + normSq2 (φ.evalFamily (P.w 4))) ^ r) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (hNormBound φ hφ)
      have hNormU : ‖φ.val u‖ ^ 2 = (‖φ.val (P.w 0 (ignoreExtra b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (ignoreExtra b₀ 4))‖ ^ 2) ^ e := by
        rw [huEq, val_mul39 (R.pow_mem (hW2 0 _).1 _) (R.pow_mem (hW2 4 _).1 _), val_pow_of_mem3 (hW2 0 _).1,
          val_pow_of_mem3 (hW2 4 _).1, norm_mul, norm_pow, norm_pow]
        ring
      rw [hNormU]
      calc (‖φ.val (P.w 0 (ignoreExtra b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (ignoreExtra b₀ 4))‖ ^ 2) ^ e
          ≤ normSq2 (φ.evalFamily (P.w 0)) ^ j * normSq2 (φ.evalFamily (P.w 4)) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_eval_le_sq_norm _ _ φ) _)
              (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_eval_le_sq_norm _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
              (pow_nonneg (hpos 0 φ).le _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
            (one_le_pow₀ (le_add_of_nonneg_right (sq_norm_nonneg3 _)))
    calc ‖h φ‖ ^ 2 = ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 := by rw [mul_assoc, hUnitProd, mul_one]
      _ ≤ max C 0 * (normSq2 (φ.evalFamily V) ^ M * normSq2 (φ.evalFamily (P.w 1)) ^ j * (1 + normSq2 (φ.evalFamily (P.w 4))) ^ r) *
          ‖φ.val u⁻¹‖ ^ 2 := mul_le_mul_of_nonneg_right hhuBound hNonneg72
      _ ≤ max C 0 * (S ^ M * S ^ j * S ^ r) * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ hn1 hNormV _) (pow_le_pow_left₀ hn2 hNormPOne _) (pow_nonneg hn2 _) (pow_nonneg hS0 _))
            (pow_le_pow_left₀ (by linarith [sq_norm_nonneg3 (φ.evalFamily          (P.w 4))]) hNormPFour _)
            (pow_nonneg (by linarith [sq_norm_nonneg3 (φ.evalFamily (P.w           4))]) _)
            (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hS0 _))) (le_max_right _ _)) hiS hNonneg72
            (mul_nonneg (le_max_right _ _) (by positivity))
      _ = max C 0 * S ^ (M + j + r + 1) := by ring
  have hExistsNonzero : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact hNonzero (funext H)
    exact ⟨φ, by_contra fun h' => hφ (hhPropTwo φ h'), hφ⟩
  obtain ⟨f, hfMem, hf⟩ := hNormProd.three_step_transfer h hHolo hExistsNonzero
  refine ⟨f, hfMem, fun O b hO B hB hBound l p => ?_⟩
  have hdom := hf (Fin A.N × Fin P.len × Fin (P.len + 1))
    (fun q => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))
    (chartBound ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M) * (((Fintype.card (Fin P.len) : ℝ) ^ j) *
      ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r)))))
    (fun q => R.mul_mem (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (hW2 1 _).1 _) (R.pow_mem (hWMem _) _)))
    (R.mul_mem (R.mul_mem (R.pow_mem (hW2 0 l).1 _) (R.pow_mem (hW2 4 p).1 _)) (R.pow_mem (hσ b) _))
    (fun φ hφ => ?_)
  · obtain ⟨⟨b', l', p'⟩, hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    refine ⟨l', ?_⟩
    set v := O.valuation
    have hPowNe : v (A.σ b) ^ (c * M) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have hValLe : v (V b') ≤ v (V b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((hCoeffSpec b').2 b))
      have heq : V b' = (A.σ b' / A.σ b) ^ c * (monomialVolumeRatio A a b' / monomialVolumeRatio A a b) * V b := by
        have hCoeffB := (hCoeffSpec b).1
        have hSigmaNe : A.σ b ≠ 0 := A.ne b
        simp only [V, div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have hWLe : v (W p') ≤ B := by
      rcases Fin.eq_zero_or_eq_succ p' with rfl | ⟨p'', rfl⟩
      · simpa [W] using hB
      · simpa [W] using hBound p''
    have h2 : v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (monomialVolumeRatio A a b) ^ M) := by
      calc _ = v (f * (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))) := by
            simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (V b') ^ M * (v (P.w 1 l') ^ j * v (W p') ^ r) := by simp only [map_mul, map_pow]
        _ ≤ v (V b) ^ M * (v (P.w 1 l') ^ j * B ^ r) :=
            mul_le_mul' (pow_le_pow_left' hValLe M) (mul_le_mul' le_rfl (pow_le_pow_left' hWLe r))
        _ = _ := by
            simp only [V, map_mul, map_pow]
            rw [mul_pow, ← pow_mul, mul_comm c M]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f)) :=
          (inv_mul_cancel_left₀ hPowNe _).symm
      _ ≤ (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (monomialVolumeRatio A a b) ^ M)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ hPowNe _
  have hg : normSq2 (φ.evalFamily fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
      (∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) * ((∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r) := by
    have ev : (φ.evalFamily fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
        fun q => φ.val (V q.1) ^ M * (φ.val (P.w 1 q.2.1) ^ j * φ.val (W q.2.2) ^ r) := by
      funext q
      simp only [ComplexPoint.evalFamily]
      rw [val_mul39 (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (hW2 1 _).1 _) (R.pow_mem (hWMem _) _)),
        val_mul39 (R.pow_mem (hW2 1 _).1 _) (R.pow_mem (hWMem _) _), val_pow_of_mem3 (hS q.1).1, val_pow_of_mem3 (hW2 1 _).1,
        val_pow_of_mem3 (hWMem _)]
    rw [ev, sq_norm_triple_tensor_product (fun b => φ.val (V b) ^ M) (fun l => φ.val (P.w 1 l) ^ j) (fun p => φ.val (W p) ^ r)]
    simp only [normSq2, norm_pow]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hV1 := sum_pow_le_card_pow_mul_sum_pow (fun b : Fin A.N => ‖φ.val (V b)‖ ^ 2) (fun _ => sq_nonneg _) M
  have hSumPowJ := sum_pow_le_card_pow_mul_sum_pow (fun l : Fin P.len => ‖φ.val (P.w 1 l)‖ ^ 2) (fun _ => sq_nonneg _) j
  have hSumPowR := sum_pow_le_card_pow_mul_sum_pow (fun p : Fin (P.len + 1) => ‖φ.val (W p)‖ ^ 2) (fun _ => sq_nonneg _) r
  have hNormVSum : normSq2 (φ.evalFamily V) = ∑ b, ‖φ.val (V b)‖ ^ 2 := rfl
  have e1 : normSq2 (φ.evalFamily (P.w 1)) = ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := rfl
  have hNormWSum : 1 + normSq2 (φ.evalFamily (P.w 4)) = ∑ p, ‖φ.val (W p)‖ ^ 2 := (hW φ).symm
  have hhSqNonneg : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  have hs : ‖h φ * φ.val (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))‖ ^ 2 =
      ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M)) := by
    rw [val_mul39 (R.mul_mem (R.pow_mem (hW2 0 l).1 _) (R.pow_mem (hW2 4 p).1 _)) (R.pow_mem (hσ b) _),
      val_mul39 (R.pow_mem (hW2 0 l).1 _) (R.pow_mem (hW2 4 p).1 _), val_pow_of_mem3 (hW2 0 l).1, val_pow_of_mem3 (hW2 4 p).1,
      val_pow_of_mem3 (hσ b)]
    simp only [norm_mul, norm_pow]
    ring
  rw [hs, hg]
  have hPosZero := (hpos 0 φ).le
  have hNonneg72 := (hpos 4 φ).le
  calc ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M))
      ≤ ‖h φ‖ ^ 2 * (normSq2 (φ.evalFamily (P.w 0)) ^ j * normSq2 (φ.evalFamily (P.w 4)) ^ e * (chartBound * (1 + normSq2 (U.p φ))) ^ (c * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_eval_le_sq_norm _ _ φ) _)
          (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_eval_le_sq_norm _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg hPosZero _)) (pow_le_pow_left₀ (sq_nonneg _) (hChartBound φ b) _) (pow_nonneg (sq_nonneg _) _)
          (mul_nonneg (pow_nonneg hPosZero _) (pow_nonneg hNonneg72 _))) hhSqNonneg
    _ = chartBound ^ (c * M) * (‖h φ‖ ^ 2 *
          (normSq2 (φ.evalFamily (P.w 0)) ^ j * normSq2 (φ.evalFamily (P.w 4)) ^ e * (1 + normSq2 (U.p φ)) ^ (c * M))) := by
        rw [mul_pow]; ring
    _ ≤ chartBound ^ (c * M) * (max C 0 *
          (normSq2 (φ.evalFamily V) ^ M * normSq2 (φ.evalFamily (P.w 1)) ^ j * (1 + normSq2 (φ.evalFamily (P.w 4))) ^ r)) :=
        mul_le_mul_of_nonneg_left (hNormBound φ hφ) (pow_nonneg hChartBoundNonneg _)
    _ ≤ chartBound ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M * ∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) *
          ((Fintype.card (Fin P.len) : ℝ) ^ j * ∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) *
          ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r))) := by
        rw [hNormVSum, e1, hNormWSum]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (pow_nonneg hChartBoundNonneg _)
        have hA : 0 ≤ ∑ b, ‖φ.val (V b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB' : 0 ≤ ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hC' : 0 ≤ ∑ p, ‖φ.val (W p)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (mul_le_mul hV1 hSumPowJ (pow_nonneg hB' _) (le_trans (pow_nonneg hA _) hV1)) hSumPowR
          (pow_nonneg hC' _) (mul_nonneg (le_trans (pow_nonneg hA _) hV1) (le_trans (pow_nonneg hB' _) hSumPowJ))
    _ = _ := by ring

end ArithmeticCore.MilnorWood2.Cone
