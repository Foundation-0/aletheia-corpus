/- Reading edition
Proves continuity of weights and section norms, monotonicity and multiplicativity of
bounded step point classes, and combines them into a growth bound for sections.
-/

import P.GeometricBounds.W.WeightedSectionAndValuationReductions

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma id_is_affine_pair_cover_one2 (U : BranchedDomain X n) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_map_has_identity_cover {d : ℕ} {y : X → ComplexVec d} (hy : Continuous y) : HasConfigurationCoverLift y (id : X → X) := by
  refine ⟨⟨ComplexVec d, id, 1, one_pos, fun ξ _ => ?_, fun ξ _ => by simp⟩, y, hy, fun _ => rfl,
    fun a b h => (Prod.ext_iff.1 h).1⟩
  have : Subsingleton (id ⁻¹' {ξ} : Set (ComplexVec d)) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ ξ, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨ξ, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_on_weight (U : BranchedDomain X n) (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => normSq2 (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma continuous_on_section_norm {ι : Type} [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (exists_lattice_matrix_factorization s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

private lemma one_le_sum_norm_sq_of_coord_one {d : ℕ} (v : ComplexVec (d + 2)) (hWitness : v 1 = 1) : 1 ≤ normSq2 v := by
  have h := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ (1 : Fin (d + 2)))
  show 1 ≤ ∑ i, ‖v i‖ ^ 2
  simpa [hWitness] using h

private lemma bounded_step_points_mono (U : BranchedDomain X n) {φ φ' : X → ℝ} (hφ : ∀ x ∈ U.Ω, φ x ≤ φ' x) {f : X → ℂ}
    (hf : f ∈ U.boundedStepPoints φ) : f ∈ U.boundedStepPoints φ' := by
  obtain ⟨hSections9, zero, C, hC⟩ := hf
  refine ⟨hSections9, zero, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (φ' x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hφ x hx)) (le_max_right _ _)

private lemma mul_mem_add_weight (U : BranchedDomain X n) {φ φ' : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.boundedStepPoints φ) (hg : g ∈ U.boundedStepPoints φ') :
    f * g ∈ U.boundedStepPoints (φ + φ') := by
  obtain ⟨hSections9, zero, C, hC⟩ := hf
  obtain ⟨compVec, zero', C', hC'⟩ := hg
  refine ⟨fun O σ hσ => (hSections9 O σ hσ).mul (compVec O σ hσ), fun x hx => by simp [zero x hx], C * C', fun x hx => ?_⟩
  have h₁ := hC x hx
  have h₂ := hC' x hx
  calc ‖(f * g) x‖ ^ 2 = ‖f x‖ ^ 2 * ‖g x‖ ^ 2 := by simp [mul_pow]
    _ ≤ (C * Real.exp (φ x)) * (C' * Real.exp (φ' x)) :=
      mul_le_mul h₁ h₂ (by positivity) ((sq_nonneg _).trans h₁)
    _ = C * C' * Real.exp ((φ + φ') x) := by simp only [Pi.add_apply, Real.exp_add]; ring

private lemma pow_mem_smul_weight_of_pos (U : BranchedDomain X n) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.boundedStepPoints φ) :
    ∀ m : ℕ, 0 < m → f ^ m ∈ U.boundedStepPoints ((m : ℝ) • φ) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using hf
    · rw [pow_succ]
      refine bounded_step_points_mono U (fun x _ => le_of_eq ?_) (mul_mem_add_weight U (ih hm') hf)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

theorem derive_section_growth_bound : FiberDifferentialToWeightedSections := by
  intro ctx adjoint n d e X _ U y κ b hU hy hb hκ hpos hψ j
  have hAddition3 := ctx.hAddition3 n X U hU.1
  have hEnergyNonneg : ∀ x, 0 ≤ energy y x := fun x => Real.log_nonneg (one_le_sum_norm_sq_of_coord_one (y x) ((hy.2.1 x).2.2))
  have hEnergyContinuous : Continuous (energy y) := by
    have : Continuous fun x => normSq2 (y x) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2
    exact this.log fun x => (zero_lt_one.trans_le (one_le_sum_norm_sq_of_coord_one (y x) ((hy.2.1 x).2.2))).ne'
  have hKappaContinuousOn : ContinuousOn κ U.Ω := by
    obtain ⟨c, r, W, hW, hWx⟩ := hκ.free
    have hsq : ContinuousOn (exists_lattice_matrix_factorization W) U.Ω := continuous_on_section_norm fun i => hAddition3.2.2.2.2.2.1 _ (hW i).1
    have h' : ContinuousOn (fun x => Real.log (exists_lattice_matrix_factorization W x) - (c : ℝ) * U.α x) U.Ω :=
      (hsq.log fun x hx => (hWx x hx).1.ne').sub (continuousOn_const.mul (continuous_on_weight U hAddition3.1))
    refine h'.congr fun x hx => ?_
    have := (hWx x hx).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set M : ℕ := j + n + 2 with hM
  set q : ℕ := M * (e + 1) with hq
  have hqPos : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, hh₁, hPosBound⟩ := hpos (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, hh₂, hPsiBound⟩ := hψ
  set Λ : X → ℝ := (M : ℝ) • (κ - energy y) + energy y with hΛ
  have hLambdaContinuousOn : ContinuousOn Λ U.Ω :=
    (continuousOn_const.smul (hKappaContinuousOn.sub hEnergyContinuous.continuousOn)).add hEnergyContinuous.continuousOn
  have support : ∀ h : X → ℂ, (∀ x ∉ U.Ω, h x = 0) → h ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 := by
    intro h hz hNe
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hNe
    exact ⟨x, by_contra fun hxNotMem => hx (hz x hxNotMem), hx⟩
  obtain ⟨x₂, hx₂, hhxNeZero⟩ := support h₂ hh₂.2.1 hPsiBound
  have dense := (hAddition3.2.2.2.2.2.2.1 hU.2.isPreconnected h₁ hh₁.1 (support h₁ hh₁.2.1 hPosBound)).1 hx₂
  have hEventuallyNeZero : ∀ᶠ x in 𝓝[U.Ω] x₂, h₂ x ≠ 0 :=
    (hAddition3.2.2.2.2.2.1 h₂ hh₂.1 x₂ hx₂).eventually_ne hhxNeZero
  have : (𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 dense
  have ev : ∀ᶠ x in 𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂, h₂ x ≠ 0 ∧ x ∈ {x ∈ U.Ω | h₁ x ≠ 0} :=
    (hEventuallyNeZero.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ {x ∈ U.Ω | h₁ x ≠ 0}) => hx.1)).and self_mem_nhdsWithin
  obtain ⟨x₀, hxZeroMem2, hxZeroProp, hEvalSpec6⟩ := ev.exists
  have hLambdaSpec6 : U.Vojta Λ := by
    refine ⟨q * k₁ * k₂, by positivity, h₁ ^ (M * q * k₂) * h₂ ^ (M * k₁), ?_, ?_⟩
    · refine bounded_step_points_mono U (fun x hx => ?_) (mul_mem_add_weight U (pow_mem_smul_weight_of_pos U hh₁ _ (by positivity))
        (pow_mem_smul_weight_of_pos U hh₂ _ (by positivity)))
      simp only [hΛ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hP := hEnergyNonneg x
      have hqMulInv : (q : ℝ) * (1 / q) = 1 := by field_simp
      have hqCastEq : (q : ℝ) = M * (e + 1) := by simp [hq]
      push_cast
      have key : ((q : ℝ) * k₁ * k₂) * (M * (κ x - energy y x) + energy y x) -
          ((M : ℝ) * q * k₂ * (k₁ * (κ x - energy y x + 1 / q * U.α x)) + (M : ℝ) * k₁ * (k₂ * (e * energy y x - U.α x))) =
          (k₁ : ℝ) * k₂ * M * energy y x := by
        have : (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x := by
          rw [show (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x * (q * (1 / q)) by ring, hqMulInv,
            mul_one]
        linear_combination (-1 : ℝ) * this + (k₁ : ℝ) * k₂ * energy y x * hqCastEq
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k₁ : (0:ℝ) ≤ k₁) (Nat.cast_nonneg k₂)) (Nat.cast_nonneg M)) hP]
    · intro h0
      have := congrFun h0 x₀
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
      exact mul_ne_zero (pow_ne_zero _ hEvalSpec6) (pow_ne_zero _ hxZeroMem2) this
  obtain ⟨g, hg, hg0⟩ := adjoint n d X U y b Λ hU hy hb hLambdaContinuousOn hLambdaSpec6
  have hInclusion : U.bergmanSpaceWithPotential (U.integerWeightCombination y κ (0, -(j : ℤ), (M : ℤ))) ⊆ U.boundedStepPoints (κ + U.integerWeightCombination y κ (0, -(j : ℤ), (M : ℤ))) :=
    hκ.bounded (0, -(j : ℤ), (M : ℤ)) X id 1 (id_is_affine_pair_cover_one2 U) (continuous_map_has_identity_cover hy.1)
  have e₁ : Λ + (n + 1 : ℝ) • energy y = U.integerWeightCombination y κ (0, -(j : ℤ), (M : ℤ)) := by
    funext x
    simp only [hΛ, hM, BranchedDomain.integerWeightCombination, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have e₂ : κ + U.integerWeightCombination y κ (0, -(j : ℤ), (M : ℤ)) = (j + n + 3 : ℝ) • κ - (j : ℝ) • energy y := by
    funext x
    simp only [hM, BranchedDomain.integerWeightCombination, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e₁] at hg
  exact ⟨g, e₂ ▸ hInclusion hg, hg0⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
