/- Reading edition
States and proves closure laws for approximating integer random variables modulo q,
covering box-law reduction, existence, coupling transfer, renaming, surjective
homomorphisms, invertible row operations, restriction and an entropy bound on differences.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.PrimeCoordinates.L.LocalEntropyInequalities
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

def BoxLawModReduction : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → IntRandomVariable) (z : σ → ℝ)
  (π : ℝ), ApproxProductUniform Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  ApproxUniformMod Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def ExistsModApproxOfUniform : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → IntRandomVariable) (π : ℝ), (∀ α, Loc (Z α)) → ApproxUniformMod Z (fun _ => q) π →
  ∃ E, NondegenerateModApprox q Z E π

def ExistsModApproxFreshCoords : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → IntRandomVariable) (I K : Finset CoordSlot) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set CoordSlot)) →
  ApproxUniformMod Z (fun _ => q) π →
  ∃ (E : σ → SampleDomain → ZMod q) (I' : Finset CoordSlot), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set CoordSlot) ∪ I')) ∧ NondegenerateModApprox q Z E π

def ModApproxOfCoupled : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → IntRandomVariable) (E : σ → SampleDomain → ZMod q) (p π : ℝ), NondegenerateModApprox q Z E p →
      FamilyDisagreementBound Z Z' π →
  NondegenerateModApprox q Z' E (p + π)

def ModApproxRename : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → IntRandomVariable) (E : σ → SampleDomain → ZMod q) (p : ℝ), NondegenerateModApprox q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : finiteRenamingGroup, NondegenerateModApprox q (renameFamily g Z) (fun α => rename2 g (E α)) p

def ModApproxPushHom : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → IntRandomVariable) (E : σ → SampleDomain → ZMod q) (p : ℝ)
  (Y : τ → IntRandomVariable) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  NondegenerateModApprox q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  NondegenerateModApprox q Y (fun β ω => Φ (fun α => E α ω) β) p

def ModApproxRowOp : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → IntRandomVariable) (E : σ → SampleDomain → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  NondegenerateModApprox q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  NondegenerateModApprox q (updateLinearCombination Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def ModApproxRowOpInv : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → IntRandomVariable) (E' : σ → SampleDomain → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → NondegenerateModApprox q (updateLinearCombination Z α γ β χ) E' p →
  ∃ E, NondegenerateModApprox q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def ModApproxRestrict : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → IntRandomVariable) (E : σ → SampleDomain → ZMod q) (p : ℝ), NondegenerateModApprox q Z E p →
  ∀ e : τ ↪ σ, NondegenerateModApprox q (Z ∘ e) (E ∘ e) p

def ModApproxEntropyBound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → IntRandomVariable) (E E' : σ → SampleDomain → ZMod q) (p p' : ℝ), NondegenerateModApprox q Z E p →
      NondegenerateModApprox q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  PrimeCoordinates.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem box_law_mod_reduction : BoxLawModReduction := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (ModularEquidistribution.tv_mod_le hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => box_estimate_of_components (z α))).trans (add_le_add ht ?_)
  refine (tvDist_pi_box_mod_le_sum z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, map_mod_one_eq_uniformMod_one, total_variation_self, le_refl]
  · exact tvDist_box_mod_le (z α) (hQ α)

theorem exists_mod_approx_of_uniform : ExistsModApproxOfUniform := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := ModularEquidistribution.exists_uniform_coupling (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem exists_mod_approx_fresh_coords : ExistsModApproxFreshCoords := by
  intro σ _ _ q _ Z I K π hDataZ hR
  obtain ⟨E₀, J, hd, hUniformCopy, hCopySupport⟩ := PrimeCoordinates.exists_disjoint_uniform_copy (σ → ZMod q) (I ∪ K)
  have hDependsOnUnion : DependsOn E₀ ((I ∪ J : Finset CoordSlot) : Set CoordSlot) :=
    (PrimeCoordinates.Locality.dependsOn_of_copySupport_is hCopySupport).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset CoordSlot) : Set CoordSlot) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (hDataZ α fun i hi => e i (by simp [hi]))
  have hLocMod : Loc fun ω α => Z α ω % (q : ℤ) :=
    (PrimeCoordinates.Loc.stack fun α => ⟨I, hDataZ α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := hUniformCopy.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := PrimeCoordinates.exists_renaming_mismatch_le hDependsOnUnion hZc
    (ε := totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformMod q)) fun A => by
      rw [← ModularEquidistribution.map_val_eq_uniform hUniformCopy, total_variation_symm]
      have h := (abs_sub_le_iff.1 (abs_sub_le_total_variation (pairConsistencyIndicator.map fun ω α => ((E₀ ω α).val : ℤ))
        (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_of_local lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_of_local hLocMod) MeasurableSet.of_discrete] at h
      simpa [prob] using h
  have hRenamedDependsOn := PrimeCoordinates.Locality.dependsOn_rename hg hDependsOnUnion
  refine ⟨fun α ω => rename2 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hRenamedDependsOn fun i hi => e i (by simpa using hi)) α,
    hUniformCopy.rename2 g, (ModularEquidistribution.prob_mono fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem prob_or_le_add2 (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem mod_approx_of_coupled : ModApproxOfCoupled := by
  intro σ _ _ q _ Z Z' E p π h hDataZ
  refine ⟨h.1, (ModularEquidistribution.prob_mono fun ω ⟨α, hα⟩ => ?_).trans
    ((prob_or_le_add2 _ _).trans (add_le_add h.2 hDataZ))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem mod_approx_rename : ModApproxRename := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.pair2 (PrimeCoordinates.Loc.stack hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.rename2 g, (PrimeCoordinates.prob_rename g hA).le.trans h.2⟩

theorem mod_approx_push_hom : ModApproxPushHom := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hDataZ
  refine ⟨h.1.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom Φ hs),
    (ModularEquidistribution.prob_mono fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (hDataZ ω)) β)

theorem mod_approx_row_op : ModApproxRowOp := by
  intro σ _ _ q _ Z E p α γ β χ h hNonzero hu
  have hDataZ : ∀ ω, ModularEquidistribution.rowOp α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (updateLinearCombination Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [ModularEquidistribution.rowOp, updateLinearCombination]
    · simp [ModularEquidistribution.rowOp, updateLinearCombination, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => ModularEquidistribution.rowOp α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [ModularEquidistribution.rowOp]
    · simp [ModularEquidistribution.rowOp, hδ]
  rw [hE]
  exact mod_approx_push_hom q Z E p _ _ h (ModularEquidistribution.rowOp_surjective hNonzero hu _) hDataZ

theorem mod_approx_row_op_inv : ModApproxRowOpInv := by
  intro σ _ _ q _ Z E' p α γ β χ hNonzero hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hBPrimeUnit : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have hDataZ : ∀ ω, ModularEquidistribution.rowOp α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (updateLinearCombination Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ModularEquidistribution.rowOp, updateLinearCombination, Function.update_apply, hNonzero.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [ModularEquidistribution.rowOp, updateLinearCombination, hδ]
  refine ⟨fun δ ω => ModularEquidistribution.rowOp α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    mod_approx_push_hom q _ E' p Z _ h (ModularEquidistribution.rowOp_surjective hNonzero hBPrimeUnit _) hDataZ, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [ModularEquidistribution.rowOp, Function.update_apply, hNonzero.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [ModularEquidistribution.rowOp, hδ]

theorem mod_approx_restrict : ModApproxRestrict := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact mod_approx_push_hom q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem mod_approx_entropy_bound : ModApproxEntropyBound := by
  intro σ _ _ q _ Z E E' p p' hE hEPrime hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).pair2 (hEPrime.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have hFanoBound := PrimeCoordinates.entropy_le_fano_const hloc 0
  rw [ZMod.card] at hFanoBound
  set r := prob fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (ModularEquidistribution.prob_mono fun ω hω => ?_).trans
      ((prob_or_le_add2 _ _).trans (add_le_add hE.2 hEPrime.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have hBinEntropyLe : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr hLogQNonneg]

end ArithBounds
