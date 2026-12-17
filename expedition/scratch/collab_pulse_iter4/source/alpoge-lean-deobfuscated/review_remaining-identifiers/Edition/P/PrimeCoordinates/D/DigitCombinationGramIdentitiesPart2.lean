/- Reading edition
Defines combinations of weighted generator sums over independent random digits, proves
additivity, an explicit Gram formula, invariance under unimodular coordinate changes,
orthogonal splitting with independent terms, and Gaussian moments.
-/

module

public import P.PrimeCoordinates.C.CoordinateTailsAndTaggedSlotsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

theorem exists_common_flat_subcone {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, FlatSubcone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ Invariant2 (Z α) x) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        pairing2 (coneSum Finset.univ x) (coneSum Finset.univ x') = ∑ α, pairing2 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := exists_nondegenerate_indep Unit (Loc.stack h.1)
  have z₀ : Invariant2 Z' (0 : W.M.F) := (stabilizer_fixed_closed_subcone Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    indep_sum_with_extra_factor h ind.symm (fun α => (flat α).toClosedCone) hN hx hx' z₀ z₀
  simp only [box_zero, inner_zero_right2, add_zero] at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = coneSum Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (finsetBoxSum_zero fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_box_sum c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).finsetBoxSum_eq_single (Finset.mem_univ α) (by simpa using hx)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (stabilizer_fixed_closed_subcone _).1.coneSum fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace DigitCombination
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, IntervalDimensionModel D n η l) {σ : Type} [Fintype σ]

def weightedGeneratorConeSum (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  coneSum Finset.univ fun α => weightedGeneratorSum T (fun q => a (α, q)) (E α)

theorem combination_unit (E : SampleDomain → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    weightedGeneratorConeSum T (fun _ : Unit => E) a = weightedGeneratorSum T (fun q => a ((), q)) E := by
  simp [weightedGeneratorConeSum, coneSum, Finset.univ_unique]
variable [DecidableEq σ] [W.IsDense] (h : SeparatedWindows p η Λ) {E : σ → SampleDomain → ZMod (p ^ n)}
  (hE : Uniform2 fun ω α => E α ω)
include h hE

theorem exists_flat_subcone_combination : ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ α a, weightedGeneratorSum T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 (fun ω α => E α ω) x) ∧
    ∀ a b, pairing2 (weightedGeneratorConeSum T E a) (weightedGeneratorConeSum T E b) = ∑ α, pairing2 (weightedGeneratorSum T (fun q => a (α, q)) (E α))
      (weightedGeneratorSum T (fun q => b (α, q)) (E α)) := by
  have hU := (nondegenerate_family_iff.1 hE).1
  obtain ⟨ℒ, fl, sub, hN, hip⟩ := exists_common_flat_subcone (nondegenerate_family_iff.1 hE).2
    (fun α => cone_flat T (hU α) h) fun α _ hx => mem_cone_polar_and_fixed (hU α) h hx
  exact ⟨ℒ, fl, fun α a => sub α (weighted_sum_mem T (E α) a), hN, fun a b =>
    hip _ _ (fun α => weighted_sum_mem T (E α) _) fun α => weighted_sum_mem T (E α) _⟩
theorem cone_add_eq_join (a b : σ × Λ × Fin n → ℝ≥0) : weightedGeneratorConeSum T E (a + b) = weightedGeneratorConeSum T E a ⊞₂ weightedGeneratorConeSum T E b := by
  obtain ⟨ℒ, fl, mem, -⟩ := exists_flat_subcone_combination T h hE
  unfold weightedGeneratorConeSum
  rw [← fl.finsetBoxSum_box (fun α _ => mem α _) fun α _ => mem α _]
  exact finsetBoxSum_congr fun α _ => weightedGeneratorSum_add T ((nondegenerate_family_iff.1 hE).1 α) h _ _
theorem gram_combination (a b : σ × Λ × Fin n → ℝ≥0) : pairing2 (weightedGeneratorConeSum T E a) (weightedGeneratorConeSum T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η := by
  obtain ⟨-, -, -, -, hip⟩ := exists_flat_subcone_combination T h hE
  rw [hip]
  exact Finset.sum_congr rfl fun α _ => gram_weightedGeneratorSums T ((nondegenerate_family_iff.1 hE).1 α) h _ _
theorem combination_restrict {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    weightedGeneratorConeSum T E a = weightedGeneratorConeSum T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, fl, mem, -⟩ := exists_flat_subcone_combination T h hE
  refine fl.finsetBoxSum_embedding i (fun α => mem α _) fun α hα => ?_
  rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα]
  exact digit_combination_zero T (E α)
theorem combination_inFixedPolar_fixed (a : σ × Λ × Fin n → ℝ≥0) :
    InFixedPolar (weightedGeneratorConeSum T E a) ∧ Invariant2 (fun ω α => E α ω) (weightedGeneratorConeSum T E a) := by
  obtain ⟨ℒ, fl, mem, hN, -⟩ := exists_flat_subcone_combination T h hE
  exact hN _ (fl.finsetBoxSum_mem fun α _ => mem α _)
theorem weighted_sum_split_two_coords {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : weightedGeneratorConeSum T E a =
    (weightedGeneratorSum T (fun q => a (α, q)) (E α) ⊞₂ weightedGeneratorSum T (fun q => a (γ, q)) (E γ)) ⊞₂
      coneSum ((Finset.univ.erase α).erase γ) fun δ => weightedGeneratorSum T (fun q => a (δ, q)) (E δ) := by
  obtain ⟨ℒ, fl, mem, -⟩ := exists_flat_subcone_combination T h hE
  exact fl.finsetBoxSum_split_pair e fun δ => mem δ _
omit h [W.IsDense] in
theorem nondegenerate_fin_two_iff_pair {α γ : σ} (e : α ≠ γ) : Uniform2 (pair2 (E α) (E γ)) :=
  MixedLift.nondegenerate_fin_two_iff_pair hE e
omit h [W.IsDense] in
theorem nondegenerate_update_of_injective {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    Uniform2 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (uniform_fibers_equiv f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
theorem cone_update_eq (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (i : Fin 2) (e : α ≠ γ)
    (ha : ∀ l m, upperTailAggregate (fun q => a (α, q)) l (m + i) ≤ upperTailAggregate (fun q => a (γ, q)) l m) :
    weightedGeneratorConeSum T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a =
      weightedGeneratorConeSum T E a := by
  have hp2 : Uniform2 (pair2 (fun ω => β * E α ω) (E γ)) := by
    simpa using nondegenerate_update_unimodular (MixedLift.nondegenerate_fin_two_iff_pair hE e) β 0
  have sh := weightedGeneratorSum_taggedSlot T h i χ ha _ _ hp2
  rw [weightedGeneratorSum_unit_mul T _ β ((nondegenerate_family_iff.1 hE).1 α)] at sh
  rw [weighted_sum_split_two_coords T h (nondegenerate_update_of_injective hE e β _) e, weighted_sum_split_two_coords T h hE e, Function.update_self,
    Function.update_of_ne e.symm, sh]
  congr 1
  exact finsetBoxSum_congr fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
theorem digit_combination_decomposition {Δ : Type} {Z : SampleDomain → Δ} (ind : Indep (fun ω α => E α ω) Z)
    (a b : σ × Λ × Fin n → ℝ≥0) {y y' : W.M.F} (hy : Invariant2 Z y) (hy' : Invariant2 Z y') :
    dist (weightedGeneratorConeSum T E a ⊞₂ y) (weightedGeneratorConeSum T E b ⊞₂ y') ^ 2 =
      dist (weightedGeneratorConeSum T E a) (weightedGeneratorConeSum T E b) ^ 2 + dist y y' ^ 2 := by
  have hU := (nondegenerate_family_iff.1 hE).1
  have d := fun {y y' : W.M.F} (hy : Invariant2 Z y) (hy' : Invariant2 Z y') => (indep_sum_with_extra_factor (nondegenerate_family_iff.1 hE).2 ind
    (fun α => (cone_flat T (hU α) h).toClosedCone) (fun α _ hx => mem_cone_polar_and_fixed (hU α) h hx)
    (fun α => weighted_sum_mem T (E α) fun q => a (α, q)) (fun α => weighted_sum_mem T (E α) fun q => b (α, q))
    hy hy').2.1
  have d₀ := d (stabilizer_fixed_closed_subcone Z).1.zero (stabilizer_fixed_closed_subcone Z).1.zero
  simp only [box_zero, dist_self] at d₀
  unfold weightedGeneratorConeSum
  rw [d hy hy', d₀]
  ring
private theorem exists_controlledApprox_digitSum (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, isAdmissibleWeight p (γ α i)) ∧
      ControlledApprox Ξ (weightedGeneratorConeSum T E a) (coneSum Finset.univ fun α => weighted_digit_sum_mem D n (γ α) (E α)) := by
  rcases n with _ | m
  ·
    exact ⟨0, 0, fun _ _ => zero_weight_admissible, by simp [weightedGeneratorConeSum, weightedGeneratorSum, weighted_digit_sum_mem, coneSum, ControlledApprox.refl2]⟩
  have hU := (nondegenerate_family_iff.1 hE).1
  have hγ : ∀ α i, isAdmissibleWeight p (∑ q : Λ × Fin (m + 1),
      if i ≤ (q.2 : ℕ) then a (α, q) • windowIndicator η q.1 else 0) := fun α i =>
    admissible_sum fun q _ => by split_ifs; exacts [(window_indicator_admissible η q.1).smul _, zero_weight_admissible]
  have one : ∀ α, ratio_scalar_descends ((1 : Matrix σ σ _) α) E = E α := fun α =>
    funext fun ω => by simp [ratio_scalar_descends, Matrix.one_apply]
  have digit : ∀ α i, digitLinearCombination i ((1 : Matrix σ σ _) α) E = slotCompression p i ∘ E α :=
    fun α i => funext fun ω => by
      simp [digitLinearCombination, ratio_scalar_descends, Matrix.one_apply, apply_ite (slotCompression p 0 : ZMod (p ^ (m + 1)) → ZMod p),
        LinearCombinations.slot_compression_zero_eq_val_cast]
  have hUnitAux := chart2 (D := D) hE 1 isUnit_one _ hγ (fun α => weightedGeneratorSum T (fun q => a (α, q)) (E α))
    (by simpa only [one] using fun α => (mem_cone_polar_and_fixed (hU α) h (weighted_sum_mem T (E α) _)).2)
    (by simpa only [one] using fun α => weightedGeneratorSum_controlled T (hU α) h fun q => a (α, q)) hp
  simp only [digit] at hUnitAux
  exact ⟨_, _, hγ, hUnitAux⟩
theorem gaussian_moment_bound (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : HasGaussianMoments (weightedGeneratorConeSum T E a) := by
  obtain ⟨Ξ, γ, hγ, hn⟩ := exists_controlledApprox_digitSum T h hE hp a
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (DigitCombination.nondegenerate_digit_family hE)
  rw [HasGaussianMoments, hn.extendedGroupLaw.1, hn.extendedGroupLaw.2.1]
  simp only [weighted_digit_sum_mem, Function.comp_def]
  rw [finsetBoxSum_congr fun α _ =>
    flat.finsetBoxSum_range (w := fun i => D.digitPartition (γ α i) fun ω => slotCompression p i (E α ω)) fun i hi =>
      mem _ (α, ⟨i, hi⟩) (hγ α i), ← flat.finsetBoxSum_prod fun q => mem _ q (hγ q.1 q.2)]
  exact D.gaussian_moments_and_box hp (DigitCombination.nondegenerate_digit_family hE) (fun q => γ q.1 q.2) fun q => hγ q.1 q.2
end DigitCombination
end AuxiliaryTheory.PrimeCoordinates
