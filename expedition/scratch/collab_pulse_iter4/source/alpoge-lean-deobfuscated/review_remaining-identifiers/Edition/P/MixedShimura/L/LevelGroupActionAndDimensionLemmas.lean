/- Reading edition
Proves closure of low-vector-fixing matrices under products and inverses, transport of
admissible Lie data, monotonicity and fiber-dimension identities, and basic properties of
tagged ultralimits for theta-coordinate models.
-/

import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms)
include G l
theorem arithmeticAction_mem_of_terms {γ : SubFamily (g + r)} (h : FixesLowVectors γ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : act2 γ.1 T ∈ siegelBlockMatrices g r := by
  rw [(G.f.hLTwo (g + r)).1]; exact ((l.hMFourth g r T hT).2.2.2 _ ((l.hOptimalInput g r).2.2.1 γ h).1).1
theorem arithmeticAction_mul_apply {γ δ : SubFamily (g + r)} (h : FixesLowVectors γ) (h' : FixesLowVectors δ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    act2 (δ * γ).1 T = act2 δ.1 (act2 γ.1 T) := by
  simp only [(G.f.hLTwo (g + r)).1, rat_matrix_mul]
  exact ((l.hMFourth g r T hT).2.2.2 _ ((l.hOptimalInput g r).2.2.1 γ h).1).2.2 _ ((l.hOptimalInput g r).2.2.1 δ h').1
omit G in
theorem fixes_low_mul {γ δ : SubFamily (g + r)} (h : FixesLowVectors γ) (h' : FixesLowVectors δ) : FixesLowVectors (γ * δ) :=
  let ⟨P, hP⟩ := (l.hOptimalInput g r).2.1
  (hP _).1 (P.mul_mem ((hP _).2 h) ((hP _).2 h'))
omit G in
theorem fixes_low_inv {γ : SubFamily (g + r)} (h : FixesLowVectors γ) : FixesLowVectors γ⁻¹ :=
  let ⟨P, hP⟩ := (l.hOptimalInput g r).2.1
  (hP _).1 (P.inv_mem ((hP _).2 h))
omit G in
theorem fixes_low_of_mem_level_group {M : ℕ} {γ : SubFamily (g + r)} (h : γ ∈ degree_closure_realization g r M) : FixesLowVectors γ :=
  let ⟨P, hP⟩ := (l.hOptimalInput g r).2.1
  (hP _).1 ((Subgroup.closure_le P).2 (fun _ a => (hP _).2 a.1) h)
theorem arithmetic_action_inv_apply2 {γ : SubFamily (g + r)} (h : FixesLowVectors γ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : act2 γ⁻¹.1 (act2 γ.1 T) = T := by
  rw [← arithmeticAction_mul_apply G l h (fixes_low_inv l h) hT, inv_mul_cancel, arithmeticAction_one_apply]
omit l in
theorem exists_conjugate_lie2 (γ : SubFamily (g + r)) (𝔩 : Lie (g + r)) : ∃ liePrime, HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime :=
  (G.f.hRouting2 (g + r) _ ((G.f.hLTwo (g + r)).2.1 γ).1).1 𝔩
theorem eq_zero_of_posDef_adjoint_trace {γ : SubFamily (g + r)} (h : FixesLowVectors γ) {𝔩 liePrime : Lie (g + r)} (c : HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) :
    (∀ N, SizeAtMost2 𝔩 N → SizeAtMost2 liePrime N) ∧ (∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔩 → modular_uniform_below_budget g 𝔲 ≤ liePrime) ∧ ∀ T ∈ siegelBlockMatrices g r, (TorsionMatrixCompatibility 𝔩 T → TorsionMatrixCompatibility liePrime (act2 γ.1 T)) ∧
      (IsAdmissibleExtension 𝔩 T → IsAdmissibleExtension liePrime (act2 γ.1 T)) ∧ act2 γ.1 '' lieLocus 𝔩 T = lieLocus liePrime (act2 γ.1 T) ∧ hFinMod liePrime (act2 γ.1 T) = hFinMod 𝔩 T := by
  obtain ⟨-, a, -, b⟩ := l.subvar g r _ ((l.hOptimalInput g r).2.2.1 γ h).1
  have e : act2 γ.1 = rationalSymplecticAction (intToRat γ.1) := funext ((G.f.hLTwo (g + r)).1 γ.1)
  rw [e]
  exact ⟨(b _ _ c).1 γ rfl, fun 𝔲 hu A hA => (lie_conjugacy_inv γ c A).2 (hu ((lie_conjugacy_inv γ (a 𝔲) A).1 hA)), (b _ _ c).2.2⟩
theorem conj_transport_special_hull {γ : SubFamily (g + r)} (h : FixesLowVectors γ) (𝔲 : Sub r) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    HasBoundedDuplicationModel (intToRat γ.1) (specialHull 𝔲 T) (specialHull 𝔲 (act2 γ.1 T)) := by
  rw [(G.f.hLTwo (g + r)).1]; exact (l.subvar g r _ ((l.hOptimalInput g r).2.2.1 γ h).1).2.2.1 𝔲 T hT
theorem AsympMonotone.proportional_arithmetic_action {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {γ : SubFamily (g + r)} (h : γ ∈ degree_closure_realization g r M) {T : CoordinateFamily (g + r)}
    (hT : T ∈ siegelBlockMatrices g r) : NonzeroScalarProportional (D.θ T) (D.θ (act2 γ.1 T)) :=
  (D.sep T hT _ (arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l h) hT)).2 ⟨γ, h, T, mem_own_lie_domain _ hT, rfl⟩
omit G in
theorem IsAdmissibleExtension.left_combined_of_linear_input {𝔥 : Lie (g + r)} {T : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔥 T) : TorsionMatrixCompatibility 𝔥 T := (((l.hMatrixInput g r).2.2 T h.1).2.2.1 𝔥 h).1
omit G in
theorem IsAdmissibleExtension.mixed_dim_eq_kernel_add_projected {𝔥 : Lie (g + r)} {T T' : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔥 T) (h' : IsAdmissibleExtension 𝔥 T') : hFinMod 𝔥 T' = hFinMod 𝔥 T :=
  ((l.hPartitionInput g r 𝔥 T (h.left_combined_of_linear_input l)).2.1 T' (h.mem_lie_domain_iff_admissible.2 h')).2.2
omit G in
theorem IsAdmissibleExtension.partner_le {𝔥 : Lie (g + r)} {T : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔥 T) : partner T ≤ 𝔥 := ((l.hMatrixInput g r).2.2 T h.1).2.1 𝔥 h.2.2
omit G in
theorem IsAdmissibleExtension.admissible_inf_normalizer {𝔮 𝔟 : Lie (g + r)} {T : CoordinateFamily (g + r)} (h : IsAdmissibleExtension 𝔮 T) (hb : TorsionMatrixCompatibility 𝔟 T) : IsAdmissibleExtension (𝔮 ⊓ 𝔟.normalizer) T :=
  ((l.hMatrixInput g r).2.2 T h.1).1.up (le_inf (h.partner_le l) ((((l.hMatrixInput g r).2.2 T h.1).2.2.2.1 𝔟 hb.2.1).1 hb))
    fun A a => h.2.1 A a.1
omit G in
theorem dim_le_inf_of_subset {𝔩 𝔨 : Lie (g + r)} {T : CoordinateFamily (g + r)} (h : TorsionMatrixCompatibility 𝔩 T) (h' : TorsionMatrixCompatibility 𝔨 T) (s : lieLocus 𝔩 T ⊆ lieLocus 𝔨 T) :
    hFinMod 𝔩 T ≤ hFinMod (𝔩 ⊓ 𝔨) T := ((l.hPartitionInput g r 𝔩 T h).2.2.2.1 𝔨 h').2.2.2.1.1 s

theorem exists_finite_lie_orbit_representatives {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c 𝒯) (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯)
    {𝔮 : Lie (g + r)} {T₀ : CoordinateFamily (g + r)} (h₀ : IsAdmissibleExtension 𝔮 T₀) (N : ℕ) : ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧
    ∀ p ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔮 T₀), ∀ 𝔫, TorsionMatrixCompatibility 𝔫 p → SizeAtMost2 𝔫 N → ∃ nPrime ∈ 𝒩, ∃ γ ∈ degree_closure_realization g r M, IsAdmissibleExtension 𝔮 (act2 γ.1 p) ∧
      TorsionMatrixCompatibility nPrime (act2 γ.1 p) ∧ lieLocus nPrime (act2 γ.1 p) = act2 γ.1 '' lieLocus 𝔫 p ∧ ∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔫 → modular_uniform_below_budget g 𝔲 ≤ nPrime := by
  classical
  obtain ⟨N₀, hN₀⟩ := (l.closureProp g r).1 𝔮
  obtain ⟨𝒩, hf, hN⟩ := (l.closureProp g r).2.1 c (max N N₀) hg.red.1
  obtain ⟨S, hS⟩ := blockSumEmbedding.fin
  choose powAct hcj using exists_conjugate_lie2 (g := g) (r := r) G
  let dl : Lie (g + r) × SubFamily (g + r) → SubFamily (g + r) := fun x =>
    if h : ∃ δ, FixesLowVectors δ ∧ x.2⁻¹ * δ ∈ degree_closure_realization g r M ∧ HasBoundedDuplicationModel (intToRat δ.1) 𝔮 x.1 then h.choose else 1
  refine ⟨(fun x : (Lie (g + r) × SubFamily (g + r)) × Lie (g + r) => powAct (dl x.1)⁻¹ x.2) '' ((𝒩 ×ˢ (S : Set _)) ×ˢ 𝒩),
    ((hf.prod S.finite_toSet).prod hf).image _, ?_⟩
  rintro p ⟨γ₁, h₁, T, hT, rfl⟩ 𝔫 hn hz
  have i₁ := fixes_low_of_mem_level_group l h₁
  obtain ⟨δ, hδ, hr⟩ := (l.hSymmetricInput g r).2.2.2.2.2.2 c hg.red.2 T hT.1
  have hε : FixesLowVectors (δ * γ₁⁻¹) := fixes_low_mul l hδ (fixes_low_inv l i₁)
  have hActCompose : act2 (δ * γ₁⁻¹).1 (act2 γ₁.1 T) = act2 δ.1 T := by
    rw [arithmeticAction_mul_apply G l (fixes_low_inv l i₁) hδ hn.1, arithmetic_action_inv_apply2 G l i₁ hT.1]
  have hGeneralPosition := eq_zero_of_posDef_adjoint_trace G l hδ (hcj δ 𝔮)
  have hFirstStep := (hGeneralPosition.2.2 T hT.1).2.1 (h₀.mem_lie_domain_iff_admissible.1 hT)
  have hBudgetStep := (hN _ _ hr (budget_mono2 (hGeneralPosition.1 _ hN₀) (le_max_right _ _))).1 hFirstStep
  have hBoundsAtEps := eq_zero_of_posDef_adjoint_trace G l hε (hcj _ 𝔫)
  obtain ⟨n1, -, hN2, -⟩ := hBoundsAtEps.2.2 _ hn.1
  rw [hActCompose] at n1 hN2
  obtain ⟨𝔩, hLMem, -, hLAux, wl, ul⟩ := (hN _ _ hr (budget_mono2 (hBoundsAtEps.1 _ hz) (le_max_left _ _))).2 (n1 hn)
  obtain ⟨γ', hγ', -, hc⟩ := (hS δ hδ).2
  have ex : ∃ δ', FixesLowVectors δ' ∧ γ'⁻¹ * δ' ∈ degree_closure_realization g r M ∧ HasBoundedDuplicationModel (intToRat δ'.1) 𝔮 (powAct δ 𝔮) := ⟨δ, hδ, hc, hcj δ 𝔮⟩
  have e0 : dl (powAct δ 𝔮, γ') = ex.choose := dif_pos ex
  obtain ⟨d1, d2, d3⟩ := ex.choose_spec
  rw [← e0] at d1 d2 d3
  generalize hδ₀ : dl (powAct δ 𝔮, γ') = δ₀ at d1 d2 d3
  have i0 := fixes_low_inv l d1
  have e1 : act2 (δ₀⁻¹ * (δ * γ₁⁻¹)).1 (act2 γ₁.1 T) = act2 δ₀⁻¹.1 (act2 δ.1 T) := by rw [arithmeticAction_mul_apply G l hε i0 hn.1, hActCompose]
  have hBoundsInv := eq_zero_of_posDef_adjoint_trace G l i0 (hcj δ₀⁻¹ 𝔩)
  refine ⟨powAct δ₀⁻¹ 𝔩, ⟨((powAct δ 𝔮, γ'), 𝔩), ⟨⟨hBudgetStep, hγ'⟩, hLMem⟩, by simp only [hδ₀]⟩, δ₀⁻¹ * (δ * γ₁⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · have : δ₀⁻¹ * (δ * γ₁⁻¹) = (γ'⁻¹ * δ₀)⁻¹ * (γ'⁻¹ * δ) * γ₁⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ d2) hc) (Subgroup.inv_mem _ h₁)
  · rw [e1]; exact ((eq_zero_of_posDef_adjoint_trace G l i0 (lie_conjugacy_inv δ₀ d3)).2.2 _ hFirstStep.1).2.1 hFirstStep
  · rw [e1]; exact (hBoundsInv.2.2 _ hFirstStep.1).1 hLAux
  · rw [e1, ← (hBoundsInv.2.2 _ hFirstStep.1).2.2.1, wl, ← hN2, Set.image_image]
    exact Set.image_congr fun x hx => (arithmeticAction_mul_apply G l hε i0 hx.1).symm
  · exact fun 𝔲 hu => hBoundsInv.2.1 𝔲 (ul 𝔲 (hBoundsAtEps.2.1 𝔲 hu))
end

namespace AsympMonotone
variable {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → CoordinateFamily (g + r)} {q q' : CoordinateFamily (g + r)}
theorem discriminant_ne_zero_of_adjoint {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : D.θ T ≠ 0 := D.model.ne T h
variable {D}
theorem HasTaggedMatrixLimit.congr (h : D.HasTaggedMatrixLimit K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.pointClosureOver K (p m) ∧ p m ∈ D.pointClosureOver K (a m)) :
    D.HasTaggedMatrixLimit K 𝒰 a q := ⟨h.1, fun f hf => (h.2 f hf).trans
  ⟨fun x => (x.and e).mono fun _ y => y.2.1.2 f hf y.1, fun x => (x.and e).mono fun _ y => y.2.2.2 f hf y.1⟩⟩
theorem HasTaggedMatrixLimit.up (h : D.HasTaggedMatrixLimit K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.pointClosureOver K q ∧ p m ∈ D.pointClosureOver K (a m)) :
    D.HasTaggedMatrixLimit K 𝒰 a q := ⟨h.1, fun f hf => ⟨fun x => e.mono fun _ y => y.1.2 f hf x,
  fun x => (h.2 f hf).2 ((x.and e).mono fun _ y => y.2.2.2 f hf y.1)⟩⟩
theorem HasTaggedMatrixLimit.admissible_of_choice (h : D.HasTaggedMatrixLimit K 𝒰 p q) (hq : q' ∈ siegelBlockMatrices g r) (e : NonzeroScalarProportional (D.θ q) (D.θ q')) : D.HasTaggedMatrixLimit K 𝒰 p q' :=
  ⟨hq, fun f hf => (eq_zero_iff_of_proportional hf e).trans (h.2 f hf)⟩
theorem HasTaggedMatrixLimit.tagged_limit_fiber_unique (h : D.HasTaggedMatrixLimit K 𝒰 p q) (h' : D.HasTaggedMatrixLimit K 𝒰 p q') : D.pointClosureOver K q' = D.pointClosureOver K q := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h.2 f hf, h'.2 f hf]
theorem HasTaggedMatrixLimit.mem_hom_iff_intertwines (h : D.HasTaggedMatrixLimit K 𝒰 p q) {V : Set (CoordinateFamily (g + r))} (hV : F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem HasTaggedMatrixLimit.dropUnit (h : D.HasTaggedMatrixLimit K 𝒰 p q) {E : Subfield ℂ} (hE : E ≤ K) : D.HasTaggedMatrixLimit E 𝒰 p q :=
  ⟨h.1, fun f hf => h.2 f (homogeneous_forms_mono _ hE hf)⟩
abbrev Spec (D : AsympMonotone g r M 𝔲) : Prop := F.Spec (siegelBlockMatrices g r) D.θ D.SpecialSet2 D.toFamily2 D.KernelTestBounds (ex (1 / (2 * M ^ 2)))
abbrev complexDimension2 (D : AsympMonotone g r M 𝔲) (W : Set (CoordinateFamily (g + r))) : ℕ := F.dim (siegelBlockMatrices g r) D.coordForm W
def HasBoundedAnnihilatingPolynomial (D : AsympMonotone g r M 𝔲) : Prop := D.Spec ∧ ∀ 𝔥 T, IsAdmissibleExtension 𝔥 T → modular_uniform_below_budget g 𝔲 ≤ 𝔥 →
  F.dim (siegelBlockMatrices g r) D.coordForm (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) + Module.finrank ℚ 𝔲 = hFinMod 𝔥 T
theorem defect_eq_dim_sub_of_least (G : GeometricAndArithmeticHypotheses) (hs : D.Spec) (K : Subfield ℂ) [hK : IsAlgClosed K] {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    D.specialDefect (D.pointClosureOver K T) = D.complexDimension2 (D.toFamily2 T) - D.complexDimension2 (D.pointClosureOver K T) :=
  ((G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hK T hT).2 _ (mem_own_locus _ _ hT) subset_rfl
theorem fiber_dim_add_finrank_eq (l : auxiliaryForms) (ha : D.HasBoundedAnnihilatingPolynomial) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    D.complexDimension2 (D.toFamily2 T) + Module.finrank ℚ 𝔲 = hFinMod (specialHull 𝔲 T) T :=
  ha.2 _ T (((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1 le_sup_right
theorem closed_set_dimension_axioms (G : GeometricAndArithmeticHypotheses) (D : AsympMonotone g r M 𝔲) : F.NoetherianClosedSystem (siegelBlockMatrices g r) D.coordForm := (G.f.hFieldInput _ _ _ D.θ D.𝒯 D.model).1
theorem dim_mono8 (G : GeometricAndArithmeticHypotheses) (D : AsympMonotone g r M 𝔲) {W W' : Set (CoordinateFamily (g + r))} (h : W ⊆ W') : D.complexDimension2 W ≤ D.complexDimension2 W' :=
  (G.f.hNSucc _ _ _ (D.closed_set_dimension_axioms G)).2.2.2.1 W W' h
theorem special_set_closed_over_algebraics (G : GeometricAndArithmeticHypotheses) (hs : D.Spec) {S : Set (CoordinateFamily (g + r))} (h : D.SpecialSet2 S) :
    F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ F.AlgNumbers) S :=
  ((G.f.hBinaryInput _ _ (siegelBlockMatrices g r) D.θ).1 S (hs.sub S h).1.1).2.1 _ (hs.sub S h).2
end AsympMonotone

theorem exists_finite_coeff_closed {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.NoetherianClosedSystem X (F.coordForm θ)) {K : Set ℂ} {V : Set A}
    (hV : F.Closed2 X (F.formsOver θ K) V) (h0 : (0 : ℂ) ∈ K) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ K ∧ F.Closed2 X (F.formsOver θ t) V := by
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩
    (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, (hs.trans hT).trans (homogeneous_forms_mono θ (Set.subset_univ _)), rfl⟩)
  have hc : ∀ f : s, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
      f.1 = fun τ => eval (θ τ) P := fun f => hT (hs f.2)
  choose k P h1 h2 h3 using hc
  have := hf.to_subtype
  refine ⟨insert 0 (⋃ f, (fun m => (P f).coeff m) '' ((P f).support : Set _)),
    (Set.finite_iUnion fun f => (Finset.finite_toSet _).image _).insert 0, ?_, s, fun f hf' => ?_, ?_⟩
  · rintro _ (rfl | h)
    · exact h0
    · obtain ⟨f, m, -, rfl⟩ := Set.mem_iUnion.1 h
      exact h2 f m
  · refine ⟨_, P ⟨f, hf'⟩, h1 _, fun m => ?_, h3 ⟨f, hf'⟩⟩
    by_cases h : (P ⟨f, hf'⟩).coeff m = 0
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, m, mem_support_iff.2 h, rfl⟩)
  · refine Set.Subset.antisymm (fun τ h => ⟨h.1, fun f hf' => h.2 f (hs hf')⟩) fun τ h => ⟨h.1, fun f hf' => ?_⟩
    have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
      fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
    exact (this h).2 f (Or.inl rfl)

theorem conjugate_ratio_mem_algebraics {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.GaloisRelated X θ σ p p')
    (hp : ∀ c₀ i, θ p i / θ p c₀ ∈ F.AlgNumbers) (c₀ i : κ) : θ p' i / θ p' c₀ ∈ F.AlgNumbers := by
  obtain ⟨s, hs, e⟩ := h.2.2
  have : θ p' i / θ p' c₀ = σ (θ p i / θ p c₀) := by
    simp only [e, Pi.smul_apply, smul_eq_mul, map_div₀, mul_div_mul_left _ _ hs]
  rw [this]; exact automorphism_mem_algebraic_numbers σ (hp c₀ i)

theorem ultralimit_product {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → κ → ℂ} {y : ℕ → κ' → ℂ} {ξ : κ → ℂ}
    {υ : κ' → ℂ} (h : IsAlgebraicUltralimit K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)) :
    IsAlgebraicUltralimit K 𝒰 (fun m (k : κ × κ') => x m k.1 * y m k.2) fun k => ξ k.1 * υ k.2 := by
  simpa using h.polynomial_eval (fun k : κ × κ' => X (.inl k.1) * X (.inr k.2)) fun k => (over_X K _).mul (over_X K _)
theorem eval_homogeneous_div_mul {κ : Type} {P : MvPolynomial (κ × κ) ℂ} {k : ℕ} (h : P.IsHomogeneous k) (x y : κ → ℂ) (s t : ℂ) :
    eval (fun e => x e.1 / s * (y e.2 / t)) P = (s * t)⁻¹ ^ k * eval (fun e => x e.1 * y e.2) P := by
  rw [← toFiltration_smul2 h]; congr 2; ext e; simp only [Pi.smul_apply, smul_eq_mul]; ring
end MixedShimura2
