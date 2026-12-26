/- Reading edition
Studies the subgroup of automorphisms fixing torsion, its fixed field and degree bound,
and shows kernel elements fix roots of unity and rescale theta values uniformly.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.N.NormalCoreTorsionKernelBound
import P.Periods.P.ProportionalAlgebraicThetaValues
import P.AdditionalResults.C.ComplexEmbeddingsAndFixedElements

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

namespace TorsionFieldDescent

section Kernel
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ArithmeticThetaSystem g k Γ)

def kernel (n : ℕ) : Subgroup Γ where
  carrier := {σ | ∀ y, n • y = 0 → X.action σ y = y}
  one_mem' y _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb y hy := by
    calc X.action (a * b) y = X.action a (X.action b y) := by rw [map_mul]; rfl
      _ = y := by rw [hb y hy, ha y hy]
  inv_mem' {a} ha y hy := by
    calc X.action a⁻¹ y = X.action a⁻¹ (X.action a y) := by rw [ha y hy]
      _ = X.action (a⁻¹ * a) y := by rw [map_mul]; rfl
      _ = y := by rw [inv_mul_cancel, map_one]; rfl

end Kernel

variable {K : ComplexSubfield} {e : AlgNumbers →+* ℂ}

def fix_target_keys (e : AlgNumbers →+* ℂ) (H : Subgroup (AbelianVarietyGalois.Invariant2 (e '' K))) : ComplexSubfield where
  carrier := {x | ∀ σ ∈ H, σ.1 (e x) = e x}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb σ hσ := by rw [map_add, map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := by rw [map_zero, map_zero]
  algebraMap_mem' q σ _ := by rw [eq_ratCast (algebraMap ℚ AlgNumbers) q, map_ratCast, map_ratCast]
  inv_mem' a ha σ hσ := by rw [map_inv₀, map_inv₀, ha σ hσ]

theorem mem_fixing_subgroup_iff {S : Set AlgNumbers} {σ : RingAut ℂ} : σ ∈ AbelianVarietyGalois.Invariant2 (e '' S) ↔ ∀ x ∈ S, σ (e x) = e x :=
  Set.forall_mem_image

theorem exists_fixedPoint_of_bounded_orbit {H : Subgroup (AbelianVarietyGalois.Invariant2 (e '' K))} {N : ComplexSubfield} (hKN : K ≤ N)
    (hN : ∀ σ : AbelianVarietyGalois.Invariant2 (e '' K), (∀ x ∈ N, σ.1 (e x) = e x) → σ ∈ H) {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) :
    ∃ x ∈ N, e x = z := by
  obtain ⟨n, hn⟩ := mem_base_of_galois_fixed 1 (N.toSubfield.map e) (x := z) fun σ hσ => by
    have hσ' : ∀ x ∈ N, σ (e x) = e x := fun x hx => hσ _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
    exact hz ⟨σ, mem_fixing_subgroup_iff.2 fun x hx => hσ' x (hKN hx)⟩ (hN _ hσ')
  rw [one_pow, pow_one] at hn
  obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨x, hx, rfl⟩

theorem exists_restricted_action3 (N : ComplexSubfield) [Normal ℚ N] (σ : RingAut ℂ) : ∃ s : N ≃ₐ[ℚ] N, ∀ x : N, σ (e x) = e (s x) := by
  let : Algebra N ℂ := (e.comp (algebraMap N AlgNumbers)).toAlgebra
  have : IsScalarTower ℚ N ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ N),
      map_ratCast, map_ratCast]
  let ϕ : AlgNumbers →ₐ[ℚ] ℂ := ((σ : ℂ →+* ℂ).comp e).toRatAlgHom
  exact ⟨ϕ.restrictNormal' N, fun x => (ϕ.restrictNormal_commutes N x).symm⟩

theorem mem_of_fixes_fixed_field {H : Subgroup (AbelianVarietyGalois.Invariant2 (e '' K))} {N : ComplexSubfield} [Normal ℚ N] [FiniteDimensional ℚ N]
    (hN : ∀ τ : AbelianVarietyGalois.Invariant2 (e '' K), (∀ x ∈ N, τ.1 (e x) = e x) → τ ∈ H) {σ : AbelianVarietyGalois.Invariant2 (e '' K)}
    (hσ : ∀ x ∈ fix_target_keys e H, σ.1 (e x) = e x) : σ ∈ H := by
  let liftedSubgroup : Subgroup (N ≃ₐ[ℚ] N) :=
    { carrier := {s | ∃ τ ∈ H, ∀ x : N, τ.1 (e x) = e (s x)}
      one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
        exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by
          change τ₁.1 (τ₂.1 (e x)) = e (s₁ (s₂ x))
          rw [e₂, e₁]⟩
      inv_mem' := by
        rintro s ⟨τ, h, hTauSpec19⟩
        refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
        change τ.1.symm (e x) = e (s.symm x)
        rw [RingEquiv.symm_apply_eq, hTauSpec19, AlgEquiv.apply_symm_apply] }
  obtain ⟨s, hs⟩ := exists_restricted_action3 (e := e) N σ.1
  have exists_galois_conjugate (x : N) (hx : x ∈ IntermediateField.fixedField liftedSubgroup) : (x : AlgNumbers) ∈ fix_target_keys e H := fun τ hτ => by
    obtain ⟨t, ht⟩ := exists_restricted_action3 (e := e) N τ.1
    rw [ht, (IntermediateField.mem_fixedField_iff _ _).1 hx t ⟨τ, hτ, ht⟩]
  have hsMem : s ∈ liftedSubgroup := by
    rw [← IntermediateField.fixingSubgroup_fixedField liftedSubgroup, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    apply e.injective
    rw [← hs]
    exact hσ _ (exists_galois_conjugate x hx)
  obtain ⟨τ, hτ, hTauSpec19⟩ := hsMem
  have hρ : τ⁻¹ * σ ∈ H := hN _ fun x hx => by
    change τ.1.symm (σ.1 (e x)) = e x
    rw [RingEquiv.symm_apply_eq]
    exact (hs ⟨x, hx⟩).trans (hTauSpec19 ⟨x, hx⟩).symm
  simpa using H.mul_mem hτ hρ

theorem finrank_fixedField_le_mul_index [NumberField K] {H : Subgroup (AbelianVarietyGalois.Invariant2 (e '' K))} (H₀ : H.index ≠ 0) (hKL : K ≤ fix_target_keys e H)
    [FiniteDimensional ℚ (fix_target_keys e H)] : finrank ℚ (fix_target_keys e H) ≤ finrank ℚ K * H.index := by
  have : Finite (AbelianVarietyGalois.Invariant2 (e '' K) ⧸ H) := Nat.finite_of_card_ne_zero H₀
  have : Countable (fix_target_keys e H) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose complexAut hLAux5 using fun φ : fix_target_keys e H →ₐ[ℚ] ℂ => exists_complex_aut_of_embeddings (e.comp (algebraMap (fix_target_keys e H) AlgNumbers)) (φ : _ →+* ℂ)
  choose autOfEmbed hAutSpec2 using fun ψ : K →ₐ[ℚ] ℂ => exists_complex_aut_of_embeddings (e.comp (algebraMap K AlgNumbers)) (ψ : K →+* ℂ)
  let γ (φ : fix_target_keys e H →ₐ[ℚ] ℂ) : AbelianVarietyGalois.Invariant2 (e '' K) :=
    ⟨(autOfEmbed (φ.comp (IntermediateField.inclusion hKL)))⁻¹ * complexAut φ, mem_fixing_subgroup_iff.2 fun x hx => by
      change (autOfEmbed (φ.comp (IntermediateField.inclusion hKL))).symm (complexAut φ (e x)) = e x
      rw [RingEquiv.symm_apply_eq]
      exact (hLAux5 φ ⟨x, hKL hx⟩).trans (hAutSpec2 (φ.comp (IntermediateField.inclusion hKL)) ⟨x, hx⟩).symm⟩
  have inj : Function.Injective fun φ : fix_target_keys e H →ₐ[ℚ] ℂ =>
      (φ.comp (IntermediateField.inclusion hKL), (γ φ : AbelianVarietyGalois.Invariant2 (e '' K) ⧸ H)) := by
    intro φ φ' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [QuotientGroup.eq] at h₂
    have e₁ : ((γ φ)⁻¹ * γ φ').1 = (complexAut φ)⁻¹ * complexAut φ' := by
      simp only [γ, Subgroup.coe_mul, Subgroup.coe_inv, h₁]
      group
    ext x
    have hx := x.2 _ h₂
    rw [e₁] at hx
    change (complexAut φ).symm (complexAut φ' (e x)) = e x at hx
    rw [RingEquiv.symm_apply_eq] at hx
    exact (hLAux5 φ x).symm.trans (hx.symm.trans (hLAux5 φ' x))
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K →ₐ[ℚ] ℂ), AlgHom.card,
    AlgHom.card] at c


section Theta
variable {g M : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g 1 Γ}

theorem fixes_root_of_unity_of_kernel (g₀ : g ≠ 0) (M₀ : M ≠ 0) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    σ.1 (ex (1 / M ^ 2)) = ex (1 / M ^ 2) := by
  have M₁ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  let u : Fin g → ℚ := (M : ℚ)⁻¹ • Pi.single i 1
  have hLatticeMem (m : ℕ) (c : RatCharSpace (Fin g)) (h : m • c ∈ intLattice (Fin g)) : m • c ∈ X.lattice := by
    simpa using X.exponent _ h
  have int (m : ℕ) (j : Fin g) : ∃ z : ℤ, m * (M : ℚ) * u j = z := by
    by_cases h : j = i
    · exact ⟨m, by simp [u, h, M₁]⟩
    · exact ⟨0, by simp [u, h]⟩
  have ha : M • ((u, 0) : RatCharSpace (Fin g)) ∈ X.lattice := hLatticeMem _ _ (LatticeResidues.mem_hom_iff_intertwines.2
    ⟨fun j => (int 1 j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩)
  have hb : M • ((0, u) : RatCharSpace (Fin g)) ∈ X.lattice := hLatticeMem _ _ (LatticeResidues.mem_hom_iff_intertwines.2
    ⟨fun _ => ⟨0, by simp⟩, fun j => (int 1 j).imp fun z hz => by simpa using hz⟩)
  have mv (c : RatCharSpace (Fin g)) (hc : M ^ 3 • c ∈ intLattice (Fin g)) : HasLabelSymmetry (X.action σ) (2 * M) c c := by
    refine hσ _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    convert hLatticeMem _ _ hc using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
  have hu (j : Fin g) : ∃ z : ℤ, ((M ^ 3 : ℕ) : ℚ) * u j = z := (int (M ^ 2) j).imp fun z hz => by
    rw [← hz]; push_cast; ring
  have p := galois_exp_symp (X := X) (σ := σ) M₀ ha hb
    (mv _ (LatticeResidues.mem_hom_iff_intertwines.2 ⟨fun j => (hu j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩))
    (mv _ (LatticeResidues.mem_hom_iff_intertwines.2 ⟨fun _ => ⟨0, by simp⟩, fun j => (hu j).imp fun z hz => by simpa using hz⟩))
  have s : ((hyPolar ((u, 0) : RatCharSpace (Fin g)) (0, u) : ℚ) : ℂ) = 1 / M ^ 2 := by
    simp [hyPolar, u, i]
    ring
  rwa [s] at p

theorem theta_scaled_by_common_factor (M₀ : M ≠ 0) (hM : Even M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    ∃ μ : ℂ, ∀ b, σ.1 (thetaNullValue M X.Ω b) = μ * thetaNullValue M X.Ω b := by
  obtain ⟨d, -, hd⟩ := exists_eigenvalue_of_fixing_torsion (X := X) (σ := σ) M₀ hM fun y hy => hσ y (by
    rwa [show 2 * (M ^ 2 * 1 ^ 2) ^ 2 = 2 * M ^ 4 by ring] at hy)
  refine ⟨d, fun b => ?_⟩
  obtain ⟨n, -, hn⟩ := hd _ (NormalTorsionKernel.torsion_char_integral_pairing M₀ b) 0
  have h := hn 0 (by simp [HasLabelSymmetry])
  have e₀ : scaledTranslatedTheta X.Ω M (hpq2 b) (withTensor 0) = thetaNullValue M X.Ω b := by
    rw [← NormalTorsionKernel.scaled_theta_eq_coord_index (X := X)]
    simp [scaledThetaCoordinate, withTensor, theta_const_eq_translate X.siegelProof, translateWitt, thetaNullValue, ← Pi.zero_def, Prod.mk_zero_zero, sym_zero_right, PiIExponential.ex_zero]
  rw [← e₀]
  simpa using h

theorem cancels_on_steps_of_kernel (hM : 4 ∣ M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) : X.CancelsOnSteps σ (scaledThetaCoordinate 4 X.Ω) := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨d, d₀, hd⟩ := exists_eigenvalue_of_fixing_torsion (X := X) (σ := σ) (r := 4) (by norm_num) ⟨2, rfl⟩
    fun y hy => hσ y (by rw [show 2 * (4 * m) ^ 4 = m ^ 4 * (2 * (4 ^ 2 * 1 ^ 2) ^ 2) by ring, mul_smul, hy, smul_zero])
  exact ⟨d, d₀, fun b => by rw [NormalTorsionKernel.scaled_theta_eq_coord_index (X := X)]; exact hd _ (NormalTorsionKernel.torsion_char_integral_pairing (by norm_num) b)⟩

end Theta

end TorsionFieldDescent

open TorsionFieldDescent in
theorem torsion_field_descent_holds : TorsionFieldDescentStatement := by
  intro K _ e G M W G₀ M₀ hM hW
  set H := kernel W (2 * M ^ 4)
  obtain ⟨H₁, hIndexNe, hHSub, hHSpec8⟩ := NormalTorsionKernel.exists_subgroup_fixing_torsion W (n := 2 * M ^ 4) (by positivity)
  have le₁ : H₁ ≤ H := fun σ hσ => hHSpec8 σ hσ
  have H₀ : H.index ≠ 0 := ne_zero_of_dvd_ne_zero hIndexNe (Subgroup.index_dvd_of_le le₁)
  have bound : H.index ≤ fixedClassDegreeFactorial G 1 M := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero hIndexNe) (Subgroup.index_dvd_of_le le₁)).trans (hHSub.trans_eq ?_)
    unfold fixedClassDegreeFactorial
    congr 3
    ring
  obtain ⟨Z, hZSpec⟩ := hW (2 * M ^ 4) (by positivity)
  let F : ComplexSubfield := K ⊔ IntermediateField.adjoin ℚ (Z : Set AlgNumbers)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Z : Set AlgNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let N : ComplexSubfield := IntermediateField.normalClosure ℚ F AlgNumbers
  have adGraphBound : F ≤ N := IntermediateField.le_normalClosure F
  have hKLeN : K ≤ N := le_sup_left.trans adGraphBound
  have hN (σ : AbelianVarietyGalois.Invariant2 (e '' K)) (hσ : ∀ x ∈ N, σ.1 (e x) = e x) : σ ∈ H :=
    hZSpec σ fun z hz => hσ z (adGraphBound (le_sup_right (a := K) (IntermediateField.subset_adjoin ℚ _ hz)))
  set L := fix_target_keys e H
  have hKLeL : K ≤ L := fun x hx σ _ => mem_fixing_subgroup_iff.1 σ.2 x hx
  have hLLeN : L ≤ N := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := exists_fixedPoint_of_bounded_orbit hKLeN hN (z := e x) hx
    exact e.injective hyx ▸ hy
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hLLeN).toLinearMap (IntermediateField.inclusion hLLeN).injective
  have : NumberField L := {}
  have hFixedMem {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) : z ∈ (e.comp (algebraMap L AlgNumbers)).range := by
    obtain ⟨x, -, rfl⟩ := exists_fixedPoint_of_bounded_orbit hKLeN hN hz
    exact ⟨⟨x, hz⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := hFixedMem fun σ hσ => fixes_root_of_unity_of_kernel G₀ M₀ hσ
  have hM₂ : Even M := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hM)
  obtain ⟨y, hy⟩ := HeightComparison3.exists_proportional_of_scalar_action (H.map (AbelianVarietyGalois.Invariant2 (e '' K)).subtype) (e.comp (algebraMap L AlgNumbers))
    (fun z hz => hFixedMem fun σ hσ => hz _ (Subgroup.mem_map_of_mem _ hσ)) (thetaNullValue M W.Ω) fun σ hσ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
      exact theta_scaled_by_common_factor M₀ hM₂ hτ
  refine ⟨L, ‹_›, ⟨W.Ω, e.comp (algebraMap L AlgNumbers), y, W.siegelProof, ⟨ζ, hζ⟩, hy⟩, hKLeL,
    (finrank_fixedField_le_mul_index H₀ hKLeL).trans (Nat.mul_le_mul_left _ bound), rfl, rfl, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact cancels_on_steps_of_kernel hM (mem_of_fixes_fixed_field hN (mem_fixing_subgroup_iff.1 hσ))
  · exact mem_fixing_subgroup_iff.2 fun x hx => hx σ hσ


end PeriodLatticeRealization.UniformExplicitBoundsForm
