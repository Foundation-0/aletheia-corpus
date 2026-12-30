module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

private theorem mem_range_algebraMap_of_genus_zero {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic 0 M) L →ₐ[L] F)
    (k : thetaFunctionField hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : thetaFunctionField hM ρ ≤ ⊥ := by
    unfold thetaFunctionField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Characteristic 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem isAlgebraic_of_genus_zero {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic 0 M) L →ₐ[L] F)
    (k : thetaFunctionField hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := mem_range_algebraMap_of_genus_zero hM ρ k
  have hk : k = algebraMap L (thetaFunctionField hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem twistedThetaValue_ne_zero {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : Characteristic 0 M ≃ Characteristic 0 M)
    (ε : Characteristic 0 M → ℂ) (hker : RingHom.ker ρ = twistedThetaRelations L s τ M σ ε)
    (P : MvPolynomial (Characteristic 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    twistedThetaValue s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, hker, twistedThetaRelations, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem thetaRealize_ne_zero {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : Characteristic 0 M ≃ Characteristic 0 M)
    (ε : Characteristic 0 M → ℂ) (hker : RingHom.ker ρ = twistedThetaRelations L s τ M σ ε)
    (k : thetaFunctionField hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    thetaRealize s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := mem_range_algebraMap_of_genus_zero hM ρ k
  have hex : ∃ PQ : MvPolynomial (Characteristic 0 M) L × MvPolynomial (Characteristic 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [thetaRealize, hex, ↓reduceDIte]
  obtain ⟨hQ, hkPQ⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at hkPQ
    exact hk (Subtype.ext hkPQ)
  exact div_ne_zero (twistedThetaValue_ne_zero ρ s τ σ ε hker _ hP z)
    (twistedThetaValue_ne_zero ρ s τ σ ε hker _ hQ z)

public theorem realizeIndependentAtZero_holds : RealizeIndependentAtZero := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ hker n r c hc hae
  refine (?_ : ∃ e : Fin n → thetaFunctionField hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => isAlgebraic_of_genus_zero hM ρ (e j), he⟩
  by_cases hzero : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := hzero
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : thetaFunctionField hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at hzero
  match n, r, c, hc, hae, hzero with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, hzero =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (thetaRealize_ne_zero hM ρ s τ' σ ε hker (r 0) (hzero 0) z) hz
  | m + 2, r, _, _, _, hzero =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => hzero 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end AbcNumberFields.ThetaHeights
