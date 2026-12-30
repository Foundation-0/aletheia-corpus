module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval₂Hom_twisted_apply {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (R : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * thetaFunction M τ w (σ c)) R z = twistedThetaValue s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [twistedThetaValue]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [twistedThetaValue, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [twistedThetaValue, eval₂_mul]

private lemma mem_twistedThetaRelations_iff {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (R : MvPolynomial (Characteristic g M) L) :
    R ∈ twistedThetaRelations L s τ M σ ε ↔ ∀ z, twistedThetaValue s τ σ ε R z = 0 := by
  rw [twistedThetaRelations, RingHom.mem_ker, funext_iff]
  simp only [eval₂Hom_twisted_apply, Pi.zero_apply]

private lemma twistedThetaValue_analyticOnNhd (hAn : ThetaAnalytic) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (R : MvPolynomial (Characteristic g M) L) :
    AnalyticOnNhd ℂ (twistedThetaValue s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : twistedThetaValue s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [twistedThetaValue]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : twistedThetaValue s τ σ ε (p + q) =
        fun z => twistedThetaValue s τ σ ε p z + twistedThetaValue s τ σ ε q z := by
      funext z; simp [twistedThetaValue, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : twistedThetaValue s τ σ ε (p * X c) =
        fun z => twistedThetaValue s τ σ ε p z * (ε c * thetaFunction M τ z (σ c)) := by
      funext z; simp [twistedThetaValue, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem realizeTwistedAeOf_holds : RealizeTwistedAeOf := by
  intro hAn hNull g M L _ F _ _ ρ s τ' σ ε hτ' _ hker P Q hQ
  set v := twistedThetaValue s τ' σ ε with hv
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have hne : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, hker, mem_twistedThetaRelations_iff]
      exact h
    have hnull := hNull g (v R) (twistedThetaValue_analyticOnNhd hAn s hτ' σ ε R) hne
    rw [ae_iff]
    simpa only [not_not] using hnull
  have hex : ∃ PQ : MvPolynomial (Characteristic g M) L × MvPolynomial (Characteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨hQ₀, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have hreal : thetaRealize s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [thetaRealize, hex, ↓reduceDIte]
    rfl
  have hcross : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ twistedThetaRelations L s τ' M σ ε := by
      rw [← hker, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ hQ₀).mp hPQ
    intro z
    have h := (mem_twistedThetaRelations_iff s τ' σ ε _).mp hmem z
    simp only [hv, twistedThetaValue, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (twistedThetaValue_analyticOnNhd hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with hUdef
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have hUae : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ hQ₀)
  have hon : ∀ z ∈ U, thetaRealize s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [hreal]
    exact (div_eq_div_iff hz.2 hz.1).mpr (hcross z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [hUae] with z hz
    exact hon z hz
  · filter_upwards [hUae] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end AbcNumberFields.ThetaHeights
