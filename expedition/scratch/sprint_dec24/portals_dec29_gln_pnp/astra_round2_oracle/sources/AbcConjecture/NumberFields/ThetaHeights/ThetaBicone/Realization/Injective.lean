module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ArchimedeanNorm.Analytic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem exists_quotient_of_mem_thetaFunctionField {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (k : thetaFunctionField hM ρ) :
    ∃ PQ : MvPolynomial (Characteristic g M) L × MvPolynomial (Characteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : thetaFunctionField hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  have hrange : Algebra.adjoin L (Set.range ρ) = ρ.range := by
    rw [← AlgHom.coe_range, Algebra.adjoin_eq]
  obtain ⟨r, hr, s, hs, hk⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle k.2)
  rw [hrange] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : ρ Q = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hk, hQ]
  · exact ⟨(P, Q), hQ, hk⟩

private theorem eval₂Hom_apply_eq_twistedThetaValue {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => thetaFunction M τ z c) P z =
      twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaFunction M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [twistedThetaValue, Equiv.refl_apply, one_mul]
  rfl

private theorem continuous_twistedThetaValue {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (P : MvPolynomial (Characteristic g M) L) :
    Continuous (twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : Characteristic g M => (1 : ℂ) * thetaFunction M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (ArchSqNormAnalytic.differentiable_thetaFunction hτ.2 c).continuous
  have h : twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * thetaFunction M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem realizeInjective_holds : RealizeInjective := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := exists_quotient_of_mem_thetaFunctionField hM ρ k
  obtain ⟨hQ, hkPQ⟩ := hex.choose_spec
  simp only [thetaRealize, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) P z *
      twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (continuous_twistedThetaValue i hτ P).mul (continuous_twistedThetaValue i hτ Q)
  have hae : (fun z => twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) P z *
      twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have hzero := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ thetaRelations L i τ M := by
    rw [thetaRelations, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, eval₂Hom_apply_eq_twistedThetaValue,
      eval₂Hom_apply_eq_twistedThetaValue]
    exact congrFun hzero z
  rw [IsThetaCone] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [hkPQ, hP, zero_div]
  rfl

end AbcNumberFields.ThetaHeights
