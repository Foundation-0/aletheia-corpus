/- Reading edition
Builds by induction on the number of parameters a tower of fields with specializations
sending generic parameters to rational values and lifting simple roots, using Hensel
lifting in power series.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.I.InjectivePowerSeriesShift
import P.Arithmetic.L.LaurentSeriesPointExtension

noncomputable section

open Polynomial ArithmeticCore.V

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization

theorem exists_powerSeries_root_of_simple {K : Type} [Field K] (f : (PowerSeries K)[X]) (hf : f.Monic) (a₀ : K)
    (h₀ : (f.map PowerSeries.constantCoeff).eval a₀ = 0)
    (h₁ : (f.map PowerSeries.constantCoeff).derivative.eval a₀ ≠ 0) :
    ∃ a : PowerSeries K, f.IsRoot a ∧ PowerSeries.constantCoeff a = a₀ := by
  have key : ∀ g : (PowerSeries K)[X],
      PowerSeries.constantCoeff (g.eval (PowerSeries.C a₀)) = (g.map PowerSeries.constantCoeff).eval a₀ := by
    intro g
    rw [eval_map, ← PowerSeries.constantCoeff_C a₀, eval₂_hom, PowerSeries.constantCoeff_C]
  obtain ⟨a, ha, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f hf
    (PowerSeries.C a₀) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, key, h₀]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, key, ← derivative_map]
      exact h₁.isUnit)
  refine ⟨a, ha, ?_⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hmem
  exact hmem

theorem val_eq_map_of_mem {K E : Type} [Field K] [Field E] (z : RationalPoint2 K E) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

theorem eval_map_mem_and_val {K E : Type} [Field K] [Field E] [CharZero E] {k : ℕ} (z : RationalPoint2 K E)
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (t₀ : Fin k → ℚ)
    (hψ : ∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E))
    (Q : (MvPolynomial (Fin k) ℚ)[X]) {ρ : K} (hρ : ρ ∈ z.A) :
    (Q.map ψ).eval ρ ∈ z.A ∧ z.val ((Q.map ψ).eval ρ) = aeval (z.val ρ) (Q.map (MvPolynomial.eval t₀)) := by
  let psiA : MvPolynomial (Fin k) ℚ →+* z.A := ψ.codRestrict z.A fun p => (hψ p).1
  have hφ : z.φ.comp psiA = (algebraMap ℚ E).comp (MvPolynomial.eval t₀) := by
    refine RingHom.ext fun p => ?_
    have := (hψ p).2
    rw [val_eq_map_of_mem z (hψ _).1] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, eq_ratCast (algebraMap ℚ E)]
    exact this
  have e1 : (Q.map ψ).eval ρ = ((Q.map psiA).eval ⟨ρ, hρ⟩ : z.A) := by
    rw [eval_map, eval_map, ← Subring.coe_subtype, hom_eval₂]
    rfl
  refine ⟨e1 ▸ SetLike.coe_mem _, ?_⟩
  rw [e1, val_eq_map_of_mem z (SetLike.coe_mem _), val_eq_map_of_mem z hρ, aeval_def, eval₂_map, eval_map, Subtype.coe_eta,
    hom_eval₂, hφ]

def specializeFirstVar {k : ℕ} (a : ℚ) : MvPolynomial (Fin (k + 1)) ℚ →+* MvPolynomial (Fin k) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C a) MvPolynomial.X)

private theorem constantCoeff_comp_shift {K : Type} [Field K] [CharZero K] {k : ℕ}
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    PowerSeries.constantCoeff.comp (shift ψ a) = ψ.comp (specializeFirstVar a) := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, shift_C, PowerSeries.constantCoeff_C, specializeFirstVar, MvPolynomial.eval₂Hom_C]
    exact eq_ratCast (algebraMap ℚ K) q ▸ (eq_ratCast (ψ.comp MvPolynomial.C) q).symm
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [RingHom.comp_apply, shift_X_zero, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        add_zero, specializeFirstVar, MvPolynomial.eval₂Hom_X', Fin.cons_zero]
      exact eq_ratCast (algebraMap ℚ K) _ ▸ (eq_ratCast (ψ.comp MvPolynomial.C) _).symm
    · simp [specializeFirstVar]

private theorem eval_comp_specializeFirst {k : ℕ} (t₀ : Fin (k + 1) → ℚ) :
    (MvPolynomial.eval (t₀ ∘ Fin.succ)).comp (specializeFirstVar (t₀ 0)) = MvPolynomial.eval t₀ := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp [specializeFirstVar]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [specializeFirstVar]
    · simp [specializeFirstVar]

theorem expTower (E : Type) [Field E] [CharZero E] : ∀ (k : ℕ) (t₀ : Fin k → ℚ),
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (z : RationalPoint2 K E) (ψ : MvPolynomial (Fin k) ℚ →+* K),
      IsFieldPlace z ∧ Function.Injective ψ ∧ (∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E)) ∧
      ∀ (Q : (MvPolynomial (Fin k) ℚ)[X]) (alpha6 : E), Q.Monic → aeval alpha6 (Q.map (MvPolynomial.eval t₀)) = 0 →
        aeval alpha6 (Q.map (MvPolynomial.eval t₀)).derivative ≠ 0 →
          ∃ ρ ∈ z.A, (Q.map ψ).IsRoot ρ ∧ z.val ρ = alpha6
  | 0, t₀ => by
    let z : RationalPoint2 E E := ⟨⊤, (⊤ : Subring E).subtype⟩
    have hVal : ∀ y, z.val y = y := fun y => by simp [RationalPoint2.val, z]
    refine ⟨E, inferInstance, inferInstance, z, (algebraMap ℚ E).comp (MvPolynomial.eval t₀),
      fun a => Or.inl (Subring.mem_top a), ?_, fun p => ⟨Subring.mem_top _, by simp [hVal, eq_ratCast]⟩, ?_⟩
    · intro p q h
      have h' : MvPolynomial.eval t₀ p = MvPolynomial.eval t₀ q := (algebraMap ℚ E).injective h
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q] at h' ⊢
      simp only [MvPolynomial.eval_C] at h'
      rw [h']
    · intro Q alpha6 _ h₀ _
      refine ⟨alpha6, Subring.mem_top _, ?_, hVal alpha6⟩
      rw [IsRoot, ← map_map, eval_map, ← aeval_def, h₀]
  | k + 1, t₀ => by
    obtain ⟨K, _, _, z, ψ, hz, hzSpec, hψ, hLift⟩ := expTower E k (t₀ ∘ Fin.succ)
    obtain ⟨z', hz', hlift⟩ := exists_laurent_series_extension z hz
    have hcs := constantCoeff_comp_shift ψ (t₀ 0)
    have hShift := eval_comp_specializeFirst t₀
    have hcc : ∀ p, PowerSeries.constantCoeff (shift ψ (t₀ 0) p) = ψ (specializeFirstVar (t₀ 0) p) :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* K => f p) hcs
    have hEvalShift : ∀ p, MvPolynomial.eval (t₀ ∘ Fin.succ) (specializeFirstVar (t₀ 0) p) = MvPolynomial.eval t₀ p :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* ℚ => f p) hShift
    have : CharZero (LaurentSeries K) :=
      charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
    refine ⟨LaurentSeries K, inferInstance, this, z', (HahnSeries.ofPowerSeries ℤ K).comp (shift ψ (t₀ 0)), hz',
      (HahnSeries.ofPowerSeries_injective).comp (shift_injective5 ψ hzSpec _), fun p => ?_, ?_⟩
    · have hm : PowerSeries.constantCoeff (shift ψ (t₀ 0) p) ∈ z.A := (hcc p).symm ▸ (hψ _).1
      refine ⟨(hlift _ hm).1, ?_⟩
      rw [RingHom.comp_apply, (hlift _ hm).2, hcc, (hψ _).2, hEvalShift]
    · intro Q alpha6 hQ h₀ h₁
      have hMapEval : (Q.map (specializeFirstVar (t₀ 0))).map (MvPolynomial.eval (t₀ ∘ Fin.succ)) = Q.map (MvPolynomial.eval t₀) := by
        rw [map_map, hShift]
      obtain ⟨ρ', hRhoPrime3, hRhoSpec, hRhoPrimeSpec⟩ := hLift (Q.map (specializeFirstVar (t₀ 0))) alpha6 (hQ.map _) (by rwa [hMapEval]) (by rwa [hMapEval])
      have hf : (Q.map (shift ψ (t₀ 0))).map PowerSeries.constantCoeff = (Q.map (specializeFirstVar (t₀ 0))).map ψ := by
        rw [map_map, map_map, hcs]
      have hd := eval_map_mem_and_val z ψ (t₀ ∘ Fin.succ) hψ (Q.map (specializeFirstVar (t₀ 0))).derivative hRhoPrime3
      simp only [← derivative_map] at hd
      rw [hRhoPrimeSpec, hMapEval] at hd
      obtain ⟨a, ha, ha0⟩ := exists_powerSeries_root_of_simple (Q.map (shift ψ (t₀ 0))) (hQ.map _) ρ'
        (by rw [hf]; exact hRhoSpec) (by
          rw [hf]
          intro h0
          rw [h0] at hd
          exact h₁ (hd.2.symm.trans (by rw [val_eq_map_of_mem z (Subring.zero_mem _)]; exact map_zero z.φ)))
      have hm : PowerSeries.constantCoeff a ∈ z.A := ha0 ▸ hRhoPrime3
      refine ⟨(a : LaurentSeries K), (hlift a hm).1, ?_, by rw [(hlift a hm).2, ha0, hRhoPrimeSpec]⟩
      rw [IsRoot, ← map_map, eval_map, eval₂_hom]
      rw [IsRoot] at ha
      rw [ha, map_zero]

end ArithmeticCore.ImportedLogarithmicSpecialAck.HenselSpecialization
