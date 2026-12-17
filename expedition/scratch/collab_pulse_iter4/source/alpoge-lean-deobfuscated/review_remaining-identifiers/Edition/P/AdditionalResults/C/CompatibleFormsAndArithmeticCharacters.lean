/- Reading edition
Constructs forms compatible with complex structures and arithmetic actions over number
fields and shows that the character values form compatible systems of residues.
-/

import P.AdditionalResults.A.AnalyticFrameRealizationStatements
import P.AdditionalResults.P.PolarizationAveragingAndCyclotomicCoherence
import P.Periods.C.CyclotomicCompatibilityOfPeriodForms
import P.Periods.C.CyclotomicAndPeriodGaloisActions

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.ArithmeticCompatibleForms
open Matrix PeriodLatticeRealization

theorem exists_complex_compatible_form {K : AbelianVarietyGalois.ComplexSubfield} {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AbelianVarietyGalois.AlgNumbers →+* ℂ} {g : ℕ} (F : UniformizationData A e g) :
    ∃ E, IsPolarizationForm F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : Hypotheses.IsNormalizedExponential (X := diagonalEqualizer.stepFiber.model5 A) F.parameter F.exp := ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
  obtain ⟨H, h1, h2⟩ := ThetaArithmetic.T.exists_posDef_integral_on_kernel (B := diagonalEqualizer.stepFiber.model5 A) x (Hypotheses.exponential_kernel_is_lattice K (diagonalEqualizer.stepFiber.model5 A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := exists_riemann_form h1 F.periodLattice4.1 F.periodLattice4.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem mem_hom_iff_intertwines {K : AbelianVarietyGalois.ComplexSubfield} {χ : AbelianVarietyGalois.absoluteGaloisGroup K →* ProfiniteIntegers2} (h : IsCyclotomicCharacter χ) (s : AbelianVarietyGalois.absoluteGaloisGroup K) : χ s ∈ ProfiniteIntegers := by
  simp only [ProfiniteIntegers, Subring.mem_iInf]
  exact fun N N' d => action_entry_compatible s.1 (χ s) (h s) N N' d

theorem inv2 {K : AbelianVarietyGalois.ComplexSubfield} [NumberField K] {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AbelianVarietyGalois.AlgNumbers →+* ℂ} {g : ℕ}
    (F : UniformizationData A e g) {χ : AbelianVarietyGalois.absoluteGaloisGroup K →* ProfiniteIntegers2} (h : IsCyclotomicCharacter χ) :
    ∃ E, IsPositiveAlternatingForm F.complex E ∧ ∀ s, ScalesPolarization (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := exists_complex_compatible_form F
  obtain ⟨c1, c2⟩ := polarized_period_galois_compat K A e g F χ h E 0 hE
  let v : ProfiniteIntegers2 →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine left_common_of_level_four_rigidity F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (IsPositiveAlternatingForm F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (domainActionMatrix_add (R := ℝ) a b)).mpr this

end TorsionPoints2.P.ArithmeticCompatibleForms

open TorsionPoints2.P.ArithmeticCompatibleForms Matrix in
theorem TorsionPoints2.P.right_base_of_compatible_forms (_ : TorsionPoints2.ProfiniteIntegerLaws) : TorsionPoints2.CommonCharacterForRealizedForms := by
  intro K _
  obtain ⟨χ, h⟩ := PeriodLatticeRealization.exists_cyclotomic_character K
  refine ⟨fun s => ⟨χ (TorsionPoints2.toAbelianVarietyGaloisGroup s), mem_hom_iff_intertwines h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := inv2 F h
  refine ⟨E, by rw [hj]; exact sq_relation F.periodLattice4.1 F.periodLattice4.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (TorsionPoints2.toAbelianVarietyGaloisGroup s))ᵀ * E.map (↑) * F.law (TorsionPoints2.toAbelianVarietyGaloisGroup s) = χ (TorsionPoints2.toAbelianVarietyGaloisGroup s) • E.map (↑) := c (TorsionPoints2.toAbelianVarietyGaloisGroup s)
  rw [← hl] at k
  have z : (TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers E).map TorsionPoints2.ProfiniteIntegers.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast TorsionPoints2.ProfiniteIntegers.subtype (E i l)
  apply Matrix.map_injective (f := TorsionPoints2.ProfiniteIntegers.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
