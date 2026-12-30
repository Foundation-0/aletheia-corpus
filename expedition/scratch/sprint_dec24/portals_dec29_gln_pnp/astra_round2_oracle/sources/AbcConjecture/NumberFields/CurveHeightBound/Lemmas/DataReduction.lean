import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations
open AbcFoundations.JetTheory (Kb)

def dataConst (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem isHomogeneous_of_map_injective {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem IsMonicWeightedForm.form_map {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : IsMonicWeightedForm a N G) (φ : R →+* K) : Form a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem reduceAt_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (Kb p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduceAt σ G = G.map (MvPolynomial.map (wittReduction.comp σ)) := by
  rw [reduceAt, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem dataReduction_of {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : GcdReduction cg) (hi : IrrReduction ci) :
    DataReduction (dataConst cg ci) := by
  intro a N d F _ _ hd Gi α₁ β₁ lam₁ Λ hΛ hFR hDat h01 hcG hcα hcβ hcl
  obtain ⟨Eg, hEg, hlEg, hEgp⟩ := hg a N d F hd Gi α₁ β₁ lam₁ Λ hΛ hFR hDat h01 hcG hcα hcβ hcl
  obtain ⟨Ei, hEi, hlEi, hEip⟩ := hi a N d F hd Gi α₁ β₁ lam₁ Λ hΛ hFR hDat h01 hcG
  refine ⟨Eg * Ei, mul_ne_zero hEg hEi, ?_, fun p _ σ hpE hkp => ?_⟩
  · calc lp (Eg * Ei) ≤ lp Eg + lp Ei := UniformInequality.lp_mul_le _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add hlEg hlEi
      _ = (dataConst cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [dataConst, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ Eg := fun h => hpE (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => hpE (dvd_mul_of_dvd_right h Eg)
    have hlam : lam₁.IsHomogeneous (a - 1) :=
      isHomogeneous_of_map_injective (IsFractionRing.injective (𝓞 F) F) hDat.dataLamIsHomogeneous
    refine ⟨hDat.a1, hDat.N2, ?_, hlam.map _, hEip p σ hpi hkp, hEgp p σ hpg hkp⟩
    rw [reduceAt_eq_map]
    exact hFR.form_map _

end AbcNumberFields.D
