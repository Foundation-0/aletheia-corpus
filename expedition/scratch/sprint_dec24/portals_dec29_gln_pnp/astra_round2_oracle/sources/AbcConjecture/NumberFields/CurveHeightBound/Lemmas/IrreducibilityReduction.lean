import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.RuppertKernel
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.DehomogenisationIrreducible
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.DataReduction

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations
open AbcFoundations.JetTheory (Kb)

def irrConst (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + ruppertCols a N) *
      (irrSizeConst a N + (3 * N + 1) * (3 * a * N + 1) + ruppertCols a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + sylvesterCols a N) *
      (irrSizeConst a N + (2 * N + 1) * (2 * a * N + 1) + sylvesterCols a N + 3)

theorem dehomogeniseOverRing_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    dehomogeniseOverRing (G.map (MvPolynomial.map φ)) = (dehomogeniseOverRing G).map (mapRingHom φ) := by
  unfold dehomogeniseOverRing
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem dehomogenise_monic_degree_weight {K : Type} [Field K] {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) :
    (dehomogenise₂ G).Monic ∧ (dehomogenise₂ G).natDegree = N ∧ DegBox N (a * N) (dehomogenise₂ G) ∧ HasWeightedDegreeLE a (a * N : ℕ) (dehomogenise₂ G) := by
  have hc : ∀ i, (dehomogenise₂ G).coeff i ≠ 0 → i ≤ N ∧ ((dehomogenise₂ G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have hiN : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_dehomogenise hG]; omega))
    exact ⟨hiN, by rw [coeff_dehomogenise]; exact natDegree_dehomogeniseForm_le (hG.hom i hiN)⟩
  refine ⟨monic_dehomogenise hG, natDegree_dehomogenise hG, ⟨(natDegree_dehomogenise hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (dehomogenise₂ G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((dehomogenise₂ G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem le_degreeConstant {a N d : ℕ} (ha : 1 ≤ a) : N ≤ kD a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold kD kP
  nlinarith

theorem rank_bound_le (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem form_map_field {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) :
    Form a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem irrReduction_of (hb : IrrBox) (hs : IrrSize) (hr : RankReduction) (hk : KernelCharZero) (hw : WeightOfFactor) :
    IrrReduction irrConst := by
  have h0 := irrCharZero_of
  have hp := irrCharP_of
  intro a N d F _ _ hd Gi α₁ β₁ lam₁ Λ hΛ hFR hDat h01 hcG
  have hN1 : 1 ≤ N := by have := hDat.N2; omega
  have hC : 1 ≤ irrSizeConst a N := Nat.succ_le_of_lt (by unfold irrSizeConst; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (irrSizeConst a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ irrSizeConst a N); linarith
  obtain ⟨szR, szS⟩ := hs a N F Gi Λ hΛ hFR hcG
  obtain ⟨ER, hER0, hlER, hERr⟩ := hr d F hd _ _ (ruppertMat a N (dehomogeniseOverRing Gi)) _ hl szR
  obtain ⟨ES, hES0, hlES, hESr⟩ := hr d F hd _ _ (sylvesterMat a N (dehomogeniseOverRing Gi)) _ hl szS
  have hFform : Form a N (toFieldPoly Gi) := hFR.form_map (algebraMap (𝓞 F) F)
  have hGF : (dehomogeniseOverRing Gi).map (mapRingHom (algebraMap (𝓞 F) F)) = dehomogenise₂ (toFieldPoly Gi) := (dehomogeniseOverRing_map _ Gi).symm
  obtain ⟨hmF, hnF, hbF, -⟩ := dehomogenise_monic_degree_weight hFform
  have hform3 := form_map_field (algebraMap F (AlgebraicClosure F)) hFform
  have hirrD := irreducible_dehomogenise hform3 hDat.irr
  have hdehF : dehomogenise₂ ((toFieldPoly Gi).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (dehomogenise₂ (toFieldPoly Gi)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := dehomogeniseOverRing_map _ _
  rw [hdehF] at hirrD
  obtain ⟨hRuF, hSyF⟩ := h0 hk F N (dehomogenise₂ (toFieldPoly Gi)) hmF hnF hN1 hirrD
  obtain ⟨cR1, -, cS1, -⟩ := hb a N (𝓞 F) (dehomogeniseOverRing Gi) F (algebraMap (𝓞 F) F) hN1 (by rw [hGF]; exact hbF)
  rw [hGF] at cR1 cS1
  have rkR := cR1 fun u w hu _ hR => hRuF u w hu.1 hR
  have rkS := cS1 fun x y _ hy hxy => hSyF x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨ER * ES, mul_ne_zero hER0 hES0, ?_, ?_⟩
  · calc lp (ER * ES) ≤ lp ER + lp ES := UniformInequality.lp_mul_le _ _
      _ ≤ _ := add_le_add (hlER.trans (rank_bound_le _ _ _ _ Λ hΛ hC)) (hlES.trans (rank_bound_le _ _ _ _ Λ hΛ hC))
      _ = (irrConst a N d : ℝ) * (1 + Λ) := by unfold irrConst; push_cast; ring
  · intro p _ σ hpE hkp
    have hEK : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : Kb p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (Kb p) p E).mp h)
    have rR := hERr (Kb p) (wittReduction.comp σ) (hEK ER fun h => hpE (dvd_mul_of_dvd_left h ES))
    have rS := hESr (Kb p) (wittReduction.comp σ) (hEK ES fun h => hpE (dvd_mul_of_dvd_right h ER))
    have hform_p : Form a N (reduceAt σ Gi) := by rw [reduceAt_eq_map]; exact hFR.form_map _
    have hGp : (dehomogeniseOverRing Gi).map (mapRingHom (wittReduction.comp σ)) = dehomogenise₂ (reduceAt σ Gi) := by
      rw [reduceAt_eq_map]; exact (dehomogeniseOverRing_map _ Gi).symm
    obtain ⟨-, hnp, hbp, hwp⟩ := dehomogenise_monic_degree_weight hform_p
    obtain ⟨-, cR2, -, cS2⟩ := hb a N (𝓞 F) (dehomogeniseOverRing Gi) (Kb p) (wittReduction.comp σ) hN1 (by rw [hGp]; exact hbp)
    rw [hGp] at cR2 cS2
    have hNp : N < p := lt_of_le_of_lt (le_degreeConstant hDat.a1) hkp
    by_contra hni
    rw [hform_p.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hni fun h1 => by
      have := hform_p.deg; rw [h1, natDegree_one] at this; omega
    have hfac : dehomogenise₂ (reduceAt σ Gi) = dehomogenise₂ f * dehomogenise₂ g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨hg0', hcase⟩ := hp hw (Kb p) p a N _ (dehomogenise₂ f) (dehomogenise₂ g) hfac (hf.map _) (hg.map _)
      (by unfold dehomogenise₂; rw [hf.natDegree_map]; omega) (by unfold dehomogenise₂; rw [hg.natDegree_map]; omega) hnp hNp hwp
    rcases hcase with ⟨u, w, hu, hw', hR, hne⟩ | ⟨x, y, hx, hy, hxy, hne⟩
    · have := cR2 hg0' u w hu hw' hR hne; omega
    · have := cS2 x y hx hy hxy hne; omega

end AbcNumberFields.D
