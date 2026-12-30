module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Rationality
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.DenseOffDiscriminant

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma eval_aeval_coord (𝒢 : GraphData ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coords x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, GraphData.coords]

private lemma eval_eval₂_aeval_coord (𝒢 : GraphData ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = evalPair E (𝒢.coords x) (eval x q) := by
  rw [evalPair, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.coords x) from
      RingHom.ext fun R => eval_aeval_coord 𝒢 x R]

private lemma mem_of_vanish_on_zeroLocus [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma exists_monic_eval₂_mem [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : GraphData ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, evalPair E (𝒢.coords x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have hmk : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hEm, hE⟩ := hint i
    refine ⟨E, hEm, ?_⟩
    rw [← Polynomial.aeval_def, hmk, Ideal.Quotient.eq_zero_iff_mem]
    refine mem_of_vanish_on_zeroLocus hP _ fun x hx => ?_
    rw [eval_eval₂_aeval_coord, eval_X]
    exact hE x hx
  have hB : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P B) := by
    induction B using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk P (C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul (hX i)
  obtain ⟨E, hEm, hE⟩ := hB
  refine ⟨E, hEm, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hmk, Polynomial.aeval_def]
  exact hE

private lemma exists_ne_zero_of_eval_coords [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : GraphData ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, evalPair E (𝒢.coords x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, hEm, hE⟩ := exists_monic_eval₂_mem hP 𝒢 hint B
  obtain ⟨q, hEq, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E hEm.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at hEq
  have hqP : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [hEq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ hqP
  rw [eval_eval₂_aeval_coord, h0, evalPair,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def GraphData.mulDisc (𝒢 : GraphData ι d) (c : MvPolynomial (Fin d) ℂ) :
    GraphData ι d :=
  { 𝒢 with disc := 𝒢.disc * c, numer := fun i => Polynomial.C c * 𝒢.numer i }

private lemma eval_mulDisc_disc (𝒢 : GraphData ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.mulDisc c).disc ≠ 0) :
    eval s 𝒢.disc ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.disc * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma isPresentation_mulDisc {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : GraphData ι d) (hG : 𝒢.IsPresentation P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.mulDisc c).IsPresentation P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, exists_place_above₆, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => exists_place_above₆ s y (eval_mulDisc_disc 𝒢 c s hs).1 hy,
    fun s hs => hsep s (eval_mulDisc_disc 𝒢 c s hs).1⟩
  obtain ⟨hhx, hGx⟩ := hnum x hx (eval_mulDisc_disc 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.coords x) (𝒢.disc * c) * x i =
    evalPair (Polynomial.C c * 𝒢.numer i) (𝒢.coords x) (eval x 𝒢.sep)
  rw [map_mul, evalPair, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← evalPair, ← hGx i]
  ring

public theorem zeroLocusClosureOffPolynomial_holds : ZeroLocusClosureOffPolynomial := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, hcB⟩ := exists_ne_zero_of_eval_coords hP 𝒢 hG.2.2.2.2.1 hB
  refine (zeroLocusClosureOffDisc_holds ι P h d (𝒢.mulDisc c) hP
    (isPresentation_mulDisc 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := eval_mulDisc_disc 𝒢 c _ hx0
  exact ⟨hx, hD, hcB x hx hcx⟩

end AbcNumberFields.ThetaHeights
