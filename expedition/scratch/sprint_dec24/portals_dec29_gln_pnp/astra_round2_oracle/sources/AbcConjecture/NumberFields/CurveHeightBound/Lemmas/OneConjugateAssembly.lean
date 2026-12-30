import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WittLevelZero
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ProductOverConjugates
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WittEmbedding
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ProjectorOnWittCoordinates
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.FormDecomposition
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ResultantHomogeneous

noncomputable section
namespace AbcNumberFields.D
open Polynomial AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

theorem forms_bound_le_oneConjugateBound {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * TT a N * (a * N * (N - 1)) + 3 * n0 a N + 2 + (TT a N * (a * N * (N - 1)) + n0 a N) ≤ kP a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [TT, n0, kP, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem depthTwoEmbedding_levelZero_rename {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    depthTwoEmbedding K (lv0 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (depthTwoCoord 0 0), MvPolynomial.X (depthTwoCoord 2 0)] f := by
  have h : (depthTwoEmbedding K).comp ((lv0 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (depthTwoCoord 0 0), MvPolynomial.X (depthTwoCoord 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [depthTwoEmbedding, lv0, xyz]
  exact DFunLike.congr_fun h f

theorem algOne_of_parts (hW : WittEmbed) (hP : ProjectorStep) (hF : FormsStep)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (BinaryFormRing K)[X]), Form a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (res G H).IsHomogeneous (N * w)) : JetAlgebraOfLaws := by
  intro h0 _ _ _ _ _ h5 h6 h7 h8 h9 h10 h10w h11 h12a a N p _ hp G m0 ζ α β lam hG hD h01 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold kP n0 TT
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, hnat, hemb, hrel1, hev, hzero, hdeg, hbar⟩ := hW p (Kb p) a N G m0 ζ hG
  obtain ⟨C0, hC0, hc0, hc1, hdC⟩ := h7 p (Kb p) a (a * N) (toRel3 G) hhom
  have hLift : Lift p (Kb p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, h01, hC0, hc1, hdC⟩
  obtain ⟨b, hAff⟩ := h8 p (Kb p) a N G C0 hLift
  have hΔh : (res (G.map (MvPolynomial.map wittReduction)) (derivative (G.map (MvPolynomial.map wittReduction)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (Kb p) a N (a * (N - 1)) _ _ hD.form (derivative_coeff_isHomogeneous hD.form)
      (derivative_coeff_eq_zero hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have hW0 : MvPolynomial.eval (firstTwoWittCoords ζ) (lv0 (Kb p) (toRel3 (G.map (MvPolynomial.map wittReduction)))) = 0 := by
    have h := hzero (hrel 0) 0 (by norm_num)
    unfold wG at h
    rwa [hc0, hnat] at h
  have hW1 := hzero (hrel 0) 1 (by norm_num)
  have hx' : firstTwoWittCoords ζ (0, 0) ≠ 0 := hx
  have hΔ' : MvPolynomial.eval ![firstTwoWittCoords ζ (0, 0), firstTwoWittCoords ζ (2, 0)]
      (res (G.map (MvPolynomial.map wittReduction)) (derivative (G.map (MvPolynomial.map wittReduction)))) ≠ 0 := hΔ
  obtain ⟨hnab1, hgw, hw0w, hw1w, hpt⟩ := level_zero p (Kb p) a N G C0 b (firstTwoWittCoords ζ) hLift hhom hAff hΔh
  obtain ⟨hat, hdeh, hg⟩ := hpt hW0 hx' hΔ'
  obtain ⟨q, qs, qt, R, R', hRep, hSm, hne⟩ := h5 (Kb p) p a N _ b _ _ hAff h12 _ _
    (MvPolynomial.eval (firstTwoWittCoords ζ) (T1 p) / firstTwoWittCoords ζ (0, 0) ^ (2 * p)) hat hdeh
  have hSm0 : HasSmallNorm p a N 0 R R' :=
    ⟨(h0 (Kb p) a).2.2.1 _ _ _ (by omega) hSm.1, (h0 (Kb p) a).2.2.1 _ _ _ (by omega) hSm.2⟩
  obtain ⟨q', qs', qt', hRep', hq', hqs', hqt'⟩ := h6 (Kb p) p a N _ b _ _ hAff h12 q qs qt R R' hRep hSm0
  obtain ⟨hQh, hQmem, hQpt⟩ := h9 p (Kb p) a N G C0 b hLift h12 hAff q' qs' qt' R R' hRep' hSm hq' hqs' hqt'
  have hQne := hQpt (firstTwoWittCoords ζ) hW0 hW1 hx' hΔ' hne
  have hg0 : nablaY p (Kb p) (lv0 (Kb p) (toRel3 (G.map (MvPolynomial.map wittReduction)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, E0, E1, hPh, hPpt, hPeq, hA, hE0, hE1⟩ := hP p (Kb p) a N (a * N * (N - 1)) _ (wG p (Kb p) G 1)
    (HomogenisedSum p a N q' qs' qt') _ h10 h10w h11 ha (by omega) hg0 hnab1 hgw hw0w hw1w hQh hΔh hQmem
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdegP := hdeg ha _ P hPh
  have hn0 : ((p * n0 a N : ℕ) : ℝ) / p = n0 a N := by
    push_cast; field_simp
  rw [hn0] at hdegP
  have hcof : ∀ (e : ℕ) (E : B3 (Kb p)), E.IsWeightedHomogeneous (w6 a p) e →
      e ≤ p * (TT a N * (a * N * (N - 1)) + n0 a N) →
      depthTwoEmbedding (Kb p) E ∈ weightedDegreeLE p depthTwo (Kb p) 1 ((TT a N * (a * N * (N - 1)) + n0 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine dLe_of_le (hdeg ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (TT a N * (a * N * (N - 1)) + n0 a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have hemb0 : depthTwoEmbedding (Kb p) (lv0 (Kb p) (toRel3 (G.map (MvPolynomial.map wittReduction)))) =
      (universalPointRelations p (Kb p) G m0 0).coeff 0 := by
    rw [← hemb 0 (by norm_num)]
    unfold wG
    rw [hc0, hnat]
  have heq := congrArg (depthTwoEmbedding (Kb p)) hPeq
  simp only [map_mul, map_pow, map_add] at heq
  rw [depthTwoEmbedding_levelZero_rename, hemb0, hemb 1 (by norm_num), pow_mul (depthTwoEmbedding (Kb p) (MvPolynomial.X (0, 0))), ← hbar] at heq
  have hPin := hF p (Kb p) (universalPointRelations p (Kb p) G m0) (wittReduction m0) _ (depthTwoEmbedding _ P) (depthTwoEmbedding _ A) (depthTwoEmbedding _ E0) (depthTwoEmbedding _ E1)
    (a * N * (N - 1)) (TT a N) (n0 a N) (TT a N * (a * N * (N - 1)) + n0 a N) (kP a N) h12a hm hrel1 hΔh h01
    hdegP.2 (hcof _ A hA (Nat.sub_le _ _)) (hcof _ E0 hE0 (Nat.sub_le _ _)) (hcof _ E1 hE1 (Nat.sub_le _ _)) heq
    (by unfold kP; omega) (forms_bound_le_oneConjugateBound ha hN)
  refine ⟨depthTwoEmbedding _ P, dLe_of_le hdegP.2 (by exact_mod_cast (by unfold kP; omega : n0 a N ≤ kP a N)), hdegP.1,
    hPin, ?_⟩
  rw [hev, hPpt _ hW0]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hQne)

theorem jetAlgebraOfLaws_holds : JetAlgebraOfLaws :=
  algOne_of_parts witt_embed projector_step forms_step fun _ _ _ _ _ _ _ hG hH hH' => res_isHomogeneous hG hH hH'

end AbcNumberFields.D
