/- Reading edition
Finds unit tuples dominating sums of Jacobian products in a valuation subring, lifts big
divisorial sections via Jacobian powers, proves a specialization height-or-exceptional
dichotomy, and derives the projective variety reduction.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Vojta.J.JacobianUnitCoordinateCover

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.SchemeSetting2.ChartHeightSupport StatementData

namespace LangVojtaToBombieriLang

theorem exists_unit_tuple_div_logJac_mem {K : Type} [Field K] [CharZero K] {n m r : ℕ}
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) (τ : Fin n → K)
    (hτ : ∀ l, O.valuation (τ l) = 1) (hJacNe5 : jacobianDet3 shiftDerivation τ ≠ 0) (c : Fin r → K)
    (z : Fin r → Fin m → Fin n → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e l, z a e l ∈ O) (a : K)
    (ha : a = ∑ i, c i * ∏ e, jacobianDet3 shiftDerivation (z i e)) :
    ∃ u : Fin n → K, (∀ l, O.valuation (u l) = 1) ∧ jacobianDet3 shiftDerivation u ≠ 0 ∧
      a / (jacobianDet3 shiftDerivation u / ∏ l, u l) ^ m ∈ O := by
  classical
  let cand : Option (Fin r × Fin m) → Fin n → K := fun p => p.elim τ fun q => z q.1 q.2
  have hCandMem : ∀ p l, cand p l ∈ O := by
    rintro (_ | ⟨i, e⟩) l
    · exact (O.valuation_le_one_iff _).1 (hτ l).le
    · exact hz i e l
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (jacobianDet3 shiftDerivation (cand p))) ⟨none, Finset.mem_univ _⟩
  set y := cand p
  have hJacNe : jacobianDet3 shiftDerivation y ≠ 0 := by
    intro h0
    have h1 := hp none (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact hJacNe5 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  have hJacValNe : O.valuation (jacobianDet3 shiftDerivation y) ≠ 0 := (Valuation.ne_zero_iff _).2 hJacNe
  let u : Fin n → K := fun l => if O.valuation (y l) = 1 then y l else 1 + y l
  have hu : ∀ l, O.valuation (u l) = 1 := by
    intro l
    by_cases h : O.valuation (y l) = 1
    · simp only [u, if_pos h]; exact h
    · simp only [u, if_neg h]; exact (valuation_eq_one_or_one_add O (hCandMem p l)).resolve_left h
  have hJacEq2 : jacobianDet3 shiftDerivation u = jacobianDet3 shiftDerivation y := by
    refine (congrArg (jacobianDet3 shiftDerivation) (funext fun l => ?_)).trans
      (jacobian_shift_one_invariant shiftDerivation y fun l => !decide (O.valuation (y l) = 1))
    by_cases h : O.valuation (y l) = 1 <;> simp [u, h]
  have hProdMem : ∏ l, u l ∈ O := prod_mem fun l _ => (O.valuation_le_one_iff _).1 (hu l).le
  refine ⟨u, hu, hJacEq2 ▸ hJacNe, ?_⟩
  rw [hJacEq2, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  refine O.mul_mem _ _ ?_ (pow_mem hProdMem _)
  rw [ha, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, ← Fin.prod_const m (jacobianDet3 shiftDerivation y), ← Finset.prod_div_distrib]
  refine O.mul_mem _ _ (hc i) (prod_mem fun e _ => ?_)
  rw [← O.valuation_le_one_iff, map_div₀]
  have h1 : O.valuation (jacobianDet3 shiftDerivation (z i e)) ≤ O.valuation (jacobianDet3 shiftDerivation y) :=
    hp (some (i, e)) (Finset.mem_univ _)
  exact (div_le_one₀ (zero_lt_iff.2 hJacValNe)).2 h1

theorem bigDivisorial_mul_jac_pow {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hPluriEval : PluriFormEvaluation) (hDivisorial6 : Complete2.IdealSheafHeightBounds.DivisorialOverNumberField) {ι : Type}
    [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K))
    (t : Fin n → K) (ht : ∀ l, t l ≠ 0) (hJt : jacobianDet3 shiftDerivation t ≠ 0) (f : Fin (n + 1) → K)
    (hf : BigDivisorial2 k m t f) (i : Fin (n + 1)) :
    IsDivisorialForm2 (chartPairOfGenerators w hw shiftDerivation) m 0 (f i * jacobianDet3 shiftDerivation t ^ m) := by
  intro O b hO _
  have hValSub : IsDivisorial2 k n (show ValuationSubring K from O) := hDivisorial6 k K n _ hO
  obtain ⟨r, c, z, hc, hz, he⟩ := hf.2 i O hValSub
  obtain ⟨ev, -, hEvSpec⟩ := hPluriEval k K n m shiftDerivation
  have ha : f i * jacobianDet3 shiftDerivation t ^ m = ∑ a, c a * ∏ e, jacobianDet3 shiftDerivation (z a e) := by
    have h1 := congrArg ev he
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [hEvSpec fun _ => t] at h1
    simp only [hEvSpec] at h1
    simpa [jacobianDet3, Finset.prod_const] using h1
  choose d hd using fun l => exists_unitTriple_valuation_one O (t l)
  obtain ⟨u, hu, hJacNeZero, hmem⟩ := exists_unit_tuple_div_logJac_mem shiftDerivation O (fun l => unitTriple2 (t l) (d l)) hd
    (jacobian_unitTriple_ne_zero shiftDerivation t ht d hJt) c z hc hz _ ha
  refine ⟨u, ?_, ?_, fun _ l => hu l⟩
  · rw [log_jacobian_eq_det_div_prod2 (chartPairOfGenerators w hw shiftDerivation) u]
    exact div_ne_zero hJacNeZero (Finset.prod_ne_zero_iff.2 fun l _ => ne_zero_of_valuation_eq_one2 O (hu l))
  · rw [log_jacobian_eq_det_div_prod2 (chartPairOfGenerators w hw shiftDerivation) u, pow_zero, one_mul]
    exact hmem

theorem specialisation_height_or_exceptional {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (hPluriEval : PluriFormEvaluation) (hDivisorial6 : Complete2.IdealSheafHeightBounds.DivisorialOverNumberField) {G : ℕ → ℕ} (hG : Good G)
    (hBoxEstimates4 : Size2.BoxEstimates G) (hLangVojta : ProofSteps.ImportedLangVojtaWith G) {ι : Type} [Fintype ι] (w : ι → K)
    (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι) (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, AlgOfSize2 g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, QuotOfSize2 g w (f i)) (hBigDivisorial : BigDivisorial2 k m (fun l => w (T l)) f)
    (hTrBasis4 : IsTranscendenceBasis ℚ fun l => w (T l)) (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmLe14 : m ≤ g) (hnLe4 : n ≤ g + 1) (F : Type) [Field F]
    [NumberField F] (w' : ι → F) (hspec : Specialises2 w w') :
    Exceptional2 (G (G (G (G (G (G g)))))) (fun l => w' (T l)) ∨
      Height.logHeight (prependOneToSelectedCoords w w') / finrank ℚ F ≤
        G (G (G (G (G (G g)))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have hDerivTNeZero : jacobianDet3 shiftDerivation t ≠ 0 := jacobian_ne_zero_of_transcendence_basis shiftDerivation t hTrBasis4
  set P := chartPairOfGenerators w hgen shiftDerivation
  set f' : Fin (P.n + 1) → P.K := fun i => f i * jacobianDet3 shiftDerivation t ^ m
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (add_two_le_growth2 hG b')
  have hGrowth : g + 2 ≤ G g := add_two_le_growth2 hG g
  have hGMono : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have hGGLeS : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := add_le_growth2 hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := mul_le_growth3 hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact add_le_growth2 hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  obtain ⟨hMAux, hResult, -, -, hDegAux, -⟩ := hBoxEstimates4
  let E : IndependentParameterField := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with hSecondBound11
  have hSLeS1 : s + 2 ≤ s1 := add_two_le_growth2 hG s
  have hS1LeS2 : s1 + 2 ≤ s2 := add_two_le_growth2 hG s1
  have hGLeS1 : G g ≤ s1 := hG.1 hgs
  have hMSpec := hMAux E g (w i0) (w i0) (hw i0) (hw i0)
  have hOneSize : AlgOfSize2 s1 t (1 : K) := by
    have h := hMSpec.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact alg_of_size_mono2 (by simpa using h) hGLeS1
  have hMLeCard : P.M ≤ Fintype.card ι := chartPair_M_le_card w hgen shiftDerivation
  have hPx : ∀ l, AlgOfSize2 s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact hOneSize
    · exact alg_of_size_mono2 (hw _) (by omega)
  have hPxProp : E.StructuralData s1 P.x := by
    refine ⟨?_, ?_, fun l => hPx l⟩
    · change Fintype.card (Fin n) ≤ s1
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have hGenTop : ∀ z : K, z ∈ gen (prependOneToSelectedCoords w w) := fun z => by
    rw [gen_restrictCoordinates_self, hgen]; trivial
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', hLiftCoordinates, hRestrictCoordEq⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, prependOneToSelectedCoords w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), prependOneToSelectedCoords w w' (T' l) = w' (T l) :=
    ⟨fun l => restrictIndex w (T l) (htne l), fun l => restrictCoordinates_restrictIndex w w _ (htne l),
      fun _ _ w' l => restrictCoordinates_restrictIndex w w' _ (htne l)⟩
  have hCompEq : (P.x ∘ T' : Fin P.n → P.K) = t := funext hLiftCoordinates
  have hFDiv : ∀ i, f' i / P.logJacobian2 (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [log_jacobian_eq_det_div_prod2, show jacobianDet3 P.basisOfQDerivations (P.x ∘ T') = jacobianDet3 shiftDerivation t from
      congrArg (jacobianDet3 shiftDerivation) hCompEq]
    change f i * jacobianDet3 shiftDerivation t ^ m / (jacobianDet3 shiftDerivation t / ∏ l, prependOneToSelectedCoords w w (T' l)) ^ m = _
    simp only [hLiftCoordinates]
    exact mul_pow_div_jacobian_pow hDerivTNeZero
  have hQuotSize : ∀ i, QuotOfSize2 s2 P.x (f' i / P.logJacobian2 (P.x ∘ T') ^ m) := by
    intro i
    rw [hFDiv i]
    obtain ⟨a, b', ha, hb', hfProp, hab⟩ := hf i
    have hq : QuotOfSize2 s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', bounded_mono39 (bounded_mul_prod_X_pow ha _ m) hmn,
        bounded_mono39 hb' (by omega), hfProp, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, AlgOfSize2 s t (w l) := fun l => alg_of_size_mono2 (hw l) hgs
    have h1 := (hResult E s ι).1 w _ hwt hq
    exact hDegAux E s1 (Fin (P.M + 1)) P.x _ hPxProp (alg_of_size_mono2 h1 (by omega)) (hGenTop _)
  have hFamily : EffectiveHeights.FormsBounded2 s2 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => bounded_one _⟩, ?_, hQuotSize⟩
    · change P.M + 1 ≤ s2; omega
    · rw [hCompEq]; exact ht
    · intro l; rw [hCompEq]; exact alg_of_size_mono2 (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s2
      have hMnLe : m + (n + 1) ≤ G (G g) := add_le_growth2 hG (by omega) (by omega)
      omega
  have hFAux : ∀ i, ProofSteps.IsDivisorialForm2 P m 0 (f' i) :=
    bigDivisorial_mul_jac_pow hPluriEval hDivisorial6 w hgen shiftDerivation t htne hDerivTNeZero f hBigDivisorial
  have hRatioIndep : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraicIndependent_ratios_of_big_divisorial hBigDivisorial (pow_ne_zero m hDerivTNeZero)
  rcases hLangVojta s2 P T' m f' hFamily hFAux hRatioIndep F (prependOneToSelectedCoords w w') (specialises_restrictCoordinates hspec) with hE | hH
  · left
    exact exceptional_congr (fun l => hRestrictCoordEq F w' l) hE
  · right
    have h0 : P.truncCount2 (prependOneToSelectedCoords w w') = 0 := chartPair_truncCount_eq_zero w hgen shiftDerivation _
    have h1 : (G s2 : ℝ) * P.truncCount2 (prependOneToSelectedCoords w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

end LangVojtaToBombieriLang

open LangVojtaToBombieriLang in
theorem lang_vojta_to_bombieri_lang : LangVojtaToBombieriLang := by
  intro hTRpow hRpowAux hPluriEval hDivisorial6 G G' hL hBoxEstimates4 hLangVojta g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hBigDivisorial F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := gen_indeterminateValues_eq_top V θ hb hθ
  have hTrdeg : HasTrdeg2 k V.functionField2 n := hasTrdeg_of_algebraic_generators t w ht hw hgen
  have hTrBasis4 : IsTranscendenceBasis ℚ t := isTranscendenceBasis_of_algebraic_generators t w ht hw hgen
  obtain ⟨shiftDerivation⟩ := hRpowAux _ n (hTRpow k _ n hTrdeg)
  have hTInj2 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hnLe4 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hTInj2
  obtain ⟨projectedFamily, hProjFamily⟩ : ∃ projectedFamily : Option (Fin (V.M + 1)) → F,
      projectedFamily = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises2 w projectedFamily := hProjFamily ▸ specialises_indeterminateValues_dehomogenize V θ hb x hx hxb
  rcases specialisation_height_or_exceptional hPluriEval hDivisorial6 hG hBoxEstimates4 hLangVojta w hgen (fun l => some (T l)) ht hw none f hf hBigDivisorial hTrBasis4 shiftDerivation
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) (by omega) F projectedFamily hspec
    with hE | hH
  · left
    have hyT : (fun l => projectedFamily (some (T l))) = fun l => x (T l) / x b := by subst hProjFamily; rfl
    rw [hyT] at hE
    refine exceptional_mono hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact iterate_mono_in_count hG (i := 6) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F
    have hdPos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have hLogDiscNonneg : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hxy : Height.logHeight x ≤ Height.logHeight (prependOneToSelectedCoords w projectedFamily) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine logHeight_le_restrictCoordinates w projectedFamily _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, indeterminateValues_some_eq_zero_iff]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [hProjFamily, div_eq_inv_mul]
    have hG' : G (G^[5] g + d) ≤ G' (g + d) := by
      have ha : G^[5] g ≤ G^[5] (g + d) :=
        iterate_mono_in_count hG (i := 5) (j := 5) le_rfl (Nat.le_add_right g d)
      have hDLeG : d ≤ G^[5] (g + d) :=
        iterate_mono_in_count hG (i := 0) (j := 5) (by norm_num) (Nat.le_add_left d g)
      have hsum := add_le_growth2 hG ha hDLeG
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[5] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact iterate_mono_in_count hG (i := 7) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (prependOneToSelectedCoords w projectedFamily) / d :=
          div_le_div_of_nonneg_right hxy hdPos.le
      _ ≤ G (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') hLogDiscNonneg

end ArithmeticCore.ProofSteps
