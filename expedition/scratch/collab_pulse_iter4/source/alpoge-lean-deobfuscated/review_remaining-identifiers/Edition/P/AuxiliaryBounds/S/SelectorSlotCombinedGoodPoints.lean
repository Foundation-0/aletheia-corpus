/- Reading edition
Collects list and fold lemmas for box sums and shows that summing selected slot
realizations over Galois conjugates yields a good combined point under compatible scale
hypotheses.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GoodCombinedPointsOverNumberRings
public import P.AuxiliaryBounds.B.BoxSumMomentsAndScaleRatio
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.B.BoxFoldPathApproximation
public import P.AuxiliaryBounds.S.SelectorConeSumMatching
public import P.ZeroEstimates.T.TwoStageSubmoduleMatrixBounds
public import P.AuxiliaryBounds.C.ConjugateFoldedApproximation
public import P.AuxiliaryBounds.F.FiniteBasicFlowsAndHeight
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private theorem zero_pathApproximation {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.PathApproximation (0 : w.W.M.F) R B e := by
  have hr : IsBoundedBy (0 : w.W.M.F) 0 := ⟨(gridBounded_zero one_pos).2.1, (gridBounded_zero one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).center2, (Ext.IsRat.center2 (ExtHeight.isFiniteBasic_zero _) hr).mono ?_ ?_, ?_⟩
  · simp [Filtration2.first_moment_eq_zero2]; linarith
  · rw [ExtHeight.height_zero2]; linarith
  · have hSubMassOne : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
    rw [Branch2.dist_centered_eq_abs_first_moment hSubMassOne, Filtration2.first_moment_eq_zero2, abs_zero];   exact he

private theorem finsetBoxSum_empty2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (u : σ → X) :
    coneSum (∅ : Finset σ) u = 0 := by
  unfold coneSum
  simp

private theorem boxSum_cone_zero_profile {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (n : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsDecreasingProfile n (a α)) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun ω α => E α ω) (ha0 : ∀ α, a α = 0) :
    (coneSum Finset.univ fun α => w.toBase5.cone2 P n (a α) (E α)) = 0 := by
  rw [← w.boxSum_cone_reindex_eq_univ P n a ha E hE (∅ : Finset σ) id (fun i hi => absurd hi (Finset.notMem_empty i))
    fun α _ => ha0 α]
  exact finsetBoxSum_empty2 _

private theorem isGoodCombinedPoint_zero {ν : Type} [Fintype ν] [DecidableEq ν] {sc : InfiniteDepthScaling}
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hs : ∀ i, IsDecreasingProfile sc.n (a i)) (ha : ∀ i, a i = 0)
    (V : ν → SampleDomain → 𝓞 L) : w.IsGoodCombinedPoint sc a V 0 := by
  classical
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  refine ⟨Filtration2.first_moment_eq_zero2, zero_pathApproximation w (by linarith) (by linarith) sc.tPowInvPos.le, ?_⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.forMostGoodPrimes_zero_of_forall (ω := sc.ω) fun P _ => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  have hb := boxSum_cone_zero_profile w P sc.n a hs E (by convert hE.1) ha
  rw [w.primeReduction_zero]
  calc dist (0 : (w.A.res P).M.F) _ = dist (0 : (w.A.res P).M.F) 0 := by congr 1
    _ = 0 := dist_self _
    _ ≤ sc.e := sc.tPowInvPos.le

private theorem foldr_boxAdd_filter {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (l : List σ)
    (u : σ → X) (q : σ → Bool) (hu : ∀ i ∈ l, q i = false → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = ((l.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    cases hq : q i
    · simp [List.filter_cons, hq, hu i List.mem_cons_self hq, ih']
    · simp [List.filter_cons, hq, ih']

private theorem dist_foldr_boxAdd_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (l : List σ)
    (u v : σ → X) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_filter_map_eq_ite {σ : Type} (l : List σ) (q : σ → Bool) (g : σ → ℝ) :
    ((l.filter q).map g).sum = (l.map fun i => if q i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases hq : q i <;> simp [List.filter_cons, hq, ih]

private theorem toList_filter_length {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hnd := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem sum_map_mul_add {σ : Type} (l : List σ) (g : σ → ℝ) (c d : ℝ) :
    (l.map fun i => g i * c + d).sum = (l.map g).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring


open Classical in
def selectorSlotSum {sc' : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : stepSet2, w.VanishingWeights sc' i.1.2 (AlgNumbers i.1.1) (a i.1)) (γ : ν) (X : SampleDomain → ResidueVector w.D (AlgNumbers γ)) : w.W.M.F :=
  coneSum Finset.univ fun τ' => if h : (γ, τ') ∈ stepSet2 then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
theorem isGoodCombinedPoint_selectorSlotSum {sc sc' : InfiniteDepthScaling} (hω : w.Support2 sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ stepSet2, a i = 0) (hs : ∀ i, IsDecreasingProfile sc.n (a i))
    (J : ∀ i : stepSet2, w.VanishingWeights sc' i.1.2 (AlgNumbers i.1.1) (a i.1)) (hOmegaEq6 : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : stepSet2.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * stepSet2.card * sc'.e ≤ sc.e) (hLogRatioLeT3 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (stepSet2.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.supportedSet * (stepSet2.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : ∀ γ, Uniform2 (X γ)) :
    w.IsGoodCombinedPoint sc a (fun γ => w.galoisIntegerLift 1 (X γ)) (coneSum Finset.univ fun γ => w.selectorSlotSum stepSet2 J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ', G', lo', Y', hWitnessSpec, hOneLeN, hNPrimeBound, hT', hTPrimeBound, he'0, hEPrimeBound, hTauAux, hTauPrime, hLambdaBound⟩ := sc'
  simp only at hOmegaEq6 hn hτ hε he hLogRatioLeT3 hG
  subst hOmegaEq6 hn hτ
  obtain ⟨N, hNEqCard⟩ : ∃ N, N = stepSet2.card := ⟨_, rfl⟩
  rw [← hNEqCard] at hε he hN hG
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have he1 := sc.power_bound
  have hΛ := sc.card_le2
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hOneLeGPrime : (1 : ℝ) ≤ G' := by linarith
  have hEPrimeLeOne : e' ≤ 1 := hEPrimeBound.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ' =>
    if h : (γ, τ') ∈ stepSet2 then (J ⟨(γ, τ'), h⟩).Y (X γ) else 0
  let selectedAutomorphisms : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ' => decide ((γ, τ') ∈ stepSet2)
  let nm : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ', (γ, τ') ∈ stepSet2)
  let boxTerms : ν → w.W.M.F := fun γ => w.selectorSlotSum stepSet2 J γ (X γ)
  have hPairMemOfListMem : ∀ γ τ', τ' ∈ selectedAutomorphisms γ → (γ, τ') ∈ stepSet2 := fun γ τ' h => by simpa [selectedAutomorphisms] using h
  have hListNilOfNoPair : ∀ γ, (¬ ∃ τ', (γ, τ') ∈ stepSet2) → selectedAutomorphisms γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ' _ h => hγ ⟨τ', by simpa using h⟩
  have hxy : ∀ γ, boxTerms γ = coneSum Finset.univ (y γ) := by
    intro γ
    show w.selectorSlotSum stepSet2 J γ (X γ) = _
    unfold Setup2.selectorSlotSum
    congr 1
    funext τ'
    simp only [y]
  have hFibreSumEqFold : ∀ γ, boxTerms γ = ((selectedAutomorphisms γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    rw [hxy γ]
    show ((Finset.univ.toList.map (y γ)).foldr (· ⊞₂ ·) 0) = _
    exact foldr_boxAdd_filter _ _ _ fun τ' _ h => dif_neg (by simpa using h)
  have hout : (coneSum Finset.univ fun γ => w.selectorSlotSum stepSet2 J γ (X γ)) = (nm.map boxTerms).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map boxTerms).foldr (· ⊞₂ ·) 0) = _
    exact foldr_boxAdd_filter _ _ _ fun γ _ hγ => by
      rw [hFibreSumEqFold γ, hListNilOfNoPair γ (by simpa using hγ)]; rfl
  have hFibreValueZero : ∀ γ, (boxTerms γ).mean2 = 0 := fun γ => by
    rw [hxy γ]
    refine w.firstMoment_boxSum_eq_zero _ _ fun τ' _ => ?_
    by_cases h : (γ, τ') ∈ stepSet2
    · simp only [y, dif_pos h]; exact ((J _).outputNode _ (hX γ)).mean2
    · simp only [y, dif_neg h]; exact Filtration2.first_moment_eq_zero2
  have hBoxSumZero : (coneSum Finset.univ fun γ => w.selectorSlotSum stepSet2 J γ (X γ)).mean2 = 0 :=
    w.firstMoment_boxSum_eq_zero _ _ fun γ _ => hFibreValueZero γ
  rcases Nat.eq_zero_or_pos N with hNZero | hN1
  · have hSlotsEmpty : stepSet2 = ∅ := Finset.card_eq_zero.1 (hNEqCard ▸ hNZero)
    have hnm : nm = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ', hτ'⟩ := of_decide_eq_true h
      simp [hSlotsEmpty] at hτ'
    rw [hout, hnm]
    exact isGoodCombinedPoint_zero w a hs (fun α => ha0 α (by simp [hSlotsEmpty])) _
  have hOneLeN3 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNPos : (0 : ℝ) < N := by linarith
  obtain ⟨hInitialEstimate, hRadiusEstimate, hLambdaEmpty, hAuxEstimate, hFinalEstimate⟩ :=
    Foundations.two_stage_matrix_bounds hOneLeCardD hdc hOneLeN3 hT hTLeG hep he1 hΛ hOneLeGPrime he'0 hEPrimeLeOne hLogRatioLeT3 hN hG
  have hFibreLengthLeN : ∀ γ, (selectedAutomorphisms γ).length ≤ N := by
    intro γ
    rw [toList_filter_length, hNEqCard]
    refine Finset.card_le_card_of_injOn (fun τ' => (γ, τ')) ?_ ?_
    · intro τ' hτ'; simpa using hτ'
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have hnm : nm.length ≤ N := by
    rw [toList_filter_length, hNEqCard]
    calc _ ≤ (stepSet2.image Prod.fst).card := Finset.card_le_card (by
          intro γ hγ
          obtain ⟨τ', h⟩ := of_decide_eq_true (Finset.mem_filter.1 hγ).2
          exact Finset.mem_image.2 ⟨(γ, τ'), h, rfl⟩)
      _ ≤ stepSet2.card := Finset.card_image_le
  have hsum : (nm.map fun γ => ((selectedAutomorphisms γ).length : ℝ)).sum ≤ N := by
    rw [sum_filter_map_eq_ite, Finset.sum_map_toList]
    calc _ ≤ ∑ γ, ((selectedAutomorphisms γ).length : ℝ) := Finset.sum_le_sum fun γ _ => by
          split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ γ, ∑ τ' : L ≃ₐ[ℚ] L, (if (γ, τ') ∈ stepSet2 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [toList_filter_length, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun τ' _ => ?_
          by_cases h : (γ, τ') ∈ stepSet2 <;> simp [h]
      _ = ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ stepSet2 then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
      _ = N := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hNEqCard]
  have hNmLengthLeN : (nm.length : ℝ) ≤ N := by exact_mod_cast hnm
  have hinner : ∀ γ, w.PathApproximation (boxTerms γ) (2 * (N * (G' + 2)))
      (N * G' + w.supportedSet * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
      ((selectedAutomorphisms γ).length * e' + 20 * N * (e' / N)) ∧
      sc.ω.ForMostGoodPrimes (sc.e / (4 * N)) fun P => dist (w.reduce2 P (boxTerms γ))
        (((selectedAutomorphisms γ).map fun τ' => w.reduce2 P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
          2 * ((selectedAutomorphisms γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N) := by
    intro γ
    obtain ⟨h1, h2⟩ := Foundations.boxFold_pathApproximation w (selectedAutomorphisms γ) (hFibreLengthLeN γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R₀ := G') (B₀ := G') (e₀ := e' / N) (e₁ := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ' h => by simp only [y, dif_pos (hPairMemOfListMem γ τ' h)]; exact ((J _).outputNode _ (hX γ)).mean2)
      (fun τ' h => by simp only [y, dif_pos (hPairMemOfListMem γ τ' h)]; exact (J _).approx _ (hX γ))
      hOneLeGPrime (by linarith) (div_pos he'0 hNPos) (by rw [div_le_one hNPos]; linarith) (by positivity) rfl hRadiusEstimate
    have hs : ((selectedAutomorphisms γ).map fun _ => e').sum = (selectedAutomorphisms γ).length * e' := by simp
    rw [hs] at h1 h2
    rw [hFibreSumEqFold γ]
    exact ⟨h1, h2⟩
  let f : ν → ℝ := fun γ => ((selectedAutomorphisms γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨hListSumEstimate, hListSumAux⟩ := Foundations.boxFold_pathApproximation w nm hnm hN1 boxTerms f sc.ω hω
    (R₀ := 2 * (N * (G' + 2)))
    (B₀ := N * G' + w.supportedSet * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (e₀ := e') (e₁ := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => hFibreValueZero γ) (fun γ _ => (hinner γ).1) (by nlinarith) hInitialEstimate he'0 hEPrimeLeOne (by positivity) rfl hLambdaEmpty
  have hTwentyNCancel : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have hSumFExpand : (nm.map f).sum =
      (nm.map fun γ => ((selectedAutomorphisms γ).length : ℝ)).sum * e' + nm.length * (20 * N * (e' / N)) :=
    sum_map_mul_add nm _ e' _
  have hLengthSumMulELe : (nm.map fun γ => ((selectedAutomorphisms γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have hNmLengthMulELe : (nm.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right hNmLengthLeN he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (nm.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right hNmLengthLeN (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨hBoxSumZero, ?_, ?_⟩
  · rw [hout]
    refine Setup2.PathApproximation.mono w hListSumEstimate (by linarith) hFinalEstimate ?_
    rw [hSumFExpand, hTwentyNCancel]
    nlinarith
  have hSlotSumEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) (Finset.univ : Finset stepSet2) (fun _ => e')
    (fun i P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.nearResidues P sc.n sc.τ E (fun o => lift2 (w.galoisConjugateBasis i.1.2) (X i.1.1 o)) →
        dist (w.reduce2 P ((J i).Y (X i.1.1))) (w.toBase5.cone2 P sc.n (a i.1) E) ≤ e')
    fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← hNEqCard] at hSlotSumEstimate
  have hNmSumEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) nm.toFinset (fun _ => sc.e / (4 * N))
    (fun γ P => dist (w.reduce2 P (boxTerms γ)) (((selectedAutomorphisms γ).map fun τ' => w.reduce2 P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
      2 * ((selectedAutomorphisms γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N))
    fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul] at hNmSumEstimate
  have hCardMulErrorLeQuarter : (nm.toFinset.card : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le nm) (by positivity)) hq
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω)
    (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hSlotSumEstimate hNmSumEstimate) hListSumAux) (by linarith) ?_
  rintro P _ ⟨⟨hn, hi⟩, hm⟩ E hE
  have hEachENondeg : ∀ i, Uniform2 (E i) := fun i => ZeroEstimates.nondegenerate_apply_of_nondegenerate2 (by convert hE.1) i
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ' =>
    if (γ, τ') ∈ stepSet2 then w.toBase5.cone2 P sc.n (a (γ, τ')) (E (γ, τ')) else 0
  have hcin : ∀ γ, (coneSum Finset.univ (c γ)) = ((selectedAutomorphisms γ).map (c γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    show ((Finset.univ.toList.map (c γ)).foldr (· ⊞₂ ·) 0) = _
    exact foldr_boxAdd_filter _ _ _ fun τ' _ h => if_neg (by simpa using h)
  have hBoxSumFoldEq : (coneSum Finset.univ fun γ => ((selectedAutomorphisms γ).map (c γ)).foldr (· ⊞₂ ·) 0) =
      (nm.map fun γ => ((selectedAutomorphisms γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map _).foldr (· ⊞₂ ·) 0) = _
    exact foldr_boxAdd_filter _ _ _ fun γ _ hγ => by rw [hListNilOfNoPair γ (by simpa using hγ)]; rfl
  have hMatrixEstimate := Foundations.selector_cone_sum_eq_full w P sc.n a hs E (by convert hE.1) stepSet2 ha0
  have hcone : (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) =
      (nm.map fun γ => ((selectedAutomorphisms γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    rw [← hBoxSumFoldEq, ← hMatrixEstimate]
    congr 1
    funext γ
    rw [← hcin γ]
    rfl
  rw [hout]
  suffices hFoldDistBound : dist (w.reduce2 P ((nm.map boxTerms).foldr (· ⊞₂ ·) 0))
      ((nm.map fun γ => ((selectedAutomorphisms γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤ sc.e by
    calc _ = dist (w.reduce2 P ((nm.map boxTerms).foldr (· ⊞₂ ·) 0))
          ((nm.map fun γ => ((selectedAutomorphisms γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) := by
          congr 1
      _ ≤ sc.e := hFoldDistBound
  have hSlotDistLeEPrime : ∀ γ τ', ∀ hl : (γ, τ') ∈ stepSet2,
      dist (w.reduce2 P ((J ⟨(γ, τ'), hl⟩).Y (X γ))) (w.toBase5.cone2 P sc.n (a (γ, τ')) (E (γ, τ'))) ≤ e' := by
    intro γ τ' hl
    refine hn ⟨(γ, τ'), hl⟩ (Finset.mem_univ _) (E (γ, τ')) ⟨hEachENondeg (γ, τ'), ?_⟩
    have h1 := hE.2 γ τ'
    convert h1 using 4 with o
    exact congrArg (w.primePowerReduction P sc.n) (w.galoisIntegerLift_eq_smul τ' (X γ) o)
  have hListDistLeEPrime : ∀ γ ∈ nm, ∀ τ' ∈ selectedAutomorphisms γ, dist (w.reduce2 P (y γ τ')) (c γ τ') ≤ e' := by
    intro γ _ τ' hτ'
    have hl := hPairMemOfListMem γ τ' hτ'
    have hy : y γ τ' = (J ⟨(γ, τ'), hl⟩).Y (X γ) := dif_pos hl
    have hc : c γ τ' = w.toBase5.cone2 P sc.n (a (γ, τ')) (E (γ, τ')) := if_pos hl
    rw [hy, hc]
    exact hSlotDistLeEPrime γ τ' hl
  have hB : dist ((nm.map fun γ => ((selectedAutomorphisms γ).map fun τ' => w.reduce2 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((selectedAutomorphisms γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((selectedAutomorphisms γ).length : ℝ)).sum * e' + nm.length * 0 := by
    rw [← sum_map_mul_add]
    refine (dist_foldr_boxAdd_le _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    refine (dist_foldr_boxAdd_le _ _ _).trans ?_
    calc ((selectedAutomorphisms γ).map fun τ' => dist (w.reduce2 P (y γ τ')) (c γ τ')).sum ≤ ((selectedAutomorphisms γ).map fun _ => e').sum :=
          List.sum_le_sum fun τ' hτ' => hListDistLeEPrime γ hγ τ' hτ'
      _ = ((selectedAutomorphisms γ).length : ℝ) * e' + 0 := by simp
  have hA : dist ((nm.map fun γ => w.reduce2 P (boxTerms γ)).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((selectedAutomorphisms γ).map fun τ' => w.reduce2 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((selectedAutomorphisms γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N)) := by
    rw [← sum_map_mul_add]
    refine (dist_foldr_boxAdd_le _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    have := hi γ (List.mem_toFinset.2 hγ)
    rw [hTwentyNCancel] at this
    linarith
  calc _ ≤ _ := dist_triangle4 _ ((nm.map fun γ => w.reduce2 P (boxTerms γ)).foldr (· ⊞₂ ·) 0)
        ((nm.map fun γ => ((selectedAutomorphisms γ).map fun τ' => w.reduce2 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) _
    _ ≤ (2 * (nm.map f).sum + 20 * N * e' + sc.e / 4) +
        ((nm.map fun γ => ((selectedAutomorphisms γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N))) +
        ((nm.map fun γ => ((selectedAutomorphisms γ).length : ℝ)).sum * e' + nm.length * 0) := add_le_add (add_le_add hm hA) hB
    _ ≤ sc.e := by
        rw [hSumFExpand, hTwentyNCancel]
        nlinarith

end Setup2

end ZeroEstimates.Field.Quantitative2
