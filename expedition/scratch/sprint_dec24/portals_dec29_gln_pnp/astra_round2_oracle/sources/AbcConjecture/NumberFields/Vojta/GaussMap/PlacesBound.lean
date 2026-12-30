module
public import AbcConjecture.NumberFields.Vojta.GaussMap.PluckerLocalBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Gauss.PlacesBoundSum
open Finset NumberField Height Module

theorem exists_finset_finitePlace {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hne
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi hne

theorem logHeight_eq_sum {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra hwT
      exact hw (hout w hwT))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end AbcNumberFields.V.Gauss.PlacesBoundSum

namespace AbcNumberFields.V.Gauss
open Finset NumberField Height Module System GaussHyp PlacesBoundSum PlacesBoundLocal

theorem placesBound : PlacesBound := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => exists_frame_infinitePlace S h hl hN w
  have hfin := fun w : FinitePlace F => exists_frame_finitePlace S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu hbb using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨T1, hT1⟩ := exists_finset_finitePlace x
  obtain ⟨T2, hT2⟩ := exists_finset_finitePlace (S.plucker v)
  obtain ⟨T3, hT3⟩ := exists_finset_finitePlace (fun k : S.Frame => S.frameJac lead x v k)
  set T := T1 ∪ T2 ∪ T3 with hT
  have hT1' : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hT2' : ∀ w ∉ T, w ∉ T2 := fun w hw h2 => hw (by simp [hT, h2])
  have hT3' : ∀ w ∉ T, w ∉ T3 := fun w hw h3 => hw (by simp [hT, h3])
  have hid : S.plucker v ⟨Sum.inl, rfl⟩ = 1 := by
    have hv := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [hv, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.plucker v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.plucker v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set Jv : InfinitePlace F → ℝ := fun w => Real.log (w (S.frameJac lead x v (a w))) with hJv
  set Jw : FinitePlace F → ℝ := fun w => Real.log (w (S.frameJac lead x v (b w))) with hJw
  have hH : logHeight (S.plucker v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    logHeight_eq_sum (S.plucker v) ⟨Sum.inl, rfl⟩ hid T fun w hw i hi => hT2 w (hT2' w hw) i hi
  have hB : ∀ s, blockHeight S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    logHeight_eq_sum (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => hT1 w (hT1' w hw) l hl'
  have hF : frameSum (S.frameJac lead x v) (S.frameU lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Jv w + ∑ w ∈ T, Jw w := by
    rw [frameSum]
    congr 1
    refine (finsum_congr (g := Jw) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.frameU lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      rw [if_neg hn, sub_zero, hJw]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hwT
    apply hw
    simp only [hJw]
    rw [hT3 w (hT3' w hwT) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ Jv w + ∑ s, M s w + c0 := by
    intro w
    have hJpos : 0 < w (S.frameJac lead x v (a w)) := w.1.pos (ha w).1
    have hMpos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hPpos : 0 < ⨆ J, w (S.plucker v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hid, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have hprod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hMpos s
    have hle : (⨆ J, w (S.plucker v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameJac lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have hlog := Real.log_le_log hPpos hle
    rw [Real.log_mul hK.ne' (mul_pos hprod hJpos).ne', Real.log_mul hprod.ne' hJpos.ne',
      Real.log_prod (fun s _ => (hMpos s).ne'), ← mul_pow, Real.log_pow] at hlog
    simp only [hP, hJv, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ Jw w + ∑ s, M' s w := by
    intro w
    have hJpos : 0 < w (S.frameJac lead x v (b w)) := w.1.pos (hb w).1
    have hMpos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hPpos : 0 < ⨆ J, w (S.plucker v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hid, map_one]))
    have hprod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hMpos s
    have hle : (⨆ J, w (S.plucker v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameJac lead x v (b w)) :=
      Real.iSup_le (hbb w) (by positivity)
    have hlog := Real.log_le_log hPpos hle
    rw [Real.log_mul hprod.ne' hJpos.ne', Real.log_prod (fun s _ => (hMpos s).ne')] at hlog
    simp only [hP', hJw, hM']
    linarith
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Jv w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * Jv w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, hmult,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, Jw w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (Jw w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e3 : ∑ s, blockHeight S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, e3]
  linarith

end AbcNumberFields.V.Gauss
