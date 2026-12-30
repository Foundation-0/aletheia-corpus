module
public import AbcConjecture.NumberFields.Vojta.Effective.FrameInequality.Statement
public import AbcConjecture.NumberFields.Vojta.GaussMap.PlacesBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open Finset NumberField Height Module AbcNumberFields.V.Gauss System GaussHyp PlacesBoundSum PlacesBoundLocal
open Fintype (card)

private theorem plucker_le_frameSum (S : System) (lead : S.B → S.σ) (hl : S.IsLead lead) (F : Type) [Field F]
    [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.Hyp x v) (hN : S.NormalAt lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameJac lead x v (a w) ≠ 0) ∧ (∀ w, S.frameJac lead x v (b w) ≠ 0) ∧
      logHeight (S.plucker v) ≤ frameSum (S.frameJac lead x v) (S.frameU lead x) a b +
        ∑ s, blockHeight S.β x (S.β (.inl s)) +
          Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => exists_frame_infinitePlace S h hl hN w
  have hfin := fun w : FinitePlace F => exists_frame_finitePlace S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu hbb using hfin
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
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
      simp only [hn, ↓reduceIte, sub_zero, hJw]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hwT
    apply hw
    show Real.log (w (S.frameJac lead x v (b w))) = 0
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

private theorem mul_le_pow_self {k n : ℕ} (hk : k ≤ n) : k * ((k + 1) * 3) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hk]
  have h3 : n + 2 ≤ (n + 2) ^ n := Nat.le_self_pow hn.ne' _
  have hp : (n + 2) ^ (n + 2) = (n + 2) ^ n * (n + 2) ^ 2 := pow_add _ _ _
  have hkk : k * ((k + 1) * 3) ≤ n * ((n + 1) * 3) := Nat.mul_le_mul hk (Nat.mul_le_mul_right _ (by omega))
  rw [hp]
  nlinarith

private theorem const_le {G G' : ℕ → ℕ} (hG : Lift G G') (k n : ℕ) (hk : k ≤ n) :
    (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ G' n := by
  have hid : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  have hit : G n ≤ G^[99] n := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hid 98 (G n)
  have hnat : k * ((k + 1) * 3) ≤ G' n := ((mul_le_pow_self hk).trans (hG.1.2 n)).trans (hit.trans (hG.2 n))
  have hlog : Real.log (((k : ℝ) + 1) * 3) ≤ ((k : ℝ) + 1) * 3 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ (k : ℝ) * (((k : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ G' n := by exact_mod_cast hnat

theorem placesBoundWithOf : PlacesBoundWithOf := by
  intro G G' hG S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := plucker_le_frameSum S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  have hc := const_le hG (card S.σ) (card (S.σ ⊕ S.ν)) (by rw [Fintype.card_sum]; omega)
  gcongr

end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
