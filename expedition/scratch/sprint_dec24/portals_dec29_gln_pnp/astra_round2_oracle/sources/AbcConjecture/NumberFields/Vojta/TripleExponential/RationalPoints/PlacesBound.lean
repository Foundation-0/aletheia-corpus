module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints
public import AbcConjecture.NumberFields.Vojta.GaussMap.PlacesBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open Finset NumberField Height Module AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities AbcNumberFields.V.Gauss GaussHyp System
  PlacesBoundSum PlacesBoundLocal

private theorem logHeight_plucker_le (S : System) (lead : S.B → S.σ) (hl : S.IsLead lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.Hyp x v) (hN : S.NormalAt lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameJac lead x v (a w) ≠ 0) ∧ (∀ w, S.frameJac lead x v (b w) ≠ 0) ∧
      logHeight (S.plucker v) ≤ frameSum (S.frameJac lead x v) (S.frameU lead x) a b +
        ∑ s, blockHeight S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => exists_frame_infinitePlace S h hl hN w
  choose b hb hbu hbb using fun w : FinitePlace F => exists_frame_finitePlace S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, hT1⟩ := exists_finset_finitePlace x
  obtain ⟨T2, hT2⟩ := exists_finset_finitePlace (S.plucker v)
  obtain ⟨T3, hT3⟩ := exists_finset_finitePlace (fun k : S.Frame => S.frameJac lead x v k)
  set T := T1 ∪ T2 ∪ T3 with hT
  have hT1' : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hT2' : ∀ w ∉ T, w ∉ T2 := fun w hw h2 => hw (by simp [hT, h2])
  have hT3' : ∀ w ∉ T, w ∉ T3 := fun w hw h3 => hw (by simp [hT, h3])
  have hid : S.plucker v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.plucker v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.plucker v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set Jv : InfinitePlace F → ℝ := fun w => Real.log (w (S.frameJac lead x v (a w))) with hJv
  set Jw : FinitePlace F → ℝ := fun w => Real.log (w (S.frameJac lead x v (b w))) with hJw
  have hH : logHeight (S.plucker v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    logHeight_eq_sum (S.plucker v) ⟨Sum.inl, rfl⟩ hid T fun w hw i hi => hT2 w (hT2' w hw) i hi
  have hB : ∀ s, blockHeight S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    logHeight_eq_sum (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => hT1 w (hT1' w hw) l hl'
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
    dsimp only
    rw [hT3 w (hT3' w hwT) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ Jv w + ∑ s, M s w + c0 := by
    intro w
    have hJpos : 0 < w (S.frameJac lead x v (a w)) := w.1.pos (ha w).1
    have hMw : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have hPw : 0 < ⨆ J, w (S.plucker v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hid, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have hprod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => hMw s
    have hle : (⨆ J, w (S.plucker v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameJac lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have hlog := Real.log_le_log hPw hle
    rw [Real.log_mul hK.ne' (mul_pos hprod hJpos).ne', Real.log_mul hprod.ne' hJpos.ne',
      Real.log_prod (fun s _ => (hMw s).ne'), ← mul_pow, Real.log_pow] at hlog
    simp only [hP, hJv, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ Jw w + ∑ s, M' s w := by
    intro w
    have hJpos : 0 < w (S.frameJac lead x v (b w)) := w.1.pos (hb w).1
    have hMw : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have hPw : 0 < ⨆ J, w (S.plucker v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hid, map_one]))
    have hprod : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => hMw s
    have hle : (⨆ J, w (S.plucker v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameJac lead x v (b w)) :=
      Real.iSup_le (hbb w) (by positivity)
    have hlog := Real.log_le_log hPw hle
    rw [Real.log_mul hprod.ne' hJpos.ne', Real.log_prod (fun s _ => (hMw s).ne')] at hlog
    simp only [hP', hJw, hM']
    linarith
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Jv w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * Jv w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          hmult, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, Jw w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (Jw w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e3 : ∑ s, blockHeight S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, e3]
  linarith

private theorem card_mul_log_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (hS : Step a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hid : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have h9 : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le hid 8 (G m)).trans (h9 ▸ hS.2 m)
  have hpow : n * ((n + 1) * 3) ≤ fair a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h6 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans h6))
  have hlog : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (hpow.trans (hS.1.2 m)).trans hG

theorem leafPlacesBoundWith_holds : Leaf PlacesBoundWith := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := logHeight_plucker_le S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact card_mul_log_le_of_step hS S.σ S.ν

end AbcNumberFields.V.Four
