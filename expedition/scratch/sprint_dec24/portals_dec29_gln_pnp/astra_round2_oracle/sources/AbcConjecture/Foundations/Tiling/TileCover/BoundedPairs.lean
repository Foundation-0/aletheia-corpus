module

public import AbcConjecture.Foundations.Tiling.TileCover.BreakPoints
public import AbcConjecture.Foundations.Tiling.TileCover.UnitTensors

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.TileCover

variable {I : Finset Bit} {x : LeveledPartitionParty Bit} {j : ℕ}

theorem logLabelCount_nonneg (Y : Var Bit) : 0 ≤ logLabelCount Y I j := Real.log_natCast_nonneg _

theorem logLabelCount_le (Y : Var Bit) : logLabelCount Y I j ≤ 2 ^ j * Real.log (Fintype.card (Cube I)) := by
  classical
  have h : #(univ.image (Words.lab Y : Words I j → Labels I j)) ≤ Fintype.card (Cube I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (Cube I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (Cube I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', logLabelCount]
  rcases Nat.eq_zero_or_pos #(univ.image (Words.lab Y : Words I j → Labels I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem abel_sum {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def reg {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : End (Fin (N i)) :=
  hold (Fin (N i)) (fun α => if α ≤ i then e α * wd j else 0)
    (-(e i * wd j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem exists_partyEnd_frame (hx : ChainPartitionOn I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : Words I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (Cube I))) ∧
      (partyEnd I j x).Img ((End.pi (reg e N j)).comap f) ∧ (End.plain _).Img ((End.pi (reg 0 N j)).comap f) := by
  obtain ⟨n, e, he, h0, hE⟩ := exists_levels fun e (he : e ∈ breakPoints x) => pos_of_mem_breakPoints he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → Var Bit := Fin.snoc (fun α => x (e α)) ⊤
  have hYc : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have hYl : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have hY0 : Y 0 = ⊥ := (hYc 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact hYl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [hYc, hYc]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := exists_frame hj Y hY (hY0 ▸ bot_le) hYl
  have det : ∀ e', Det ((End.pi (reg e' N j)).comap f) fun ω l => f ω l.1 := fun e' =>
    (Det.pi fun i => det_hold _ _ _).comap f
  have word : ∀ {e' ω ω'}, (∀ l, ((End.pi (reg e' N j)).comap f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : breakPoints x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : breakPoints x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((End.pi (reg e N j)).comap f).d ⟨i, some α⟩ = (partyEnd I j x).d (some u) := fun u α i hα hi => by
    simp only [End.comap, End.pi, reg, hold, partyEnd, partyEndAtLevels, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, det_img (det_partyEndAtLevels _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    det_img (Det.plain _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, logLabelCount_le (I := I) (j := j) (Y i.castSucc), logLabelCount_nonneg (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.lab (x u) = ω'.lab (x u)
      rw [← hα, ← hYc]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -latWt x I j = ∑ i, -(e i * wd j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [latWt_eq_sum hx.1.1 e he h0 (hE.symm ▸ breaksIn_breakPoints_of_plus hx.1.1)]
    simp only [← hYc, Fintype.card_fin, hN]
    rw [← abel_sum e h0 (fun i => logLabelCount (Y i) I j) (by rw [hYl, logLabelCount_top]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [End.plain, End.comap, End.pi, reg, hold]

private theorem reg_mem {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * wd j else 0) ∈ Set.Icc 0 (e i * wd j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (wd_pos j).le, mul_le_mul_of_nonneg_right (he h) (wd_pos j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (wd_pos j).le⟩

private theorem ex_pair_reg (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (he' : Monotone e') (h0' : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (pair s (End.pi (reg e N j)) (End.pi (reg e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (ex_pair_pi_le F hs.le hG (fun i => det_hold _ _ _) fun i => det_hold _ _ _).trans
    (prod_le_prod₀ (fun i _ => WeightedPlacedTensor.ex_nonneg _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (ex_pair_hold F (mul_nonneg (h0 i) (wd_pos j).le) (mul_nonneg (h0' i) (wd_pos j).le)
    (reg_mem he h0 j i) (reg_mem he' h0' j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, wd_sq]
  field_simp
  ring

private theorem pair_plain_bdd (F : Flat) (hx : ChainPartitionOn I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (pair s (End.plain _) (partyEnd I j x)).ex F G ≤ B ∧ (pair s (partyEnd I j x) (End.plain _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := exists_partyEnd_frame hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (Cube I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (Words.nonempty hj).map f
  constructor
  · refine (WeightedPlacedTensor.Img.ex_le F (pair_img h₂ h₁) hG).trans ?_
    rw [ex_pair_comap]
    simpa using ex_pair_reg F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (WeightedPlacedTensor.Img.ex_le F (pair_img h₁ h₂) hG).trans ?_
    rw [ex_pair_comap]
    simpa using ex_pair_reg F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem pair_partyEnd_bdd (F : Flat) {x y : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) (hy : ChainPartitionOn I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (pair s (partyEnd I j y) (partyEnd I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := pair_plain_bdd F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := pair_plain_bdd F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := WeightedPlacedTensor.Img.ex_le F (pair_cut_mid (s / 2) (s / 2) (partyEnd I j y) (partyEnd I j x)) hs
  rw [add_halves, WeightedPlacedTensor.ex_mul, ex_shift] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (WeightedPlacedTensor.ex_nonneg _ _ _) ((WeightedPlacedTensor.ex_nonneg _ _ _).trans (hB j hj).1))

end AbcFoundations.Tiling.TileCover
