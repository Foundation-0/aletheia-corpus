import CombinatorialGames.Checker
import CombinatorialGames.PartizanConway

/-!
# Soundness of the certificate checker

`check_sound` turns every accepted certificate into the statement about games that it claims.
-/

namespace CombinatorialGames

/-! ## What an accepted certificate means -/

open IGame PGame

/-- The value relation named by a sign. -/
def RelSign (c : Int) (G H : PGame) : Prop :=
  (c = -1 ∧ G < H) ∨ (c = 0 ∧ G ≈ H) ∨ (c = 1 ∧ H < G)

/-- The relation named by a sign when the two games may be fuzzy. -/
def FuzzySign (c : Int) (G H : PGame) : Prop :=
  (c = -1 ∧ G < H) ∨ (c = 0 ∧ G ∥ H) ∨ (c = 1 ∧ H < G)

/-- Nim: the Grundy value, the winner, and a legal winning move when one is given. -/
def NimClaim (heaps : List Nat) (s : Nat) (mv : List Nat) : Prop :=
  grundy (nimHeaps heaps) = s ∧
    ((mv = [] ∧ PPos (nimHeaps heaps)) ∨
      ∃ i m, mv = [i, m] ∧ NPos (nimHeaps heaps) ∧
        nimHeaps (heaps.set i m) ∈ (nimHeaps heaps).opts ∧ PPos (nimHeaps (heaps.set i m)))

theorem checkNim_sound {heaps : List Nat} {s : Nat} {mv : List Nat}
    (h : checkNim heaps s mv = none) : NimClaim heaps s mv := by
  unfold checkNim at h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    rename_i h1 h2
    have h1 := Decidable.not_not.mp h1
    have h2 := Decidable.not_not.mp h2
    exact ⟨by rw [grundy_nimHeaps, h1], .inl ⟨rfl, (bouton _).mpr (h1.trans h2)⟩⟩
  · rename_i i m
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i h1 h2 h3 h4
    have h1 := Decidable.not_not.mp h1
    have h3 := Decidable.not_not.mp h3
    have h4 := Decidable.not_not.mp h4
    have hi : i < heaps.length := by
      refine Nat.lt_of_not_le fun hle => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle] at h3
      exact absurd h3 (Nat.not_lt_zero m)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h3
    exact ⟨by rw [grundy_nimHeaps, h1], .inr ⟨i, m, rfl,
      (bouton_nPos _).mpr (by rw [h1]; exact h2),
      mem_opts_nimHeaps.mpr ⟨i, m, hi, h3, rfl⟩, (bouton _).mpr h4⟩⟩
  · cases h

/-- Nimber field operation inside the block of level `k`. -/
def FieldClaim (k a b s p i : Nat) : Prop :=
  a < 2 ^ 2 ^ k ∧ b < 2 ^ 2 ^ k ∧ a ^^^ b = s ∧ a ⊗ b = p ∧ (a ≠ 0 → i < 2 ^ 2 ^ k ∧ a ⊗ i = 1)

theorem checkField_sound {k a b s p i : Nat} (h : checkField k a b s p i = none) :
    FieldClaim k a b s p i := by
  unfold checkField at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2 h3 h4
  obtain ⟨ha, hb⟩ := Decidable.not_not.mp h1
  have h3 := Decidable.not_not.mp h3
  have h4 := Decidable.not_not.mp h4
  rw [mulF_eq ha hb] at h3
  refine ⟨ha, hb, Decidable.not_not.mp h2, h3, fun h0 => ?_⟩
  rcases h4 with h4 | ⟨_, hi, h4⟩
  · exact absurd h4.1 h0
  · rw [mulF_eq ha hi] at h4; exact ⟨hi, h4⟩

/-- The block of exponent `m` is not closed, and `m` is not a power of two. -/
def EscapeClaim (m x y p : Nat) : Prop :=
  x < 2 ^ m ∧ y < 2 ^ m ∧ x ⊗ y = p ∧ 2 ^ m ≤ p ∧ ∀ k, m ≠ 2 ^ k

theorem checkEscape_sound {m x y p : Nat} (hm : m ≤ 32) (h : checkEscape m x y p = none) :
    EscapeClaim m x y p := by
  unfold checkEscape at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2 h3
  obtain ⟨hx, hy⟩ := Decidable.not_not.mp h1
  have h2 := Decidable.not_not.mp h2
  have hb : 2 ^ m ≤ fermat 5 := Nat.pow_le_pow_right (by omega) hm
  rw [mulF_eq (Nat.lt_of_lt_of_le hx hb) (Nat.lt_of_lt_of_le hy hb)] at h2
  refine ⟨hx, hy, h2, Nat.le_of_not_lt h3, fun k hk => ?_⟩
  have := (two_pow_block_closed_iff m).mpr (.inr ⟨k, hk⟩) x hx y hy
  omega

/-- The table is the Grundy sequence, with exact preperiod and period. -/
def PeriodClaim (S : List Nat) (pre p : Nat) (vals : List Nat) : Prop :=
  (∀ n, subGrundy S n = periodicSeq pre p vals n) ∧ ExactPeriod (subGrundy S) pre p

theorem checkPeriod_sound {S : List Nat} {pre p : Nat} {vals : List Nat}
    (h : checkPeriod S pre p vals = none) : PeriodClaim S pre p vals := by
  unfold checkPeriod at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2 h3 h4
  have h2 := Decidable.not_not.mp h2
  have h3 := Decidable.not_not.mp h3
  have hp : 0 < p := by omega
  have hv : ∀ n, subGrundy S n = periodicSeq pre p vals n := by
    refine subGrundy_of_window hp (fun s hs => le_listMax hs) fun n hn => ?_
    have := List.all_eq_true.mp h2 n (List.mem_range.mpr hn)
    exact eq_of_beq this
  refine ⟨hv, hp, fun n hn => ?_, fun q h0 hq hall => ?_, fun r hr hall => ?_⟩
  · rw [hv, hv]; exact periodicSeq_add hn
  · have h5 := List.all_eq_true.mp h3 q (List.mem_range.mpr hq)
    rw [Bool.or_eq_true] at h5
    rcases h5 with h5 | h5
    · have := eq_of_beq h5; omega
    · obtain ⟨i, _, h6⟩ := List.any_eq_true.mp h5
      have h7 := hall (pre + i) (by omega)
      rw [hv, hv] at h7
      rw [h7] at h6
      simp at h6
  · have h7 := hall (pre - 1) (by omega)
    rw [hv, hv] at h7
    exact h4 ⟨by omega, h7⟩

/-- **Exact preperiod 8 and exact period 3** for `{2, 4, 7}`, from its certificate. -/
theorem exactPeriod_2_4_7 : ExactPeriod (subGrundy [2, 4, 7]) 8 3 :=
  (checkPeriod_sound (vals := [0, 0, 1, 1, 2, 2, 0, 3, 1, 0, 2]) (by decide +kernel)).2

theorem phiOk_iff {n a : Nat} : phiOk n a = true ↔ a = beattyPhi n := by
  unfold phiOk
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← isPhiFloor_iff_nat,
    ← beattyPhi_eq_iff]
  exact eq_comm

theorem coldOk_iff {x y : Nat} : coldOk x y = true ↔ PPos (wythoff x y) := by
  rw [wythoff_theorem, cold_iff]
  unfold coldOk
  split
  · rename_i h
    rw [phiOk_iff]
    refine ⟨fun h1 => .inl ⟨h, h1⟩, ?_⟩
    rintro (h1 | ⟨h1, h2⟩)
    · exact h1.2
    · obtain rfl : x = y := by omega
      exact h2
  · rename_i h
    rw [phiOk_iff]
    refine ⟨fun h1 => .inr ⟨by omega, h1⟩, ?_⟩
    rintro (h1 | h1)
    · omega
    · exact h1.2

theorem wythoffMoveOk_sound {x y x' y' : Nat} (h : wythoffMoveOk x y x' y' = true) :
    WythoffMove x y x' y' := by
  unfold wythoffMoveOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨⟨h1, h2⟩, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨x - x', by omega, by omega, by omega⟩)

/-- A Wythoff term, and a position that is lost, or won by the given move. -/
def WythoffClaim (n a b x y : Nat) (mv : List Nat) : Prop :=
  a = wythoffA n ∧ a = beattyPhi n ∧ b = wythoffB n ∧
    ((mv = [] ∧ PPos (wythoff x y)) ∨
      ∃ x' y', mv = [x', y'] ∧ NPos (wythoff x y) ∧ WythoffMove x y x' y' ∧
        PPos (wythoff x' y'))

theorem checkWythoff_sound {n a b x y : Nat} {mv : List Nat}
    (h : checkWythoff n a b x y mv = none) : WythoffClaim n a b x y mv := by
  unfold checkWythoff at h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i h1 h2 h3
    have h1 := phiOk_iff.mp (Decidable.not_not.mp h1)
    have h2 := Decidable.not_not.mp h2
    exact ⟨by rw [wythoffA_eq_beattyPhi, h1], h1, by rw [wythoffB_eq, h2, h1],
      .inl ⟨rfl, coldOk_iff.mp (Decidable.not_not.mp h3)⟩⟩
  · rename_i x' y'
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i h1 h2 h3 h4
    have h1 := phiOk_iff.mp (Decidable.not_not.mp h1)
    have h2 := Decidable.not_not.mp h2
    have h3 := wythoffMoveOk_sound (Decidable.not_not.mp h3)
    have h4 := coldOk_iff.mp (Decidable.not_not.mp h4)
    exact ⟨by rw [wythoffA_eq_beattyPhi, h1], h1, by rw [wythoffB_eq, h2, h1],
      .inr ⟨x', y', rfl, ⟨_, mem_opts_wythoff.mpr ⟨x', y', h3, rfl⟩, h4⟩, h3, h4⟩⟩
  · cases h

theorem scale_eq (k : Int) (n : Nat) : scale k n = k * 2 ^ n := by
  unfold scale; push_cast; rfl

/-- Order and sum of two dyadic games. -/
def DyadicClaim (k1 : Int) (n1 : Nat) (k2 : Int) (n2 : Nat) (c ks : Int) (ns : Nat) : Prop :=
  RelSign c (dyadic k1 n1) (dyadic k2 n2) ∧ dyadic k1 n1 + dyadic k2 n2 ≈ dyadic ks ns

theorem checkDyadic_sound {k1 k2 c ks : Int} {n1 n2 ns : Nat}
    (h : checkDyadic k1 n1 k2 n2 c ks ns = none) : DyadicClaim k1 n1 k2 n2 c ks ns := by
  unfold checkDyadic at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2
  have h1 := Decidable.not_not.mp h1
  have h2 := Decidable.not_not.mp h2
  simp only [scale_eq] at h1 h2
  constructor
  · unfold sign at h1
    split at h1
    · exact .inl ⟨h1.symm, (dyadic_lt_iff _ _ _ _).mpr ‹_›⟩
    split at h1
    · exact .inr (.inr ⟨h1.symm, (dyadic_lt_iff _ _ _ _).mpr ‹_›⟩)
    · exact .inr (.inl ⟨h1.symm, (dyadic_equiv_iff _ _ _ _).mpr (by omega)⟩)
  · exact PGame.equiv_trans (dyadic_add _ _ _ _) ((dyadic_equiv_iff _ _ _ _).mpr h2)

/-- Finite multiples of up against a dyadic game. -/
def GapClaim (m : Nat) (k : Int) (n : Nat) (c : Int) : Prop :=
  RelSign c (nsmul m up) (dyadic k n)

theorem checkGap_sound {m n : Nat} {k c : Int} (h : checkGap m k c = none) : GapClaim m k n c := by
  unfold checkGap at h
  split at h
  · cases h
  rename_i h1
  have h1 := Decidable.not_not.mp h1
  have hs := allSmall_nsmul allSmall_up m
  unfold gapSign at h1
  split at h1
  · exact .inl ⟨h1.symm, allSmall_lt_of_pos hs ‹_›⟩
  split at h1
  · exact .inr (.inr ⟨h1.symm, lt_allSmall_of_neg hs ‹_›⟩)
  have hk : k = 0 := by omega
  rw [GapClaim, hk]
  split at h1
  · rename_i h0
    rw [h0]
    refine .inr (.inl ⟨h1.symm, ?_⟩)
    rw [dyadic_zero]; exact PGame.equiv_refl 0
  · refine .inr (.inr ⟨h1.symm, ?_⟩)
    rw [dyadic_zero]; exact nsmul_up_pos (by omega)

/-- A switch against a dyadic game; zero means fuzzy. -/
def SwitchClaim (k : Int) (n : Nat) (l : Int) (e : Nat) (c : Int) : Prop :=
  0 < dyadic k n ∧ FuzzySign c (switch (dyadic k n)) (dyadic l e)

theorem checkSwitch_sound {k l c : Int} {n e : Nat} (h : checkSwitch k n l e c = none) :
    SwitchClaim k n l e c := by
  unfold checkSwitch at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2
  have h1 := Decidable.not_not.mp h1
  have h2 := Decidable.not_not.mp h2
  refine ⟨dyadic_pos_iff.mpr h1, ?_⟩
  simp only [scale_eq] at h2
  unfold switchSign at h2
  split at h2
  · exact .inl ⟨h2.symm, (switch_lt_iff h1 _ _).mpr ((dyadic_lt_iff _ _ _ _).mpr ‹_›)⟩
  split at h2
  · refine .inr (.inr ⟨h2.symm, (lt_switch_iff h1 _ _).mpr ?_⟩)
    rw [dyadic_neg, dyadic_lt_iff, Int.neg_mul]; assumption
  · refine .inr (.inl ⟨h2.symm, (switch_fuzzy_iff h1 _ _).mpr ?_⟩)
    rw [dyadic_neg, dyadic_le_iff, dyadic_le_iff, Int.neg_mul]; omega

/-- The statement a certificate makes about games. Malformed certificates claim nothing true. -/
def Claim (c : Cert) : Prop :=
  match c.tag, c.fields with
  | 1, [h, [s], mv] => NimClaim (nats h) s.toNat (nats mv)
  | 2, [[k], [a, b], [s, p, i]] =>
    FieldClaim k.toNat a.toNat b.toNat s.toNat p.toNat i.toNat
  | 3, [[m], [x, y, p]] => EscapeClaim m.toNat x.toNat y.toNat p.toNat
  | 4, [S, [pre, p], vals] => PeriodClaim (nats S) pre.toNat p.toNat (nats vals)
  | 5, [[n, a, b], [x, y], mv] =>
    WythoffClaim n.toNat a.toNat b.toNat x.toNat y.toNat (nats mv)
  | 6, [[k1, n1], [k2, n2], [s], [ks, ns]] =>
    DyadicClaim k1 n1.toNat k2 n2.toNat s ks ns.toNat
  | 7, [[m], [k, n], [s]] => GapClaim m.toNat k n.toNat s
  | 8, [[k, n], [l, e], [s]] => SwitchClaim k n.toNat l e.toNat s
  | _, _ => False

theorem runNim_sound {f : List (List Int)} (h : runNim f = none) : Claim ⟨1, f⟩ := by
  unfold runNim at h
  split at h
  · split at h
    · exact checkNim_sound h
    · cases h
  · cases h
  · cases h

theorem runField_sound {f : List (List Int)} (h : runField f = none) : Claim ⟨2, f⟩ := by
  unfold runField at h
  split at h
  · split at h
    · exact checkField_sound h
    · cases h
  · cases h
  · cases h

theorem runEscape_sound {f : List (List Int)} (h : runEscape f = none) : Claim ⟨3, f⟩ := by
  unfold runEscape at h
  split at h
  · split at h
    · rename_i hr
      refine checkEscape_sound ?_ h
      simp only [inRange, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
      omega
    · cases h
  · cases h
  · cases h

theorem runPeriod_sound {f : List (List Int)} (h : runPeriod f = none) : Claim ⟨4, f⟩ := by
  unfold runPeriod at h
  split at h
  · split at h
    · exact checkPeriod_sound h
    · cases h
  · cases h
  · cases h

theorem runWythoff_sound {f : List (List Int)} (h : runWythoff f = none) : Claim ⟨5, f⟩ := by
  unfold runWythoff at h
  split at h
  · split at h
    · exact checkWythoff_sound h
    · cases h
  · cases h
  · cases h

theorem runDyadic_sound {f : List (List Int)} (h : runDyadic f = none) : Claim ⟨6, f⟩ := by
  unfold runDyadic at h
  split at h
  · split at h
    · exact checkDyadic_sound h
    · cases h
  · cases h
  · cases h

theorem runGap_sound {f : List (List Int)} (h : runGap f = none) : Claim ⟨7, f⟩ := by
  unfold runGap at h
  split at h
  · split at h
    · exact checkGap_sound h
    · cases h
  · cases h
  · cases h

theorem runSwitch_sound {f : List (List Int)} (h : runSwitch f = none) : Claim ⟨8, f⟩ := by
  unfold runSwitch at h
  split at h
  · split at h
    · exact checkSwitch_sound h
    · cases h
  · cases h
  · cases h

/-- **Soundness.** Every accepted certificate makes a true statement. -/
theorem check_sound {c : Cert} (h : check c = none) : Claim c := by
  obtain ⟨tag, f⟩ := c
  unfold check at h
  split at h
  · rename_i ht; cases ht; exact runNim_sound h
  · rename_i ht; cases ht; exact runField_sound h
  · rename_i ht; cases ht; exact runEscape_sound h
  · rename_i ht; cases ht; exact runPeriod_sound h
  · rename_i ht; cases ht; exact runWythoff_sound h
  · rename_i ht; cases ht; exact runDyadic_sound h
  · rename_i ht; cases ht; exact runGap_sound h
  · rename_i ht; cases ht; exact runSwitch_sound h
  · cases h

end CombinatorialGames
