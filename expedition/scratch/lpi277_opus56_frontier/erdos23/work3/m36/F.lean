import DA
import DB
import S
namespace Erdos23E2E
--BEGIN

/-! ## From the certificates to graphs -/

theorem maskA_fin : ∀ a b c : Fin 3, ok3 maskA a.val b.val c.val = true ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val ≠ 2) ∨ (a.val = 1 ∧ c.val = 1 ∧ b.val ≠ 2) ∨ (b.val = 1 ∧ c.val = 1 ∧ a.val ≠ 2) ∨
    (a.val = 1 ∧ b.val = 2 ∧ c.val = 2) ∨ (a.val = 2 ∧ b.val = 1 ∧ c.val = 2) ∨ (a.val = 2 ∧ b.val = 2 ∧ c.val = 1) := by decide +kernel
/-- The colour triples allowed by the mask of Theorem A. -/
theorem maskA_spec (a : Nat) (ha : a < 3) (b : Nat) (hb : b < 3) (c : Nat) (hc : c < 3) :
    ok3 maskA a b c = true ∨
    (a = 1 ∧ b = 1 ∧ c ≠ 2) ∨ (a = 1 ∧ c = 1 ∧ b ≠ 2) ∨ (b = 1 ∧ c = 1 ∧ a ≠ 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) := maskA_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

theorem maskB_fin : ∀ a b c : Fin 3, ok3 maskB a.val b.val c.val = true ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val ≠ 2) ∨ (a.val = 1 ∧ c.val = 1 ∧ b.val ≠ 2) ∨ (b.val = 1 ∧ c.val = 1 ∧ a.val ≠ 2) := by decide +kernel
/-- The colour triples allowed by the mask of Theorem B. -/
theorem maskB_spec (a : Nat) (ha : a < 3) (b : Nat) (hb : b < 3) (c : Nat) (hc : c < 3) :
    ok3 maskB a b c = true ∨
    (a = 1 ∧ b = 1 ∧ c ≠ 2) ∨ (a = 1 ∧ c = 1 ∧ b ≠ 2) ∨ (b = 1 ∧ c = 1 ∧ a ≠ 2) := maskB_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

section Final
variable {N : Nat} {adj : Fin N → Fin N → Bool}

theorem cherry1 (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ¬(col adj x y = 1 ∧ col adj x z = 1 ∧ col adj y z ≠ 2) :=
  fun h => h.2.2 (col_cherry hG hT h.1 h.2.1)
theorem cherry2 (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ¬(col adj x y = 1 ∧ col adj y z = 1 ∧ col adj x z ≠ 2) :=
  fun h => h.2.2 (col_cherry hG hT (by rw [col_symm hG]; exact h.1) h.2.1)
theorem cherry3 (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ¬(col adj x z = 1 ∧ col adj y z = 1 ∧ col adj x y ≠ 2) :=
  fun h => h.2.2 (col_cherry hG hT (by rw [col_symm hG]; exact h.1) (by rw [col_symm hG]; exact h.2.1))

theorem okB (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ok3 maskB (col adj x y) (col adj x z) (col adj y z) = true := by
  rcases maskB_spec _ (Nat.lt_succ_of_le (col_le x y)) _ (Nat.lt_succ_of_le (col_le x z)) _
    (Nat.lt_succ_of_le (col_le y z)) with h | h | h | h
  · exact h
  · exact absurd h (cherry1 hG hT x y z)
  · exact absurd h (cherry2 hG hT x y z)
  · exact absurd h (cherry3 hG hT x y z)

theorem okA (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) (x y z : Fin N) :
    ok3 maskA (col adj x y) (col adj x z) (col adj y z) = true := by
  rcases maskA_spec _ (Nat.lt_succ_of_le (col_le x y)) _ (Nat.lt_succ_of_le (col_le x z)) _
    (Nat.lt_succ_of_le (col_le y z)) with h | h | h | h | h | h | h
  · exact h
  · exact absurd h (cherry1 hG hT x y z)
  · exact absurd h (cherry2 hG hT x y z)
  · exact absurd h (cherry3 hG hT x y z)
  · exact (col_no122 hG hT h5 h.1 h.2.1 h.2.2).elim
  · exact (col_no122 hG hT h5 h.2.1 h.1 (by rw [col_symm hG]; exact h.2.2)).elim
  · exact (col_no122 hG hT h5 h.2.2 (by rw [col_symm hG]; exact h.1) (by rw [col_symm hG]; exact h.2.1)).elim

/-- Pointwise sign of the Theorem A row on every five-tuple of vertices. -/
theorem signA (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) (a b c d e : Fin N) :
    Sym (hrow tabA (col adj)) a b c d e ≤ Nat.mul 240 OFF := by
  obtain ⟨s4, s3, s2, s1⟩ := Sym_symm (hrow tabA (col adj))
  refine pointwise enumA_ok (col adj) col_le (col_symm hG) (col_diag hG) (okA hG hT h5)
    (fun a b c d e => Sym (hrow tabA (col adj)) a b c d e ≤ Nat.mul 240 OFF) ?_ ?_ ?_ ?_ ?_ a b c d e
  · intro a b c d e h; rw [s4]; exact h
  · intro a b c d e h; rw [s3]; exact h
  · intro a b c d e h; rw [s2]; exact h
  · intro a b c d e h; rw [s1]; exact h
  · intro a b c d e h
    unfold bodyA at h
    rw [ev_Sym_hrow tabA (col adj) (col_symm hG)] at h
    exact Nat.le_of_ble_eq_true h

/-- Pointwise strict sign of the Theorem B row on every five-tuple of vertices. -/
theorem signB (hG : Simple N adj) (hT : TriangleFree N adj) (a b c d e : Fin N) :
    Nat.succ (Nat.add (Sym (hrow tabB (col adj)) a b c d e) (Nat.mul 4 tauB)) ≤
      Nat.add (Nat.mul 240 OFF) (Nat.mul (Nat.mul 200 tauB) (Sym (walk (col adj)) a b c d e)) := by
  obtain ⟨s4, s3, s2, s1⟩ := Sym_symm (hrow tabB (col adj))
  obtain ⟨t4, t3, t2, t1⟩ := Sym_symm (walk (col adj))
  refine pointwise enumB_ok (col adj) col_le (col_symm hG) (col_diag hG) (okB hG hT)
    (fun a b c d e => Nat.succ (Nat.add (Sym (hrow tabB (col adj)) a b c d e) (Nat.mul 4 tauB)) ≤
      Nat.add (Nat.mul 240 OFF) (Nat.mul (Nat.mul 200 tauB) (Sym (walk (col adj)) a b c d e)))
    ?_ ?_ ?_ ?_ ?_ a b c d e
  · intro a b c d e h; rw [s4, t4]; exact h
  · intro a b c d e h; rw [s3, t3]; exact h
  · intro a b c d e h; rw [s2, t2]; exact h
  · intro a b c d e h; rw [s1, t1]; exact h
  · intro a b c d e h
    unfold bodyB at h
    rw [ev_Sym_hrow tabB (col adj) (col_symm hG), ev_Sym_walk (col adj) (col_symm hG)] at h
    exact Nat.le_of_ble_eq_true h

/-- In a triangle-free graph the closed-walk row counts labelled directed five-cycles. -/
theorem walk_total (hG : Simple N adj) (hT : TriangleFree N adj) :
    S5 (List.finRange N) (toI (walk (col adj))) = orderedC5 N adj := by
  unfold orderedC5
  rw [count5_cast]
  congr 1
  funext a b c d e
  have hw : walk (col adj) a b c d e = (if adj a b then 1 else 0) * ((if adj b c then 1 else 0) *
      ((if adj c d then 1 else 0) * ((if adj d e then 1 else 0) * (if adj e a then 1 else 0)))) := by
    simp only [← col_mod]; rfl
  unfold toI
  rw [hw]
  by_cases h : adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d e = true ∧ adj e a = true
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [walk_isC5 hG hT h1 h2 h3 h4 h5, h1, h2, h3, h4, h5]; rfl
  · have h' : isC5 N adj a b c d e = false := by
      rw [Bool.eq_false_iff]; intro k; exact h (isC5_iff.mp k).2
    rw [h']
    cases h1 : adj a b <;> cases h2 : adj b c <;> cases h3 : adj c d <;> cases h4 : adj d e <;>
      cases h5 : adj e a <;> first | rfl | exact absurd ⟨h1, h2, h3, h4, h5⟩ h

end Final

/-! ## Main theorems -/

/-- **Theorem A.** Every simple graph on `N` vertices without `K_3` and `C_5` has a two-colouring
with at most `N ^ 2 / 49` monochromatic edges. Deleting them leaves a bipartite graph. -/
theorem erdos_odd_girth_7_bipartization (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) :
    ∃ S : Fin N → Bool, 49 * monoEdges N adj S ≤ N * N := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ S : Fin N → Bool, N * N + 1 ≤ 49 * monoEdges N adj S := fun S =>
    Nat.lt_of_not_le fun h => hno ⟨S, h⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : 0 * 0 + 1 ≤ 49 * 0 := hall fun _ => false
      omega
    · exact h
  let v : Fin N := ⟨0, hN⟩
  have hc : Costly (List.finRange N) (col adj) 49 := costly_of hG col_mod hall
  have t := row_total blocksA_ok restA_ok oneA_ok col_le hc v
  have r := rooted_sum blkA222_ok col_le hc v v v
  have hl : 1 ≤ lamSum blkA222.cuts := by decide +kernel
  have ht : blkA222.t = c3 2 2 2 := by decide +kernel
  rw [ht] at r
  rw [col_diag hG v] at t
  have r' := Int.le_trans r t
  have u := S5_le (List.finRange N) (toI (Sym (hrow tabA (col adj)))) (fun _ _ _ _ _ => ((Nat.mul 240 OFF : Nat) : Int))
    fun a b c d e => Int.ofNat_le.mpr (signA hG hT h5 a b c d e)
  rw [S5_Sym, S5_const, List.length_finRange] at u
  generalize S5 (List.finRange N) (toI (hrow tabA (col adj))) = X at u r'
  generalize lamSum blkA222.cuts = L at hl r'
  generalize OFF = o at u r'
  have e : ((N ^ 5 : Nat) : Int) * ((Nat.mul 240 o : Nat) : Int) = 120 * (((N ^ 5 : Nat) : Int) * (2 * o)) := by
    rw [Nat.mul_eq, Int.natCast_mul]; grind
  rw [e] at u
  omega

/-- **Theorem B, labelled count.** `orderedC5` counts labelled directed five-cycles, 10 for each
five-cycle subgraph, so the threshold here is `6000` where the subgraph count has `60000`. -/
theorem erdos23_low_c5_bipartization_ordered (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : 6000 * orderedC5 N adj ≤ N ^ 5) :
    ∃ S : Fin N → Bool, 25 * monoEdges N adj S ≤ N * N := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ S : Fin N → Bool, N * N + 1 ≤ 25 * monoEdges N adj S := fun S =>
    Nat.lt_of_not_le fun h => hno ⟨S, h⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : 0 * 0 + 1 ≤ 25 * 0 := hall fun _ => false
      omega
    · exact h
  let v : Fin N := ⟨0, hN⟩
  have hc : Costly (List.finRange N) (col adj) 25 := costly_of hG col_mod hall
  have t := row_total blocksB_ok restB_ok oneB_ok col_le hc v
  have r := Int.le_trans (rooted_nonneg blocksB_ok restB_ok col_le hc v v v) t
  have u := S5_le (List.finRange N)
    (fun a b c d e => toI (Sym (hrow tabB (col adj))) a b c d e + (4 * (tauB : Int) + 1))
    (fun a b c d e => 240 * (OFF : Int) + 200 * (tauB : Int) * toI (Sym (walk (col adj))) a b c d e)
    fun a b c d e => by
      have h := Int.ofNat_le.mpr (signB hG hT a b c d e)
      simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul] at h
      unfold toI
      generalize (OFF : Int) = o at h ⊢
      generalize (tauB : Int) = q at h ⊢
      generalize ((Sym (walk (col adj)) a b c d e : Nat) : Int) = w at h ⊢
      have e : ((200 : Nat) : Int) * q * w = 200 * q * w := rfl
      omega
  have uL := S5_add (List.finRange N) (toI (Sym (hrow tabB (col adj)))) (fun _ _ _ _ _ => 4 * (tauB : Int) + 1)
  have uR := S5_add (List.finRange N) (fun _ _ _ _ _ => 240 * (OFF : Int))
    (fun a b c d e => 200 * (tauB : Int) * toI (Sym (walk (col adj))) a b c d e)
  rw [uL, uR, S5_const _ (4 * (tauB : Int) + 1), S5_const _ (240 * (OFF : Int)), S5_mul _ (200 * (tauB : Int)),
    S5_Sym, S5_Sym, List.length_finRange, walk_total hG hT] at u
  have h5' : (6000 : Int) * orderedC5 N adj ≤ ((N ^ 5 : Nat) : Int) := by
    have := Int.ofNat_le.mpr h5
    rw [Int.natCast_mul] at this
    exact this
  have hM : (0 : Int) < ((N ^ 5 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.pow_pos hN)
  generalize S5 (List.finRange N) (toI (hrow tabB (col adj))) = X at u r
  generalize (OFF : Int) = o at u r
  have hq : (0 : Int) ≤ (tauB : Int) := Int.natCast_nonneg _
  generalize (tauB : Int) = q at u hq
  generalize ((N ^ 5 : Nat) : Int) = M at u r h5' hM
  generalize (orderedC5 N adj : Int) = W at u h5'
  have k := Int.mul_le_mul_of_nonneg_left h5' (show 0 ≤ 4 * q by omega)
  have e1 : M * (4 * q + 1) = 4 * q * M + M := by grind
  have e2 : M * (240 * o) = 120 * (M * (2 * o)) := by grind
  have e3 : 200 * q * (120 * W) = 4 * q * (6000 * W) := by grind
  rw [e1, e2, e3] at u
  omega

/-- **Theorem B.** Every triangle-free simple graph on `N` vertices with at most `N ^ 5 / 60000`
five-cycle subgraphs has a two-colouring with at most `N ^ 2 / 25` monochromatic edges. -/
theorem erdos23_low_c5_bipartization (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : 60000 * countC5 N adj ≤ N ^ 5) :
    ∃ S : Fin N → Bool, 25 * monoEdges N adj S ≤ N * N :=
  erdos23_low_c5_bipartization_ordered N adj hG hT (by rw [orderedC5_eq N adj hG]; omega)

/-- **Sharpness of Theorem A.** For every `m` the balanced blow-up of `C_7` on `7 * m` vertices is
simple, has no `K_3` and no `C_5`, every two-colouring leaves at least `m ^ 2 = (7 * m) ^ 2 / 49`
monochromatic edges, and some two-colouring leaves exactly that many. -/
theorem c7_blowup_sharp (m : Nat) :
    Simple (7 * m) (c7Blowup m) ∧ TriangleFree (7 * m) (c7Blowup m) ∧ C5Free (7 * m) (c7Blowup m) ∧
      (∀ S : Fin (7 * m) → Bool, m * m ≤ monoEdges (7 * m) (c7Blowup m) S) ∧
      ∃ S : Fin (7 * m) → Bool, monoEdges (7 * m) (c7Blowup m) S = m * m := by
  have hG : Simple (7 * m) (c7Blowup m) := by
    constructor
    · intro u; simp only [c7Blowup, decide_eq_false_iff_not]; omega
    · intro u v; simp only [c7Blowup, decide_eq_decide]; exact Or.comm
  have hT : TriangleFree (7 * m) (c7Blowup m) := by
    intro a b c h; simp only [c7Blowup, decide_eq_true_eq] at h; omega
  have h5 : C5Free (7 * m) (c7Blowup m) := by
    intro a b c d e
    rw [Bool.eq_false_iff]; intro k
    have h := (isC5_iff.mp k).2
    simp only [c7Blowup, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    omega
  have hlow : ∀ S : Fin (7 * m) → Bool, m * m ≤ monoEdges (7 * m) (c7Blowup m) S := by
    intro S
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact Nat.zero_le _
    · have h1 := c7_total h S
      rw [← ordered_cast, orderedMonoPairs_eq _ _ hG, ← Int.natCast_mul] at h1
      omega
  refine ⟨hG, hT, h5, hlow, ?_⟩
  obtain ⟨S, hS⟩ := erdos_odd_girth_7_bipartization _ _ hG hT h5
  refine ⟨S, Nat.le_antisymm ?_ (hlow S)⟩
  have e : 7 * m * (7 * m) = 49 * (m * m) := by grind
  omega

end Erdos23E2E

#print axioms Erdos23E2E.erdos_odd_girth_7_bipartization
#print axioms Erdos23E2E.c7_blowup_sharp
#print axioms Erdos23E2E.erdos23_low_c5_bipartization
#print axioms Erdos23E2E.erdos23_low_c5_bipartization_ordered
#print axioms Erdos23E2E.orderedC5_eq
#print axioms Erdos23E2E.orderedMonoPairs_eq
