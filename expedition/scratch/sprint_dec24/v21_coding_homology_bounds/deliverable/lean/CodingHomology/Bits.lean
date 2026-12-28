import CodingHomology.Unimodular
/-
Binary vectors as natural numbers. Bit `i` of the number is entry `i` of the vector. Rows of matrices, elimination and the
walk over light vectors work on these numbers, so the kernel can carry them out for codes of length 23.
-/
namespace CodingHomology

/-- The first `n` bits of `x` as a vector. -/
def bits (n x : Nat) : Vec F2 n := fun i => if x.testBit i.val then 1 else 0

/-- The number whose bits are the entries of `v`. -/
def mask : {n : Nat} → Vec F2 n → Nat
  | 0, _ => 0
  | _ + 1, v => (if v 0 = 0 then 0 else 1) + 2 * mask fun i => v i.succ

/-- The number of ones among the first `n` bits. -/
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + pop n (x / 2)

/-- The matrix whose rows are given as numbers. -/
def grid (n : Nat) (rows : List Nat) : Mat F2 rows.length n := fun i => bits n rows[i]

section Basic
variable {n : Nat}

theorem bits_zero : bits n 0 = 0 := by funext i; unfold bits; rw [Nat.zero_testBit]; rfl

theorem bits_xor (x y : Nat) : bits n (x ^^^ y) = bits n x + bits n y := by
  funext i
  show (if (x ^^^ y).testBit i.val then (1 : F2) else 0) = (if x.testBit i.val then 1 else 0) + if y.testBit i.val then 1 else 0
  rw [Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

theorem bits_mod (x : Nat) : bits n (x % 2 ^ n) = bits n x := by
  funext i
  unfold bits
  rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]

theorem testBit_mask (v : Vec F2 n) (i : Fin n) : (mask v).testBit i.val = decide (v i ≠ 0) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    unfold mask
    refine Fin.cases ?_ (fun i => ?_) i
    · show Nat.testBit _ 0 = _
      rw [Nat.testBit_zero]
      by_cases h : v 0 = 0
      · rw [ite_eq_left h, decide_eq_false (by omega), decide_eq_false fun e => e h]
      · rw [ite_eq_right h, decide_eq_true (by omega), decide_eq_true h]
    · show Nat.testBit _ (i.val + 1) = _
      rw [Nat.testBit_succ, show ((if v 0 = 0 then 0 else 1) + 2 * mask fun i => v i.succ) / 2 = mask fun i => v i.succ by
        split <;> omega]
      exact ih (fun i => v i.succ) i

theorem bits_mask (v : Vec F2 n) : bits n (mask v) = v := by
  funext i
  unfold bits
  rw [testBit_mask]
  by_cases h : v i = 0
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact fun e => e h), h]
  · rw [ite_eq_left (decide_eq_true h)]; exact (F2.ne_zero.1 h).symm

theorem mask_lt (v : Vec F2 n) : mask v < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have := ih fun i => v i.succ
    unfold mask
    rw [Nat.pow_succ]
    split <;> omega

theorem bits_eq_zero {x : Nat} : bits n x = 0 ↔ x % 2 ^ n = 0 := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < n
    · have := congrFun h ⟨i, hi⟩
      unfold bits at this
      cases h1 : x.testBit i
      · rw [Bool.and_false]
      · rw [ite_eq_left (show x.testBit (⟨i, hi⟩ : Fin n).val = true from h1)] at this; exact absurd (show (1 : F2) = 0 from this) (by decide)
    · rw [decide_eq_false hi, Bool.false_and]
  · intro h; rw [← bits_mod, h, bits_zero]

theorem pop_eq_wt (x : Nat) : pop n x = wt (bits n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold pop
    rw [ih]
    show _ = (if (if x.testBit 0 then (1 : F2) else 0) = 0 then 0 else 1) +
      sum fun i : Fin n => if (if x.testBit (i.val + 1) then (1 : F2) else 0) = 0 then 0 else 1
    congr 1
    · rw [Nat.testBit_zero]
      rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h
      · rw [h]; decide
      · rw [h]; decide
    · refine sum_congr fun i => ?_
      rw [Nat.testBit_succ]; rfl

theorem pop_mask (v : Vec F2 n) : pop n (mask v) = wt v := by rw [pop_eq_wt, bits_mask]

/-- The scalar product is the parity of the common ones. -/
theorem dot_bits (x y : Nat) : dot (bits n x) (bits n y) = if pop n (x &&& y) % 2 = 1 then 1 else 0 := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have h1 : ∀ x : Nat, (fun i : Fin n => bits (n + 1) x i.succ) = bits n (x / 2) := fun x => by
      funext i; unfold bits; rw [show (i.succ).val = i.val + 1 from rfl, Nat.testBit_succ]
    have h2 : dot (bits (n + 1) x) (bits (n + 1) y) = bits (n + 1) x 0 * bits (n + 1) y 0 + dot (bits n (x / 2)) (bits n (y / 2)) := by
      rw [← h1, ← h1]; rfl
    have h3 : (x &&& y) / 2 = x / 2 &&& y / 2 := Nat.and_div_two
    have h4 : (x &&& y) % 2 = 1 ↔ x % 2 = 1 ∧ y % 2 = 1 := by
      have := Nat.testBit_and x y 0
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, ← Bool.decide_and, decide_eq_decide] at this
      exact this
    rw [h2, ih]
    show (if x.testBit 0 then (1 : F2) else 0) * (if y.testBit 0 then 1 else 0) + _
      = if ((x &&& y) % 2 + pop n ((x &&& y) / 2)) % 2 = 1 then 1 else 0
    rw [h3]
    rw [Nat.testBit_zero, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    generalize pop n (x / 2 &&& y / 2) = p
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;> rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
      rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hp | hp <;> rcases (by omega : (x &&& y) % 2 = 0 ∨ (x &&& y) % 2 = 1) with hz | hz <;>
      first
      | (exfalso; have := h4.1 hz; omega)
      | (exfalso; have := h4.2 ⟨hx, hy⟩; omega)
      | (have hs : ((x &&& y) % 2 + p) % 2 = ((x &&& y) % 2 + p % 2) % 2 := by omega
         rw [hs, hx, hy, hp, hz]; decide)
end Basic

/-! ### Kernels -/

/-- Every row has an even number of ones in common with `x`. -/
def inKer (n : Nat) (rows : List Nat) (x : Nat) : Bool := rows.all fun r => pop n (r &&& x) % 2 == 0

theorem inKer_iff {n : Nat} {rows : List Nat} {x : Nat} : inKer n rows x = true ↔ Ker (grid n rows) (bits n x) := by
  unfold inKer
  have e : ∀ r, (pop n (r &&& x) % 2 == 0) = true ↔ dot (bits n r) (bits n x) = 0 := fun r => by
    rw [dot_bits, beq_iff_eq]
    split
    · exact ⟨fun h => by omega, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => by omega⟩
  rw [List.all_eq_true]
  constructor
  · intro h; funext i; exact (e _).1 (h _ (List.getElem_mem i.isLt))
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (e _).2 (congrFun h ⟨i, hi⟩)

/-! ### Row spaces and elimination -/

/-- The combinations of the rows. -/
def Comb (n : Nat) : List Nat → Vec F2 n → Prop
  | [], v => v = 0
  | r :: l, v => Comb n l v ∨ Comb n l (v + bits n r)

section Rows
variable {n : Nat}

theorem f2_add_self (v : Vec F2 n) : v + v = 0 := by funext i; exact F2.add_self _
theorem f2_add_add (v w : Vec F2 n) : v + w + w = v := by rw [vec_add_assoc, f2_add_self, vec_add_zero]

theorem comb_iff {rows : List Nat} {v : Vec F2 n} : Comb n rows v ↔ Im (tr (grid n rows)) v := by
  induction rows generalizing v with
  | nil => exact ⟨fun h => ⟨fun i => i.elim0, h.symm⟩, fun ⟨x, hx⟩ => hx.symm⟩
  | cons r l ih =>
    have e : ∀ c : Vec F2 (l.length + 1), mv (tr (grid n (r :: l))) c = c 0 ∙ bits n r + mv (tr (grid n l)) fun i => c i.succ := by
      intro c; funext i
      show bits n r i * c 0 + _ = c 0 * bits n r i + _
      congr 1; grind
    constructor
    · rintro (h | h)
      · obtain ⟨c, hc⟩ := ih.1 h
        exact ⟨cons 0 c, by rw [e, ← hc]; show (0 : F2) ∙ _ + _ = _; rw [zero_scale, vec_zero_add]; rfl⟩
      · obtain ⟨c, hc⟩ := ih.1 h
        refine ⟨cons 1 c, ?_⟩
        rw [e]; show (1 : F2) ∙ _ + mv (tr (grid n l)) c = _
        rw [hc, one_scale, vec_add_comm, f2_add_add]
    · rintro ⟨c, rfl⟩
      rw [e]
      rcases F2.cases (c 0) with h | h
      · refine .inl (ih.2 ⟨fun i => c i.succ, ?_⟩)
        rw [h, zero_scale, vec_zero_add]
      · refine .inr (ih.2 ⟨fun i => c i.succ, ?_⟩)
        rw [h, one_scale, vec_add_comm (bits n r), f2_add_add]

theorem comb_subspace (rows : List Nat) : Subspace (Comb n rows) := by
  have : Comb n rows = Im (tr (grid n rows)) := funext fun v => propext comb_iff
  rw [this]; exact im_subspace _

/-- Rows in echelon form, the newest first, each with a place where it is 1 and all newer rows are 0. -/
def Good (n : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (p, b) :: l => Good n l ∧ p < n ∧ b.testBit p = true ∧ ∀ q ∈ l, b.testBit q.1 = false

/-- Clear the places of all rows, the oldest first. -/
def reduce : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (p, b) :: l, x => if (reduce l x).testBit p then reduce l x ^^^ b else reduce l x

/-- Add the rows one by one. A row that reduces to 0 is dropped. -/
def build (n : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | r :: rows =>
    let E := build n rows
    let y := reduce E r % 2 ^ n
    if y = 0 then E else (y.log2, y) :: E

theorem reduce_clear {E : List (Nat × Nat)} (h : Good n E) (x : Nat) : ∀ q ∈ E, (reduce E x).testBit q.1 = false := by
  induction E with
  | nil => exact fun _ h => nomatch h
  | cons e l ih =>
    obtain ⟨p, b⟩ := e
    obtain ⟨hl, _, hb, hz⟩ := h
    intro q hq
    unfold reduce
    rcases List.mem_cons.1 hq with rfl | hq
    · split
      · rename_i h1; rw [Nat.testBit_xor, h1, hb]; rfl
      · rename_i h1; exact Bool.not_eq_true _ ▸ h1
    · split
      · rw [Nat.testBit_xor, ih hl q hq, hz q hq]; rfl
      · exact ih hl q hq

theorem comb_reduce (E : List (Nat × Nat)) (x : Nat) (v : Vec F2 n) :
    Comb n (E.map Prod.snd) (bits n (reduce E x) + v) ↔ Comb n (E.map Prod.snd) (bits n x + v) := by
  induction E generalizing v with
  | nil => exact Iff.rfl
  | cons e l ih =>
    obtain ⟨p, b⟩ := e
    show Comb n _ _ ∨ Comb n _ _ ↔ Comb n _ _ ∨ Comb n _ _
    unfold reduce
    split
    · rw [bits_xor, vec_add_assoc, ih, vec_add_assoc, vec_add_assoc, ih, vec_add_comm (bits n b) v, vec_add_assoc (bits n x) v,
        ← vec_add_assoc (bits n b), vec_add_comm (bits n b) v, f2_add_add]
      exact or_comm
    · rw [ih, vec_add_assoc, ih, vec_add_assoc]

/-- A combination of echelon rows that is 0 at all their places is 0. -/
theorem comb_zero {E : List (Nat × Nat)} (h : Good n E) {v : Vec F2 n}
    (h0 : ∀ q ∈ E, ∀ hq : q.1 < n, v ⟨q.1, hq⟩ = 0) (hv : Comb n (E.map Prod.snd) v) : v = 0 := by
  induction E generalizing v with
  | nil => exact hv
  | cons e l ih =>
    obtain ⟨p, b⟩ := e
    obtain ⟨hl, hp, hb, hz⟩ := h
    rcases hv with hv | hv
    · exact ih hl (fun q hq => h0 q (List.mem_cons_of_mem _ hq)) hv
    · have h1 : v + bits n b = 0 := ih hl (fun q hq hn => by
        show v _ + (if b.testBit q.1 then (1 : F2) else 0) = 0
        rw [h0 q (List.mem_cons_of_mem _ hq) hn, hz q hq]; decide) hv
      have h2 : v ⟨p, hp⟩ + (if b.testBit p then (1 : F2) else 0) = 0 := congrFun h1 ⟨p, hp⟩
      rw [h0 _ (List.mem_cons_self) hp, hb] at h2
      exact absurd h2 (by decide)

/-- **Membership in the row space**, decided by reduction. -/
theorem comb_mem {E : List (Nat × Nat)} (h : Good n E) (x : Nat) :
    Comb n (E.map Prod.snd) (bits n x) ↔ reduce E x % 2 ^ n = 0 := by
  have h1 := comb_reduce E x (0 : Vec F2 n)
  rw [vec_add_zero, vec_add_zero] at h1
  rw [← h1, ← bits_eq_zero]
  constructor
  · refine comb_zero h fun q hq hn => ?_
    show (if (reduce E x).testBit q.1 then (1 : F2) else 0) = 0
    rw [reduce_clear h x q hq]; rfl
  · intro h; rw [h]; exact (comb_subspace _).zero

theorem good_step {E : List (Nat × Nat)} (h : Good n E) (r : Nat) (hy : reduce E r % 2 ^ n ≠ 0) :
    Good n (((reduce E r % 2 ^ n).log2, reduce E r % 2 ^ n) :: E) := by
  refine ⟨h, ?_, Nat.testBit_log2 hy, fun q hq => ?_⟩
  · exact (Nat.log2_lt hy).2 (Nat.mod_lt _ (Nat.two_pow_pos n))
  · rw [Nat.testBit_mod_two_pow, reduce_clear h r q hq, Bool.and_false]

theorem build_good (rows : List Nat) : Good n (build n rows) := by
  induction rows with
  | nil => trivial
  | cons r l ih =>
    unfold build
    dsimp only
    split
    · exact ih
    · rename_i hy; exact good_step ih r hy

theorem build_comb (rows : List Nat) (v : Vec F2 n) : Comb n ((build n rows).map Prod.snd) v ↔ Comb n rows v := by
  induction rows generalizing v with
  | nil => exact Iff.rfl
  | cons r l ih =>
    unfold build
    dsimp only
    have h1 : ∀ w : Vec F2 n, Comb n ((build n l).map Prod.snd) (w + bits n (reduce (build n l) r % 2 ^ n)) ↔ Comb n l (w + bits n r) := by
      intro w
      rw [bits_mod, vec_add_comm, comb_reduce, vec_add_comm, ih]
    split
    · rename_i hy
      rw [ih]
      refine ⟨.inl, fun h => h.elim id fun h => ?_⟩
      have := (h1 v).2 h
      rwa [hy, bits_zero, vec_add_zero, ih] at this
    · show Comb n _ _ ∨ Comb n _ _ ↔ Comb n _ _ ∨ Comb n _ _
      rw [h1, ih]

/-- One more independent vector raises the dimension by one. -/
theorem dim_step {S : Vec F2 n → Prop} {k : Nat} (hk : HasDim S k) {w : Vec F2 n} (hw : ¬ S w) :
    HasDim (fun v => S v ∨ S (v + w)) (k + 1) := by
  obtain ⟨B, hB, h⟩ := hk
  refine ⟨prepend w B, fun x hx => ?_, fun v => ?_⟩
  · rw [prepend_mv] at hx
    rcases F2.cases (x 0) with h0 | h0
    · refine succ_zero h0 (hB _ ?_)
      rwa [h0, zero_scale, vec_zero_add] at hx
    · refine absurd ((h w).2 ⟨fun j => x j.succ, ?_⟩) hw
      rw [h0, one_scale] at hx
      have : w + mv B (fun j => x j.succ) + w = 0 + w := congrArg (· + w) hx
      rwa [vec_add_comm w, f2_add_add, vec_zero_add] at this
  · constructor
    · rintro (hv | hv)
      · obtain ⟨y, hy⟩ := (h v).1 hv
        exact ⟨cons 0 y, by rw [prepend_mv]; show (0 : F2) ∙ w + mv B y = v; rw [zero_scale, vec_zero_add, hy]⟩
      · obtain ⟨y, hy⟩ := (h _).1 hv
        exact ⟨cons 1 y, by rw [prepend_mv]; show (1 : F2) ∙ w + mv B y = v; rw [one_scale, hy, vec_add_comm, f2_add_add]⟩
    · rintro ⟨y, rfl⟩
      rw [prepend_mv]
      rcases F2.cases (y 0) with h0 | h0
      · refine .inl ((h _).2 ⟨fun j => y j.succ, ?_⟩)
        rw [h0, zero_scale, vec_zero_add]
      · refine .inr ((h _).2 ⟨fun j => y j.succ, ?_⟩)
        rw [h0, one_scale, vec_add_comm w, f2_add_add]

theorem good_dim {E : List (Nat × Nat)} (h : Good n E) : HasDim (Comb n (E.map Prod.snd)) E.length := by
  induction E with
  | nil => exact ⟨fun _ j => j.elim0, fun x _ => funext fun i => i.elim0, fun v =>
      ⟨fun hv => ⟨fun i => i.elim0, hv.symm⟩, fun ⟨x, hx⟩ => hx.symm⟩⟩
  | cons e l ih =>
    obtain ⟨p, b⟩ := e
    obtain ⟨hl, hp, hb, hz⟩ := h
    refine dim_step (ih hl) fun hw => ?_
    have h1 := comb_zero hl (fun q hq hn => by
      show (if b.testBit q.1 then (1 : F2) else 0) = 0
      rw [hz q hq]; rfl) hw
    have h2 : (if b.testBit p then (1 : F2) else 0) = 0 := congrFun h1 ⟨p, hp⟩
    rw [hb] at h2
    exact absurd h2 (by decide)

/-- The rank of a matrix given by its rows. -/
def rank (n : Nat) (rows : List Nat) : Nat := (build n rows).length

/-- **Elimination computes the rank.** -/
theorem rank_grid (n : Nat) (rows : List Nat) : Rank (grid n rows) (rank n rows) :=
  rank_tr (A := tr (grid n rows)) ((HasDim.congr fun v => (build_comb rows v).trans comb_iff).1 (good_dim (build_good rows)))

theorem ker_grid (n : Nat) (rows : List Nat) : HasDim (Ker (grid n rows)) (n - rank n rows) := ker_dim (rank_grid n rows)

/-- Is `x` a combination of the rows? -/
def inSpan (n : Nat) (rows : List Nat) (x : Nat) : Bool := reduce (build n rows) x % 2 ^ n == 0

theorem inSpan_iff {rows : List Nat} {x : Nat} : inSpan n rows x = true ↔ Im (tr (grid n rows)) (bits n x) := by
  unfold inSpan
  rw [beq_iff_eq, ← comb_mem (build_good rows), build_comb, comb_iff]
end Rows

/-! ### Columns, syndromes and the walk over light vectors -/

/-- Column `j` as a number: bit `i` is entry `(i, j)`. -/
def columnOf : List Nat → Nat → Nat
  | [], _ => 0
  | r :: l, j => (r >>> j) % 2 + 2 * columnOf l j

/-- The places `n - 1, ..., 0`, each with its column. -/
def columns (rows : List Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (2 ^ n, columnOf rows n) :: columns rows n

/-- The syndrome as a number: bit `i` is the parity for row `i`. -/
def synd (n : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | r :: l, x => pop n (r &&& x) % 2 + 2 * synd n l x

/-- Test `p` on the syndrome and the vector for all changes of `x` in at most `w` of the listed places. -/
def walk (p : Nat → Nat → Bool) : List (Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, s, x => p s x
  | _ :: _, 0, s, x => p s x
  | c :: l, w + 1, s, x => walk p l (w + 1) s x && walk p l w (s ^^^ c.2) (x ^^^ c.1)

section Walk
variable {n : Nat}

theorem xor_parity (x y : Nat) : (x ^^^ y) % 2 = (x + y) % 2 := by
  have := @Nat.xor_mod_two_eq_one x y
  omega

theorem pop_xor (x y : Nat) : pop n (x ^^^ y) % 2 = (pop n x % 2 + pop n y % 2) % 2 := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (x / 2) (y / 2)
    rw [← Nat.xor_div_two] at h1
    have h2 : (x ^^^ y) % 2 = (x + y) % 2 := xor_parity x y
    unfold pop
    omega

theorem synd_testBit (rows : List Nat) (x i : Nat) :
    (synd n rows x).testBit i = decide (∃ h : i < rows.length, pop n (rows[i] &&& x) % 2 = 1) := by
  induction rows generalizing i with
  | nil => unfold synd; rw [Nat.zero_testBit]; exact (decide_eq_false fun ⟨h, _⟩ => absurd h (Nat.not_lt_zero _)).symm
  | cons r l ih =>
    unfold synd
    cases i with
    | zero =>
      rw [Nat.testBit_zero, decide_eq_decide]
      exact ⟨fun h => ⟨Nat.succ_pos _, by show pop n (r &&& x) % 2 = 1; omega⟩, fun ⟨_, h⟩ => by
        have : pop n (r &&& x) % 2 = 1 := h; omega⟩
    | succ i =>
      rw [Nat.testBit_succ, show (pop n (r &&& x) % 2 + 2 * synd n l x) / 2 = synd n l x by omega, ih, decide_eq_decide]
      exact ⟨fun ⟨h, e⟩ => ⟨Nat.succ_lt_succ h, e⟩, fun ⟨h, e⟩ => ⟨Nat.lt_of_succ_lt_succ h, e⟩⟩

theorem synd_xor (rows : List Nat) (x y : Nat) : synd n rows (x ^^^ y) = synd n rows x ^^^ synd n rows y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, synd_testBit, synd_testBit, synd_testBit]
  by_cases hi : i < rows.length
  · have h1 := pop_xor (n := n) (rows[i] &&& x) (rows[i] &&& y)
    rw [← Nat.and_xor_distrib_left] at h1
    have e : ∀ z, decide (∃ h : i < rows.length, pop n (rows[i] &&& z) % 2 = 1) = decide (pop n (rows[i] &&& z) % 2 = 1) := fun z =>
      decide_eq_decide.2 ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
    rw [e, e, e, h1]
    rcases (by omega : pop n (rows[i] &&& x) % 2 = 0 ∨ pop n (rows[i] &&& x) % 2 = 1) with h | h <;>
      rcases (by omega : pop n (rows[i] &&& y) % 2 = 0 ∨ pop n (rows[i] &&& y) % 2 = 1) with h' | h' <;> rw [h, h'] <;> rfl
  · have e : ∀ z, decide (∃ h : i < rows.length, pop n (rows[i] &&& z) % 2 = 1) = false := fun z =>
      decide_eq_false fun ⟨h, _⟩ => hi h
    rw [e, e, e]; rfl

theorem synd_zero (rows : List Nat) : synd n rows 0 = 0 := by
  have := synd_xor (n := n) rows 0 0
  rwa [Nat.xor_self, Nat.xor_self] at this

/-- Two vectors have the same syndrome iff the matrix maps them to the same vector. -/
theorem synd_eq_iff {rows : List Nat} {x y : Nat} :
    synd n rows x = synd n rows y ↔ mv (grid n rows) (bits n x) = mv (grid n rows) (bits n y) := by
  have e : ∀ z (i : Fin rows.length), mv (grid n rows) (bits n z) i = if (synd n rows z).testBit i.val then 1 else 0 := by
    intro z i
    show dot (bits n rows[i]) (bits n z) = _
    rw [dot_bits, synd_testBit]
    by_cases h : pop n (rows[i] &&& z) % 2 = 1
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true ⟨i.isLt, h⟩)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (of_decide_eq_true h').2]
  constructor
  · intro h; funext i; rw [e, e, h]
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < rows.length
    · have := congrFun h ⟨i, hi⟩
      rw [e, e] at this
      revert this
      show (if (synd n rows x).testBit i then (1 : F2) else 0) = (if (synd n rows y).testBit i then 1 else 0) → _
      cases (synd n rows x).testBit i <;> cases (synd n rows y).testBit i <;> decide
    · rw [synd_testBit, synd_testBit, decide_eq_false fun ⟨h, _⟩ => hi h, decide_eq_false fun ⟨h, _⟩ => hi h]

theorem synd_eq_zero {rows : List Nat} {x : Nat} : synd n rows x = 0 ↔ Ker (grid n rows) (bits n x) := by
  have := synd_eq_iff (n := n) (rows := rows) (x := x) (y := 0)
  rwa [synd_zero, bits_zero, mv_zero] at this

theorem pop_and_pow (r j : Nat) (hj : j < n) : pop n (r &&& 2 ^ j) % 2 = (r >>> j) % 2 := by
  have h : bits n (2 ^ j) = unit ⟨j, hj⟩ := by
    funext i
    unfold bits unit
    rw [Nat.testBit_two_pow]
    by_cases hi : j = i.val
    · rw [ite_eq_left (decide_eq_true hi), ite_eq_left (Fin.ext hi)]
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact hi), ite_eq_right fun e => hi (congrArg Fin.val e)]
  have h1 := dot_bits (n := n) r (2 ^ j)
  rw [h, dot_unit] at h1
  have h2 : bits n r ⟨j, hj⟩ = if (r >>> j) % 2 = 1 then 1 else 0 := by
    unfold bits Nat.testBit
    rw [Nat.and_comm, Nat.and_one_is_mod]
    rcases (by omega : (r >>> j) % 2 = 0 ∨ (r >>> j) % 2 = 1) with h | h <;> rw [h] <;> rfl
  rw [h2] at h1
  rcases (by omega : (r >>> j) % 2 = 0 ∨ (r >>> j) % 2 = 1) with h | h <;>
    rcases (by omega : pop n (r &&& 2 ^ j) % 2 = 0 ∨ pop n (r &&& 2 ^ j) % 2 = 1) with h' | h' <;>
    rw [h, h'] at h1 ⊢ <;> exact absurd h1 (by decide)

theorem columnOf_eq (rows : List Nat) (j : Nat) (hj : j < n) : columnOf rows j = synd n rows (2 ^ j) := by
  induction rows with
  | nil => rfl
  | cons r l ih => unfold columnOf synd; rw [ih, pop_and_pow r j hj]

theorem pop_le_of_lt {m n x : Nat} (h : m ≤ n) (hx : x < 2 ^ m) : pop n x = pop m x := by
  induction n generalizing m x with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    cases m with
    | zero =>
      have h0 : x = 0 := by rw [Nat.pow_zero] at hx; omega
      subst h0
      unfold pop
      rw [ih (m := 0) (Nat.zero_le _) (by decide)]
      rfl
    | succ m =>
      unfold pop
      rw [ih (Nat.le_of_succ_le_succ h) (by rw [Nat.pow_succ] at hx; omega)]

theorem pop_zero (n : Nat) : pop n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold pop; rw [Nat.zero_div, ih]

theorem eq_zero_of_pop {m x : Nat} (hx : x < 2 ^ m) (h : pop m x = 0) : x = 0 := by
  have h1 : wt (bits m x) = 0 := by rw [← pop_eq_wt, h]
  have h2 := bits_eq_zero.1 (wt_eq_zero.1 h1)
  rwa [Nat.mod_eq_of_lt hx] at h2

theorem pop_top (m x : Nat) (hx : x < 2 ^ m) : pop (m + 1) (2 ^ m ^^^ x) = pop m x + 1 := by
  induction m generalizing x with
  | zero =>
    have : x = 0 := by rw [Nat.pow_zero] at hx; omega
    subst this; rfl
  | succ m ih =>
    have h1 : (2 ^ (m + 1) ^^^ x) / 2 = 2 ^ m ^^^ x / 2 := by
      rw [Nat.xor_div_two, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have h2 : (2 ^ (m + 1) ^^^ x) % 2 = x % 2 := by
      rw [xor_parity, Nat.pow_succ]; omega
    show (2 ^ (m + 1) ^^^ x) % 2 + pop (m + 1) ((2 ^ (m + 1) ^^^ x) / 2) = x % 2 + pop m (x / 2) + 1
    rw [h1, h2, ih _ (by rw [Nat.pow_succ] at hx; omega)]
    omega

/-- **The walk visits every light vector.** -/
theorem walk_sound {p : Nat → Nat → Bool} {rows : List Nat} {m w x : Nat} (hm : m ≤ n)
    (h : walk p (columns rows m) w (synd n rows x) x = true) {u : Nat} (hu : u < 2 ^ m) (hw : pop m u ≤ w) :
    p (synd n rows (x ^^^ u)) (x ^^^ u) = true := by
  induction m generalizing w x u with
  | zero =>
    have : u = 0 := by rw [Nat.pow_zero] at hu; omega
    subst this
    rw [Nat.xor_zero]
    cases w <;> exact h
  | succ m ih =>
    cases w with
    | zero =>
      have : u = 0 := eq_zero_of_pop hu (by omega)
      subst this
      rw [Nat.xor_zero]
      exact h
    | succ w =>
      unfold columns walk at h
      rw [Bool.and_eq_true] at h
      by_cases hm' : u < 2 ^ m
      · exact ih (by omega) h.1 hm' (by rw [← pop_le_of_lt (Nat.le_succ m) hm']; exact hw)
      · -- the top bit of u is set
        have h1 : u = 2 ^ m ^^^ (2 ^ m ^^^ u) := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        have h2 : 2 ^ m ^^^ u < 2 ^ m := by
          apply Nat.lt_pow_two_of_testBit
          intro i hi
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases he : i = m
          · subst he
            have : u.testBit i = true := by
              apply Classical.byContradiction
              intro hn
              refine hm' (Nat.lt_pow_two_of_testBit _ fun j hj => ?_)
              by_cases hj' : j = i
              · subst hj'; exact Bool.not_eq_true _ ▸ hn
              · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
            rw [this, decide_eq_true rfl]; rfl
          · rw [decide_eq_false (by omega), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))]
            rfl
        have h3 := pop_top m _ h2
        rw [← h1] at h3
        have h4 := h.2
        dsimp only at h4
        rw [columnOf_eq (n := n) rows m (by omega), ← synd_xor] at h4
        have := ih (by omega) h4 h2 (by rw [h3] at hw; exact Nat.le_of_succ_le_succ hw)
        rwa [Nat.xor_assoc, ← h1] at this

/-- Test `p` on the syndrome and the bits of all vectors of weight at most `w`. -/
def light (p : Nat → Nat → Bool) (n : Nat) (rows : List Nat) (w : Nat) : Bool := walk p (columns rows n) w 0 0

theorem light_sound {p : Nat → Nat → Bool} {rows : List Nat} {w : Nat} (h : light p n rows w = true) (v : Vec F2 n) (hv : wt v ≤ w) :
    p (synd n rows (mask v)) (mask v) = true := by
  have h1 : walk p (columns rows n) w (synd n rows 0) 0 = true := by rw [synd_zero]; exact h
  have := walk_sound (Nat.le_refl n) h1 (mask_lt v) (by rw [pop_mask]; exact hv)
  rwa [Nat.zero_xor] at this
end Walk

end CodingHomology
