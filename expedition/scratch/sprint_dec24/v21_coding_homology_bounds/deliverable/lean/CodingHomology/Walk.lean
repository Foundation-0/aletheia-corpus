import CodingHomology.Bits
/-
Decision procedures on numbers: distances of codes and complexes, products of check matrices, perfect codes, and the
weights of all words.
-/
namespace CodingHomology

section Decisions
variable {n : Nat}

theorem mask_zero_iff {v : Vec F2 n} : mask v = 0 ↔ v = 0 := by
  constructor
  · intro h; rw [← bits_mask v, h, bits_zero]
  · intro h; exact eq_zero_of_pop (mask_lt v) (by rw [pop_mask, h, wt_zero])

/-! ### Distances -/

/-- No word except 0 is lighter than `d`. -/
def heavyWords (n : Nat) (rows : List Nat) (d : Nat) : Bool := light (fun s x => s != 0 || x == 0) n rows (d - 1)

theorem heavyWords_sound {rows : List Nat} {d : Nat} (h : heavyWords n rows d = true) : DistGe (Ker (grid n rows)) d := by
  intro c hc h0
  apply Nat.le_of_not_lt
  intro hlt
  have h1 := light_sound h c (by omega)
  rw [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact h1 (synd_eq_zero.2 (by rw [bits_mask]; exact hc))
  · exact h0 (mask_zero_iff.1 h1)

/-- Every cycle lighter than `d` is a boundary. -/
def heavyCycles (n : Nat) (Hx Hz : List Nat) (d : Nat) : Bool := light (fun s x => s != 0 || inSpan n Hz x) n Hx (d - 1)

theorem heavyCycles_sound {Hx Hz : List Nat} {d : Nat} (h : heavyCycles n Hx Hz d = true) :
    CycleGe (grid n Hx) (grid n Hz) d := by
  intro z hz
  apply Nat.le_of_not_lt
  intro hlt
  have h1 := light_sound h z (by omega)
  rw [Bool.or_eq_true, bne_iff_ne, inSpan_iff, bits_mask] at h1
  rcases h1 with h1 | h1
  · exact h1 (synd_eq_zero.2 (by rw [bits_mask]; exact hz.1))
  · exact hz.2 h1

/-- No vector lighter than `x` has the same syndrome. -/
def lightestError (n : Nat) (rows : List Nat) (x : Nat) : Bool :=
  pop n x == 0 || light (fun s _ => s != synd n rows x) n rows (pop n x - 1)

theorem lightestError_sound {rows : List Nat} {x : Nat} (h : lightestError n rows x = true) {v : Vec F2 n}
    (hv : mv (grid n rows) v = mv (grid n rows) (bits n x)) : wt (bits n x) ≤ wt v := by
  rw [← pop_eq_wt]
  apply Nat.le_of_not_lt
  intro hlt
  unfold lightestError at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  · have h1 := light_sound h v (by omega)
    rw [bne_iff_ne] at h1
    exact h1 (synd_eq_iff.2 (by rw [bits_mask]; exact hv))

/-! ### Products and spans -/

/-- Every row of the first matrix is orthogonal to every row of the second. -/
def orthogonal (n : Nat) (A B : List Nat) : Bool := A.all fun a => inKer n B a

theorem orthogonal_iff {A B : List Nat} : orthogonal n A B = true ↔ mm (grid n A) (tr (grid n B)) = 0 := by
  unfold orthogonal
  rw [List.all_eq_true]
  constructor
  · intro h; funext i j
    have := congrFun (inKer_iff.1 (h _ (List.getElem_mem i.isLt))) j
    show dot (bits n A[i]) (bits n B[j]) = 0
    rw [dot_comm]; exact this
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine inKer_iff.2 (funext fun j => ?_)
    show dot (bits n B[j]) (bits n A[i]) = 0
    rw [dot_comm]; exact congrFun (congrFun h ⟨i, hi⟩) j

/-- Entries of the product of two matrices given by rows. -/
theorem product_entry (A B : List Nat) (i : Fin A.length) (j : Fin B.length) :
    mm (grid n A) (tr (grid n B)) i j = if pop n (A[i] &&& B[j]) % 2 = 1 then 1 else 0 := dot_bits _ _

/-! ### Lists of words -/

theorem dist_bits (x y : Nat) : dist (bits n x) (bits n y) = pop n (x ^^^ y) := by
  unfold dist; rw [f2_sub, ← bits_xor, pop_eq_wt]

/-- All pairs are at distance at least `d`. -/
def apart (n d : Nat) : List Nat → Bool
  | [] => true
  | x :: l => l.all (fun y => d ≤ pop n (x ^^^ y)) && apart n d l

theorem apart_iff {d : Nat} {L : List Nat} : apart n d L = true ↔ Separated d (L.map (bits n)) := by
  induction L with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | cons x l ih =>
    show (l.all _ && apart n d l) = true ↔ List.Pairwise _ (bits n x :: l.map (bits n))
    rw [Bool.and_eq_true, ih, List.pairwise_cons, List.all_eq_true]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rw [dist_bits]; exact of_decide_eq_true (h z hz)
    · intro h y hy
      have := h _ (List.mem_map_of_mem hy)
      rw [dist_bits] at this; exact decide_eq_true this

/-- Every vector is within distance `t` of some word in the list. -/
def covers (n t : Nat) (L : List Nat) : Bool := light (fun _ x => L.any fun y => pop n (x ^^^ y) ≤ t) n [] n

theorem covers_sound {t : Nat} {L : List Nat} (h : covers n t L = true) (v : Vec F2 n) : ∃ c ∈ L.map (bits n), dist v c ≤ t := by
  have h1 := light_sound h v (wt_le v)
  rw [List.any_eq_true] at h1
  obtain ⟨y, hy, h2⟩ := h1
  refine ⟨_, List.mem_map_of_mem hy, ?_⟩
  have := dist_bits (n := n) (mask v) y
  rw [bits_mask] at this
  rw [this]; exact of_decide_eq_true h2

/-! ### Perfect codes -/

/-- No number occurs twice in the list or is a bit of `seen`. -/
def fresh : List Nat → Nat → Bool
  | [], _ => true
  | s :: l, seen => !seen.testBit s && fresh l (seen ||| 1 <<< s)

theorem fresh_sound {l : List Nat} {seen : Nat} (h : fresh l seen = true) : l.Nodup ∧ ∀ s ∈ l, seen.testBit s = false := by
  induction l generalizing seen with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => nomatch h⟩
  | cons s l ih =>
    unfold fresh at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := ih h.2
    have h3 : ∀ s' ∈ l, seen.testBit s' = false ∧ s ≠ s' := fun s' hs => by
      have := h2 s' hs
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false_iff_not] at this
      exact this
    refine ⟨List.nodup_cons.2 ⟨fun hs => (h3 s hs).2 rfl, h1⟩, fun s' hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h.1
    · exact (h3 s' hs).1

/-- The syndromes of all changes in at most `w` of the listed places. -/
def syndromes : List (Nat × Nat) → Nat → Nat → List Nat
  | [], _, s => [s]
  | _ :: _, 0, s => [s]
  | c :: l, w + 1, s => syndromes l (w + 1) s ++ syndromes l w (s ^^^ c.2)

/-- The vectors that belong to these syndromes. -/
def changes : List (Nat × Nat) → Nat → Nat → List Nat
  | [], _, x => [x]
  | _ :: _, 0, x => [x]
  | c :: l, w + 1, x => changes l (w + 1) x ++ changes l w (x ^^^ c.1)

theorem syndromes_eq (rows : List Nat) {m : Nat} (hm : m ≤ n) (w x : Nat) :
    syndromes (columns rows m) w (synd n rows x) = (changes (columns rows m) w x).map (synd n rows) := by
  induction m generalizing w x with
  | zero => cases w <;> rfl
  | succ m ih =>
    cases w with
    | zero => rfl
    | succ w =>
      unfold columns syndromes changes
      rw [List.map_append, ih (by omega)]
      dsimp only
      rw [columnOf_eq (n := n) rows m (by omega), ← synd_xor, ih (by omega)]

theorem walk_changes {l : List (Nat × Nat)} {w s x : Nat} {S : List Nat} (h : ∀ y ∈ changes l w x, y ∈ S) :
    walk (fun _ y => S.contains y) l w s x = true := by
  induction l generalizing w s x with
  | nil => exact List.contains_iff_mem.2 (h x (by unfold changes; exact List.mem_singleton.2 rfl))
  | cons c l ih =>
    cases w with
    | zero => exact List.contains_iff_mem.2 (h x (by unfold changes; exact List.mem_singleton.2 rfl))
    | succ w =>
      unfold walk
      unfold changes at h
      rw [Bool.and_eq_true]
      exact ⟨ih fun y hy => h y (List.mem_append_left _ hy), ih fun y hy => h y (List.mem_append_right _ hy)⟩

/-- A vector of weight at most `a + b` is the sum of two of weights at most `a` and `b`. -/
theorem split_weight {a b : Nat} (c : Vec F2 n) (h : wt c ≤ a + b) : ∃ u v, c = u + v ∧ wt u ≤ a ∧ wt v ≤ b := by
  induction n generalizing a with
  | zero => exact ⟨c, c, funext fun i => i.elim0, Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    have hc := cons_eta c
    have hw : wt c = _ := (congrArg wt hc.symm).trans (wt_cons _ _)
    rcases F2.cases (c 0) with h0 | h0
    · rw [h0, ite_eq_left rfl] at hw
      obtain ⟨u, v, e, hu, hv⟩ := ih (a := a) (fun i => c i.succ) (by omega)
      refine ⟨cons 0 u, cons 0 v, ?_, ?_, ?_⟩
      · rw [cons_add, ← e, ← hc, h0]; rfl
      · rw [wt_cons, ite_eq_left rfl]; omega
      · rw [wt_cons, ite_eq_left rfl]; omega
    · rw [h0, ite_eq_right (by decide)] at hw
      cases a with
      | zero => exact ⟨0, c, (vec_zero_add c).symm, by rw [wt_zero]; omega, by omega⟩
      | succ a =>
        obtain ⟨u, v, e, hu, hv⟩ := ih (a := a) (fun i => c i.succ) (by omega)
        refine ⟨cons 1 u, cons 0 v, ?_, ?_, ?_⟩
        · rw [cons_add, ← e, ← hc, h0]; rfl
        · rw [wt_cons, ite_eq_right (by decide)]; omega
        · rw [wt_cons, ite_eq_left rfl]; omega

/-- All vectors of weight at most `t` have different syndromes. -/
def correctable (n : Nat) (rows : List Nat) (t : Nat) : Bool := fresh (syndromes (columns rows n) t 0) 0

/-- **Different syndromes for all errors up to weight `t` give distance `2 t + 1`.** -/
theorem correctable_sound {rows : List Nat} {t : Nat} (h : correctable n rows t = true) :
    DistGe (Ker (grid n rows)) (2 * t + 1) := by
  intro c hc h0
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨u, v, rfl, hu, hv⟩ := split_weight (a := t) (b := t) c (by omega)
  have h1 := (fresh_sound h).1
  have h2 := syndromes_eq (n := n) rows (Nat.le_refl n) t 0
  rw [synd_zero] at h2
  rw [h2] at h1
  have mem : ∀ v : Vec F2 n, wt v ≤ t → mask v ∈ changes (columns rows n) t 0 := fun v hv =>
    List.contains_iff_mem.1 (light_sound (walk_changes fun _ h => h) v hv)
  have h3 : synd n rows (mask u) = synd n rows (mask v) := by
    refine synd_eq_iff.2 ?_
    rw [bits_mask, bits_mask, same_syndrome, f2_sub]; exact hc
  have inj : ∀ {l : List Nat}, (l.map (synd n rows)).Nodup → ∀ a ∈ l, ∀ b ∈ l, synd n rows a = synd n rows b → a = b := by
    intro l
    induction l with
    | nil => exact fun _ _ h => nomatch h
    | cons x l ih =>
      intro hl a ha b hb e
      rw [List.map_cons, List.nodup_cons] at hl
      rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
      · exact h1.trans h2.symm
      · exact absurd (List.mem_map.2 ⟨b, h2, by rw [← h1, e]⟩) hl.1
      · exact absurd (List.mem_map.2 ⟨a, h1, by rw [← h2, e]⟩) hl.1
      · exact ih hl.2 a h1 b h2 e
  have h4 := inj h1 _ (mem u hu) _ (mem v hv) h3
  have h5 : u = v := by rw [← bits_mask u, h4, bits_mask]
  exact h0 (by rw [h5, f2_add_self])

/-- **Perfect codes.** If the code corrects `t` errors and there are as many errors as syndromes, then every vector is
within distance `t` of exactly one word. -/
theorem perfect_of_count {rows : List Nat} {t : Nat} (h1 : DistGe (Ker (grid n rows)) (2 * t + 1))
    (h2 : ball n t = 2 ^ rank n rows) (v : Vec F2 n) :
    ∃ c, (Ker (grid n rows) c ∧ dist v c ≤ t) ∧ ∀ c', Ker (grid n rows) c' → dist v c' ≤ t → c' = c := by
  obtain ⟨L, h3, h4, h5⟩ := linear_list (ker_subspace _) (ker_grid n rows) h1
  have h6 := (perfect_iff h4).1 (by
    rw [h3, h2, ← Nat.pow_add, Nat.sub_add_cancel (rank_grid n rows).le_columns]) v
  obtain ⟨c, hc, h7⟩ := h6
  refine ⟨c, ⟨(h5 c).1 hc, h7⟩, fun c' hc' h8 => ?_⟩
  apply Classical.byContradiction
  intro hne
  have h9 := (distGe_iff (ker_subspace _)).1 h1 c' c hc' ((h5 c).1 hc) hne
  have h10 := dist_triangle c' v c
  rw [dist_comm c' v] at h10
  omega

/-! ### Weights of all words -/

/-- All combinations of the rows. -/
def combos : List Nat → List Nat
  | [] => [0]
  | r :: l => combos l ++ (combos l).map (· ^^^ r)

theorem rank_le_length (rows : List Nat) : rank n rows ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r l ih =>
    unfold rank at ih ⊢
    unfold build
    dsimp only
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem independent_cons {r : Nat} {l : List Nat} (h : rank n (r :: l) = (r :: l).length) :
    rank n l = l.length ∧ ¬ Comb n l (bits n r) := by
  have h1 := rank_le_length (n := n) l
  have h2 : (if reduce (build n l) r % 2 ^ n = 0 then build n l
    else ((reduce (build n l) r % 2 ^ n).log2, reduce (build n l) r % 2 ^ n) :: build n l).length = l.length + 1 := h
  split at h2
  · unfold rank at h1; omega
  · rename_i hy
    refine ⟨Nat.succ.inj h2, fun hc => hy ((comb_mem (build_good l) r).1 ((build_comb l _).2 hc))⟩

/-- Counting the words with a property on the list of all combinations of independent rows. -/
theorem count_combos {rows : List Nat} (h : rank n rows = rows.length) (P : Vec F2 n → Prop) [DecidablePred P]
    [∀ l, DecidablePred (Comb n l)] :
    count (fun v => Comb n rows v ∧ P v) = (combos rows).countP fun x => decide (P (bits n x)) := by
  induction rows generalizing P with
  | nil =>
    have e : ∀ v, (if Comb n [] v ∧ P v then 1 else 0) = if v = 0 then (if P v then 1 else 0) else 0 := fun v => by
      have h0 : Comb n [] v ↔ v = 0 := Iff.rfl
      by_cases h1 : v = 0
      · subst h1
        by_cases h2 : P 0 <;> simp only [h0, h2, and_true, and_false, ite_true, ite_false]
      · simp only [h0, h1, false_and, ite_false]
    refine (total_congr e).trans ((total_pick 0 fun v => if P v then 1 else 0).trans ?_)
    show _ = List.countP _ [0]
    rw [List.countP_singleton, bits_zero]
    by_cases h2 : P 0
    · rw [ite_eq_left h2, ite_eq_left (decide_eq_true h2)]
    · rw [ite_eq_right h2, ite_eq_right fun e => h2 (of_decide_eq_true e)]
  | cons r l ih =>
    obtain ⟨h1, h2⟩ := independent_cons h
    unfold combos
    rw [List.countP_append, List.countP_map, ← ih h1]
    have h3 : (combos l).countP ((fun x => decide (P (bits n x))) ∘ (· ^^^ r)) = (combos l).countP fun x => decide (P (bits n x + bits n r)) :=
      congrArg (List.countP · _) (funext fun x => by show decide (P (bits n (x ^^^ r))) = _; rw [bits_xor])
    rw [h3, ← ih h1 fun v => P (v + bits n r)]
    have h4 : count (fun v => Comb n l v ∧ P (v + bits n r)) = total fun v => if Comb n l (v + bits n r) ∧ P v then 1 else 0 := by
      rw [← total_translate (bits n r)]
      exact total_congr fun v => by simp only [f2_add_add]
    rw [h4]
    show _ = total _ + total _
    rw [← total_add]
    refine total_congr fun v => ?_
    have h5 : ¬ (Comb n l v ∧ Comb n l (v + bits n r)) := fun ⟨a, b⟩ => h2 (by
      have := (comb_subspace l).add a b
      rwa [← vec_add_assoc, f2_add_self, vec_zero_add] at this)
    have h6 : Comb n (r :: l) v ↔ Comb n l v ∨ Comb n l (v + bits n r) := Iff.rfl
    by_cases a : Comb n l v <;> by_cases b : Comb n l (v + bits n r) <;> by_cases c : P v <;>
      simp only [h6, a, b, c, or_true, or_false, and_true, and_false, ite_true, ite_false] <;>
      exact absurd ⟨a, b⟩ h5

theorem mem_combos {rows : List Nat} {v : Vec F2 n} (h : Comb n rows v) : ∃ x ∈ combos rows, v = bits n x := by
  induction rows generalizing v with
  | nil => exact ⟨0, List.mem_singleton.2 rfl, Eq.trans h bits_zero.symm⟩
  | cons r l ih =>
    rcases h with h | h
    · obtain ⟨x, hx, e⟩ := ih h
      exact ⟨x, List.mem_append_left _ hx, e⟩
    · obtain ⟨x, hx, e⟩ := ih h
      exact ⟨x ^^^ r, List.mem_append_right _ (List.mem_map_of_mem (f := (· ^^^ r)) hx), by rw [bits_xor, ← e, f2_add_add]⟩

/-- A lower bound for the distance of a generated code, from the list of all its words. -/
theorem span_distance {rows : List Nat} {d : Nat} (h : ((combos rows).all fun x => pop n x == 0 || d ≤ pop n x) = true) :
    DistGe (Span (grid n rows)) d := by
  intro v hv h0
  obtain ⟨x, hx, rfl⟩ := mem_combos (comb_iff.2 hv)
  have h1 := List.all_eq_true.1 h x hx
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, pop_eq_wt] at h1
  exact h1.resolve_left fun e => h0 (wt_eq_zero.1 e)

/-- The number of combinations of the rows with `i` ones. -/
def tally (n : Nat) (rows : List Nat) (i : Nat) : Nat := (combos rows).countP fun x => pop n x == i

theorem tally_eq {rows : List Nat} (h : rank n rows = rows.length) [DecidablePred (Span (grid n rows))] (i : Nat) :
    weights (Span (grid n rows)) i = tally n rows i := by
  have : ∀ l, DecidablePred (Comb n l) := fun _ _ => Classical.propDecidable _
  have h1 : weights (Span (grid n rows)) i = count fun v => Comb n rows v ∧ wt v = i :=
    count_congr fun v => and_congr comb_iff.symm Iff.rfl
  rw [h1, count_combos h]
  refine congrArg (List.countP · _) (funext fun x => ?_)
  rw [← pop_eq_wt]; rfl

/-! ### Overlaps -/

theorem overlap_bits (x y : Nat) : overlap (bits n x) (bits n y) = pop n (x &&& y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have h1 : ∀ x : Nat, (fun i : Fin n => bits (n + 1) x i.succ) = bits n (x / 2) := fun x => by
      funext i; unfold bits; rw [show (i.succ).val = i.val + 1 from rfl, Nat.testBit_succ]
    have h2 : overlap (bits (n + 1) x) (bits (n + 1) y) =
        bit (bits (n + 1) x 0) * bit (bits (n + 1) y 0) + overlap (bits n (x / 2)) (bits n (y / 2)) := by
      rw [← h1, ← h1]; rfl
    rw [h2, ih, ← Nat.and_div_two]
    show _ = (x &&& y) % 2 + pop n ((x &&& y) / 2)
    congr 1
    have h3 : ∀ x : Nat, bit (bits (n + 1) x 0) = x % 2 := fun x => by
      show bit (if x.testBit 0 then (1 : F2) else 0) = _
      rw [Nat.testBit_zero]
      rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h <;> rw [h] <;> decide
    have h4 : (x &&& y) % 2 = 1 ↔ x % 2 = 1 ∧ y % 2 = 1 := by
      have := Nat.testBit_and x y 0
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, ← Bool.decide_and, decide_eq_decide] at this
      exact this
    rw [h3, h3]
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;> rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
      rw [hx, hy] at h4 ⊢ <;> omega

/-- Two different rows have at most one common place. -/
def linearRows (n : Nat) (rows : List Nat) : Bool :=
  decide (∀ i j : Fin rows.length, i ≠ j → pop n (rows[i] &&& rows[j]) ≤ 1)

theorem linearRows_iff {rows : List Nat} : linearRows n rows = true ↔ GirthGe (grid n rows) 6 := by
  unfold linearRows
  rw [decide_eq_true_eq, girth_six_iff]
  exact forall_congr' fun i => forall_congr' fun j => by
    show _ ↔ (_ → overlap (bits n rows[i]) (bits n rows[j]) ≤ 1)
    rw [overlap_bits]
end Decisions

end CodingHomology
