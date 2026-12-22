/-- Zero-axiom replacement for `List.elem` on Nat. -/
def el (a : Nat) : List Nat → Bool
  | [] => false
  | b :: l => match Nat.beq a b with
    | true => true
    | false => el a l

theorem el_mem {a : Nat} : ∀ {l : List Nat}, el a l = true → a ∈ l
  | [], h => nomatch h
  | b :: l, h => by
    unfold el at h
    cases e : Nat.beq a b with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact List.Mem.head _
    | false => rw [e] at h; exact List.Mem.tail _ (el_mem h)

inductive Ct
  | l : Ct
  | x : Nat → Nat → Ct → Ct
  | b : Nat → Ct → Ct → Ct

/-- Cost rows (mask, positive part, negative part). -/
abbrev Rows := List (Nat × Nat × Nat)

def nt : Bool → Bool
  | true => false
  | false => true
def leaf (r : Rows) (I O : List Nat) : Bool :=
  Nat.ble (sumL (fun t => ind (nt (el t.1 O)) t.2.2) r) (sumL (fun t => ind (el t.1 I) t.2.1) r)

/-- Insert all s ||| j. -/
def ins (s : Nat) : List Nat → List Nat → List Nat
  | [], I => I
  | j :: js, I => match el (s ||| j) I with
    | true => ins s js I
    | false => ins s js ((s ||| j) :: I)

def run (Sp : List Nat) (r1 r2 : Rows) : Ct → List Nat → List Nat → Bool
  | .l, I, O => or (leaf r1 I O) (leaf r2 I O)
  | .x s j r, I, O => and (el (s ||| j) O) (and (or (el j Sp) (el j I)) (run Sp r1 r2 r I (s :: O)))
  | .b s y n, I, O => and (run Sp r1 r2 y (ins s Sp (ins s I I)) O) (run Sp r1 r2 n I (s :: O))

theorem and_t {a b : Bool} (h : and a b = true) : a = true ∧ b = true := by
  cases a
  · exact nomatch h
  · exact ⟨rfl, h⟩
theorem or_t {a b : Bool} (h : or a b = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

def Good (B : Nat → Bool) (r : Rows) : Prop :=
  sumL (fun t => ind (B t.1) t.2.2) r ≤ sumL (fun t => ind (B t.1) t.2.1) r

theorem leaf_sound (B : Nat → Bool) (r : Rows) (I O : List Nat)
    (hI : ∀ a, a ∈ I → B a = true) (hO : ∀ a, a ∈ O → B a = false)
    (h : leaf r I O = true) : Good B r := by
  refine Nat.le_trans (sumL_le (fun t => ?_) r) (Nat.le_trans (Nat.le_of_ble_eq_true h) (sumL_le (fun t => ?_) r))
  · cases e : el t.1 O with
    | true => rw [hO _ (el_mem e)]; exact Nat.zero_le _
    | false =>
      show ind (B t.1) t.2.2 ≤ t.2.2
      cases B t.1
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · cases e : el t.1 I with
    | true => rw [hI _ (el_mem e)]; exact Nat.le_refl _
    | false => exact Nat.zero_le _

theorem ins_sound (B : Nat → Bool) (s : Nat) : ∀ (J I : List Nat),
    (∀ j, j ∈ J → B (s ||| j) = true) → (∀ a, a ∈ I → B a = true) →
    ∀ a, a ∈ ins s J I → B a = true
  | [], _, _, hI => hI
  | j :: js, I, hJ, hI => by
    have hJ' : ∀ j, j ∈ js → B (s ||| j) = true := fun j h => hJ j (List.Mem.tail _ h)
    show ∀ a, a ∈ (match el (s ||| j) I with
      | true => ins s js I
      | false => ins s js ((s ||| j) :: I)) → B a = true
    cases el (s ||| j) I with
    | true => exact ins_sound B s js I hJ' hI
    | false =>
      refine ins_sound B s js _ hJ' (fun a h => ?_)
      cases h with
      | head => exact hJ j (List.Mem.head _)
      | tail _ h => exact hI a h

theorem run_sound (B : Nat → Bool) (Sp : List Nat) (r1 r2 : Rows)
    (hU : ∀ a a', B a = true → B a' = true → B (a ||| a') = true)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (a ||| j) = true) :
    ∀ (c : Ct) (I O : List Nat), (∀ a, a ∈ I → B a = true) → (∀ a, a ∈ O → B a = false) →
      run Sp r1 r2 c I O = true → Good B r1 ∨ Good B r2
  | .l, I, O, hI, hO, h => by
    cases or_t h with
    | inl h => exact Or.inl (leaf_sound B r1 I O hI hO h)
    | inr h => exact Or.inr (leaf_sound B r2 I O hI hO h)
  | .x s j r, I, O, hI, hO, h => by
    have ⟨h1, h2⟩ := and_t h
    have ⟨h3, h4⟩ := and_t h2
    refine run_sound B Sp r1 r2 hU hS r I (s :: O) hI (fun a ha => ?_) h4
    cases ha with
    | tail _ ha => exact hO a ha
    | head =>
      cases e : B s with
      | false => rfl
      | true =>
        have hf := hO _ (el_mem h1)
        have ht : B (s ||| j) = true := by
          cases or_t h3 with
          | inl h => exact hS j (el_mem h) s e
          | inr h => exact hU s j e (hI j (el_mem h))
        rw [hf] at ht; exact ht
  | .b s y n, I, O, hI, hO, h => by
    have ⟨h1, h2⟩ := and_t h
    cases e : B s with
    | true =>
      exact run_sound B Sp r1 r2 hU hS y _ O
        (ins_sound B s Sp _ (fun j hj => hS j hj s e)
          (ins_sound B s I I (fun j hj => hU s j e (hI j hj)) hI)) hO h1
    | false =>
      refine run_sound B Sp r1 r2 hU hS n I (s :: O) hI (fun a ha => ?_) h2
      cases ha with
      | head => exact e
      | tail _ ha => exact hO a ha

/-! Flow-reduced costs: (s, j, x) moves cost x from s ||| j to s. -/
def pt (a t x : Nat) : Nat := ind (Nat.beq a t) x
def outF (fl : Rows) (a : Nat) : Nat := sumL (fun f => pt a f.1 f.2.2) fl
def inF (fl : Rows) (a : Nat) : Nat := sumL (fun f => pt a (f.1 ||| f.2.1) f.2.2) fl

theorem pt_sum (B : Nat → Bool) (t x : Nat) : ∀ U : List Nat,
    sumL (fun a => ind (B a) (pt a t x)) U = ind (B t) (sumL (fun a => pt a t x) U)
  | [] => by cases h : B t <;> rfl
  | a :: U => by
    show ind (B a) (pt a t x) + sumL (fun a => ind (B a) (pt a t x)) U = ind (B t) (pt a t x + sumL (fun a => pt a t x) U)
    rw [pt_sum B t x U, ind_add]
    refine congrArg (· + _) ?_
    unfold pt
    cases e : Nat.beq a t with
    | true => rw [Nat.eq_of_beq_eq_true e]
    | false => show ind (B a) 0 = ind (B t) 0; cases B a <;> cases B t <;> rfl

def flOk (Sp U : List Nat) : Rows → Bool
  | [] => true
  | f :: fl => and (and (el f.2.1 Sp) (Nat.ble (sumL (fun a => pt a f.1 f.2.2) U)
      (sumL (fun a => pt a (f.1 ||| f.2.1) f.2.2) U))) (flOk Sp U fl)

theorem flow_le (B : Nat → Bool) (Sp U : List Nat)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (a ||| j) = true) : ∀ fl, flOk Sp U fl = true →
    sumL (fun a => ind (B a) (outF fl a)) U ≤ sumL (fun a => ind (B a) (inF fl a)) U
  | [], _ => Nat.le_refl _
  | f :: fl, h => by
    have ⟨h1, h2⟩ := and_t h
    have ⟨h3, h4⟩ := and_t h1
    have e1 : ∀ a, ind (B a) (outF (f :: fl) a) = ind (B a) (pt a f.1 f.2.2) + ind (B a) (outF fl a) :=
      fun a => ind_add _ _ _
    have e2 : ∀ a, ind (B a) (inF (f :: fl) a) = ind (B a) (pt a (f.1 ||| f.2.1) f.2.2) + ind (B a) (inF fl a) :=
      fun a => ind_add _ _ _
    rw [sumL_congr e1, sumL_congr e2, sumL_add, sumL_add, pt_sum, pt_sum]
    refine Nat.add_le_add ?_ (flow_le B Sp U hS fl h2)
    cases e : B f.1 with
    | false => exact Nat.zero_le _
    | true => rw [hS _ (el_mem h3) _ e]; exact Nat.le_of_ble_eq_true h4

def rowOk (ws : List Nat) (W : Nat) (fl : Rows) : Rows → Bool
  | [] => true
  | r :: rs => and (Nat.beq (2 * wt ws 0 r.1 + outF fl r.1 + r.2.2) (W + inF fl r.1 + r.2.1)) (rowOk ws W fl rs)

theorem row_sum (B : Nat → Bool) (ws : List Nat) (W : Nat) (fl : Rows) : ∀ r, rowOk ws W fl r = true →
    sumL (fun t : Nat × Nat × Nat => ind (B t.1) (2 * wt ws 0 t.1 + outF fl t.1 + t.2.2)) r =
    sumL (fun t : Nat × Nat × Nat => ind (B t.1) (W + inF fl t.1 + t.2.1)) r
  | [], _ => rfl
  | t :: r, h => by
    have ⟨h1, h2⟩ := and_t h
    show ind _ _ + _ = ind _ _ + _
    rw [row_sum B ws W fl r h2, Nat.eq_of_beq_eq_true h1]

theorem le_cancel {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem good_heavy (B : Nat → Bool) (ws : List Nat) (fl r Sp : _) (hr : rowOk ws (wsum ws) fl r = true)
    (hf : flOk Sp (r.map (·.1)) fl = true)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (a ||| j) = true) (hg : Good B r) :
    Heavy ws (r.map (·.1)) B := by
  have h1 := row_sum B ws (wsum ws) fl r hr
  have h2 := flow_le B Sp _ hS fl hf
  unfold Heavy
  rw [sumL_map, sumL_map] at *
  rw [sumL_congr (fun t : Nat × Nat × Nat => (ind_add (B t.1) (2 * wt ws 0 t.1 + outF fl t.1) t.2.2).trans
      (congrArg (· + _) (ind_add _ _ _))), sumL_add, sumL_add,
    sumL_congr (fun t : Nat × Nat × Nat => (ind_add (B t.1) (wsum ws + inF fl t.1) t.2.1).trans
      (congrArg (· + _) (ind_add _ _ _))), sumL_add, sumL_add] at h1
  unfold Good at hg
  refine le_cancel (c := sumL (fun t : Nat × Nat × Nat => ind (B t.1) (inF fl t.1)) r) ?_
  refine le_cancel (c := sumL (fun t : Nat × Nat × Nat => ind (B t.1) t.2.1) r) ?_
  rw [← h1]
  exact Nat.add_le_add (Nat.add_le_add_left h2 _) hg

/-- Joins of generators, given as index lists into A. -/
def spOk (A : List Nat) : List Nat → List (Nat × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: Sp, (p, g) :: q => and (and (el g A) (Nat.beq s (p ||| g))) (and (or (el p A) (el p Sp)) (spOk A Sp q))

def upTo : Nat → List Nat
  | 0 => []
  | n+1 => n :: upTo n
def eqL : List Nat → List Nat → Bool
  | [], r => match r with
    | [] => true
    | _ :: _ => false
  | a :: l, r => match r with
    | [] => false
    | b :: r => and (Nat.beq a b) (eqL l r)
theorem eqL_eq : ∀ {l r : List Nat}, eqL l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: l, b :: r, h => by
    have ⟨h1, h2⟩ := and_t h
    rw [Nat.eq_of_beq_eq_true h1, eqL_eq h2]

/-- All masks on m points. -/
def full (m : Nat) : List Nat := upTo (2^m)

/-- Joiners: every listed element is an iterated join of generators applied from the right. -/
def joins (A : List Nat) : Nat → List Nat → Nat → Nat
  | _, [], a => a
  | n, g :: l, a => joins A n l (a ||| g)
