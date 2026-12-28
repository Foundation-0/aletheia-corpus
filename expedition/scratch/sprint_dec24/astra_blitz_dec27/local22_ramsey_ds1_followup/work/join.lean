/- A black join of copies, including a possibly truncated last copy. -/
section Join
variable {n : Nat}

def block (x : Fin n) := x.val / 36
def slot (x : Fin n) : Fin size := ⟨x.val % 36, Nat.mod_lt _ (by decide)⟩

def joined (n : Nat) : Paint n := fun x y =>
  if block x = block y then witness (slot x) (slot y) else .black

theorem joinSymmetric : Symmetric (joined n) := by
  intro x y
  by_cases e : block x = block y
  · simp only [joined, e, if_true, symmetric (slot x) (slot y)]
  · simp only [joined, e, Ne.symm e, if_false]

theorem project {x y : Fin n} (eq : block x = block y) (ne : x ≠ y) :
    slot x ≠ slot y := by
  intro h
  have hm : x.val % 36 = y.val % 36 := congrArg Fin.val h
  apply ne
  apply Fin.ext
  unfold block at eq
  exact (Nat.div_add_mod x.val 36).symm.trans
    ((congrArg₂ Nat.add (congrArg (36 * ·) eq) hm).trans (Nat.div_add_mod y.val 36))

theorem inside {x y : Fin n} {k : Colour} (nk : k ≠ .black) (e : joined n x y = k) :
    block x = block y ∧ witness (slot x) (slot y) = k := by
  unfold joined at e
  split at e
  · exact ⟨by assumption, e⟩
  · exact False.elim (nk e.symm)

theorem joinNoCycle {a b c d : Fin n} (h : Distinct a b c d)
    {k : Colour} (nk : k ≠ .black) (sq : Square (joined n) a b c d k) : False := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := h
  obtain ⟨p, q, r, s⟩ := sq
  obtain ⟨u, p'⟩ := inside nk p
  obtain ⟨v, q'⟩ := inside nk q
  obtain ⟨w, r'⟩ := inside nk r
  obtain ⟨z, s'⟩ := inside nk s
  exact avoids ⟨slot a, slot b, slot c, slot d,
    ⟨project u ab, project (u.trans w.symm) ac, project v ad, project w.symm bc,
     project (u.symm.trans v) bd, project z cd⟩, Or.inl ⟨k, nk, p', q', r', s'⟩⟩

def Linked (f : Paint n) (x y : Fin n) := x ≠ y ∧ f x y = .black

theorem oneBlock {l : List (Fin n)} {i : Nat} (cl : l.Pairwise (Linked (joined n)))
    (all : ∀ x ∈ l, block x = i) : l.length ≤ 3 := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] => simp
  | a :: b :: c :: d :: tail =>
    simp only [List.pairwise_cons] at cl
    obtain ⟨u, v, w, _⟩ := cl
    have edge {x y : Fin n} (hx : block x = i) (hy : block y = i)
        (h : Linked (joined n) x y) :
        slot x ≠ slot y ∧ witness (slot x) (slot y) = .black := by
      refine ⟨project (hx.trans hy.symm) h.1, ?_⟩
      simpa only [joined, hx, hy, if_true] using h.2
    have ha := all a (by simp)
    have hb := all b (by simp)
    have hc := all c (by simp)
    have hd := all d (by simp)
    have ab := edge ha hb (u b (by simp))
    have ac := edge ha hc (u c (by simp))
    have ad := edge ha hd (u d (by simp))
    have bc := edge hb hc (v c (by simp))
    have bd := edge hb hd (v d (by simp))
    have cd := edge hc hd (w d (by simp))
    exact False.elim (avoids ⟨slot a, slot b, slot c, slot d,
      ⟨ab.1, ac.1, ad.1, bc.1, bd.1, cd.1⟩, Or.inr
        ⟨⟨ab.2, ad.2, (symmetric _ _).trans bc.2, cd.2⟩, ac.2, bd.2⟩⟩)

theorem splitLength (l : List (Fin n)) (i : Nat) :
    (l.filter (fun x => block x == i)).length +
    (l.filter (fun x => !(block x == i))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases e : block x == i <;> simp only [List.filter_cons, e, Bool.not_true,
      Bool.not_false, if_true, Bool.false_eq_true, if_false, List.length_cons] <;> omega

theorem joinCapacity (r : Nat) (l : List (Fin n)) (cl : l.Pairwise (Linked (joined n)))
    (bound : ∀ x ∈ l, block x < r) : l.length ≤ 3 * r := by
  induction r generalizing l with
  | zero =>
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x xs => exact False.elim (Nat.not_lt_zero _ (bound x (by simp)))
  | succ r ih =>
    have small := oneBlock (i := r) (cl.filter (fun x => block x == r))
      (fun _ hx => Nat.beq_eq_true_eq.mp (List.mem_filter.mp hx).2)
    have rest := ih _ (cl.filter (fun x => !(block x == r))) (by
      intro x hx
      obtain ⟨h, hne⟩ := List.mem_filter.mp hx
      have lt := bound x h
      have ne : block x ≠ r := by simpa using hne
      omega)
    have eq := splitLength l r
    omega

/-- Forcing a square in the first three colours or a black clique of order t.
    Pairwise inequality prevents repeated vertices in the list. -/
def ForcesClique (n t : Nat) : Prop :=
  ∀ f : Paint n, Symmetric f →
    (∃ a b c d k, Distinct a b c d ∧ k ≠ .black ∧ Square f a b c d k) ∨
    (∃ l : List (Fin n), l.length = t ∧ l.Pairwise (Linked f))

theorem family_lower_bound {r n : Nat} (h : ForcesClique n (3 * r + 1)) :
    36 * r + 1 ≤ n := by
  apply Nat.le_of_not_lt
  intro lt
  have hn := Nat.lt_succ_iff.mp lt
  rcases h (joined n) joinSymmetric with ⟨_, _, _, _, _, d, nk, sq⟩ | ⟨l, hl, cl⟩
  · exact joinNoCycle d nk sq
  · have cap := joinCapacity r l cl (by
      intro x _
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 36)).mpr
      rw [Nat.mul_comm]
      exact Nat.lt_of_lt_of_le x.isLt hn)
    omega

end Join

#print axioms family_lower_bound
