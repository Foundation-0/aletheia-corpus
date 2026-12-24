/-!
# The triangle of local views

A world assigns four local bits to each site. Compatibility imposes only
a rule at each site and two identifications along each outgoing link.
The model assumes no global constraint on the three premise bits.
-/

namespace Formality.Triangle

inductive Site where
  | a | b | c
  deriving DecidableEq

def Site.next : Site → Site
  | .a => .b
  | .b => .c
  | .c => .a

structure View where
  target : Bool
  premise : Bool
  left : Bool
  right : Bool

abbrev World := Site → View

def Local (v : View) : Prop :=
  v.premise = true → v.target = false → v.left ≠ v.right

def Compatible (w : World) : Prop :=
  ∀ i, Local (w i) ∧
    (w i).target = (w i.next).target ∧ (w i).right = (w i.next).left

private theorem two_flips (a b c : Bool) (ab : a ≠ b) (bc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

/-- An alternating Boolean walk of odd length cannot close. -/
theorem odd_walk (f : Nat → Bool) (n : Nat)
    (step : ∀ i, i < 2 * n + 1 → f i ≠ f (i + 1)) :
    f 0 ≠ f (2 * n + 1) := by
  induction n with
  | zero => exact step 0 (by decide)
  | succ n ih =>
    have earlier := ih (fun i hi =>
      step i (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hi)))
    have last := two_flips _ _ _
      (step (2 * n + 1) (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
      (step (2 * n + 1 + 1) (Nat.lt_succ_self _))
    exact fun same => earlier (same.trans last.symm)

/-- Every site sees a true target when all three premises hold. -/
theorem three_force_target (w : World) (h : Compatible w)
    (all : ∀ i, (w i).premise = true) : ∀ i, (w i).target = true := by
  intro i
  have back : i.next.next.next = i := by cases i <;> rfl
  have flip (j : Site) (off : (w j).target = false) :
      (w j).left ≠ (w j.next).left := by
    rw [← (h j).2.2]
    exact (h j).1 (all j) off
  cases t : (w i).target with
  | true => rfl
  | false =>
    have t' := (h i).2.1.symm.trans t
    have t'' := (h i.next).2.1.symm.trans t'
    have same := two_flips _ _ _ (flip i t) (flip i.next t')
    have different := flip i.next.next t''
    rw [back] at different
    exact False.elim (different same.symm)

/-- With the target true, the premise bits are completely free. -/
def onWorld (x : Site → Bool) : World := fun i => ⟨true, x i, false, false⟩

theorem on_compatible (x : Site → Bool) : Compatible (onWorld x) :=
  fun _ => ⟨fun _ off => Bool.noConfusion off, rfl, rfl⟩

/-- Put a single high bit opposite the missing premise. The two remaining
sites see a flip and the missing site sees equal ports. -/
private def port (missing i : Site) : Bool := decide (i = missing.next.next)

def offWorld (missing : Site) (x : Site → Bool) : World :=
  fun i => ⟨false, x i, port missing i, port missing i.next⟩

theorem off_compatible (missing : Site) (x : Site → Bool) (hx : x missing = false) :
    Compatible (offWorld missing x) := by
  intro i
  refine ⟨?_, rfl, rfl⟩
  intro active _ same
  have atMissing : port missing i = port missing i.next → i = missing := by
    cases missing <;> cases i <;> decide
  change x i = true at active
  rw [atMissing same, hx] at active
  contradiction

/-- Every pair can hold while every copy of the target is false. -/
theorem pair_counterexample (missing : Site) :
    ∃ w : World, Compatible w ∧ (∀ i, (w i).target = false) ∧
      (w missing).premise = false ∧ (∀ i, i ≠ missing → (w i).premise = true) := by
  let x := fun i : Site => decide (i ≠ missing)
  have absent : x missing = false := by cases missing <;> rfl
  refine ⟨offWorld missing x, off_compatible missing x absent, fun _ => rfl, absent, ?_⟩
  intro i hi
  exact decide_eq_true hi

/-- Exact projection of compatible worlds to target and premise bits. -/
theorem realizable_iff (g : Bool) (x : Site → Bool) :
    (∃ w : World, Compatible w ∧ (∀ i, (w i).target = g) ∧
      (∀ i, (w i).premise = x i)) ↔ (g = true ∨ ∃ i, x i = false) := by
  constructor
  · rintro ⟨w, hw, hg, hx⟩
    cases ha : x .a
    · exact Or.inr ⟨.a, ha⟩
    cases hb : x .b
    · exact Or.inr ⟨.b, hb⟩
    cases hc : x .c
    · exact Or.inr ⟨.c, hc⟩
    have all (i : Site) : (w i).premise = true := by
      rw [hx i]
      cases i
      · exact ha
      · exact hb
      · exact hc
    exact Or.inl ((hg .a).symm.trans (three_force_target w hw all .a))
  · intro possibility
    cases g with
    | true => exact ⟨onWorld x, on_compatible x, fun _ => rfl, fun _ => rfl⟩
    | false =>
      obtain ⟨i, hi⟩ := possibility.resolve_left (by decide)
      exact ⟨offWorld i x, off_compatible i x hi, fun _ => rfl, fun _ => rfl⟩

/-- The complete joint observation of the two sites other than i. -/
def others (i : Site) (w : World) : View × View := (w i.next, w i.next.next)

theorem private_indistinguishable (i : Site) :
    ∃ u v : World, Compatible u ∧ Compatible v ∧ others i u = others i v ∧
      (u i).premise = true ∧ (v i).premise = false := by
  refine ⟨onWorld (fun _ => true), onWorld (fun j => decide (j ≠ i)),
    on_compatible _, on_compatible _, ?_, rfl, ?_⟩ <;> cases i <;> rfl

/-- Even arbitrary predicates of the other two views cannot recover the bit. -/
theorem private_indefinable (i : Site) :
    ¬ ∃ test : View × View → Prop, ∀ w : World, Compatible w →
      (test (others i w) ↔ (w i).premise = true) := by
  rintro ⟨test, valid⟩
  obtain ⟨u, v, hu, hv, same, yes, no⟩ := private_indistinguishable i
  have accepted := (valid u hu).mpr yes
  rw [same] at accepted
  have clash := (valid v hv).mp accepted
  rw [no] at clash
  contradiction

end Formality.Triangle
