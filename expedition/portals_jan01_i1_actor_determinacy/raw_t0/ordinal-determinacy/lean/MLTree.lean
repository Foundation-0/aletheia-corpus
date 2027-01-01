import UniversalDet.World

/-! A triangular permutation of binary branches over any well-order.
The two tables can use the entire strict past on their respective sides.
No branch, index or table is assumed countable. -/
namespace UniversalDet.MitchellChoice.Tree
noncomputable section
variable {I : Type*} [LinearOrder I] [WellFoundedLT I]
abbrev Branch (I : Type*) := I → Bool
abbrev Past {I : Type*} [LT I] (i : I) := ∀ j : I, j < i → Bool
abbrev Table (I : Type*) [LT I] := ∀ i : I, Past i → Option Bool

def bit (x : Bool) (a b : Option Bool) : Bool :=
  match a, b with
  | some u, some v => (x ^^ u) ^^ v
  | _, _ => x

theorem undo (x : Bool) (a b : Option Bool) : bit (bit x a b) b a = x := by
  cases a with
  | none => cases b <;> rfl
  | some u =>
    cases b with
    | none => rfl
    | some v => cases u <;> cases v <;> cases x <;> rfl

def past (x : Branch I) (i : I) : Past i := fun j _ => x j

def update (s : I) (a b : Table I) (x : Branch I) (i : I) (h : Past i) :=
  if i < s then x i else bit (x i) (a i (past x i)) (b i h)

def move (s : I) (a b : Table I) (x : Branch I) : Branch I :=
  wellFounded_lt.fix (C := fun _ => Bool) (update s a b x)

variable (s : I) (a b : Table I) (x y : Branch I)

theorem step (i : I) : move s a b x i = update s a b x i (past (move s a b x) i) := by
  unfold move
  rw [WellFounded.fix_eq]
  rfl

theorem stem (i : I) (h : i < s) : move s a b x i = x i := by
  rw [step,update,ite_eq_left h]

theorem inverse : move s b a (move s a b x) = x := by
  funext i
  induction i using (show WellFounded ((· < ·) : I → I → Prop) from wellFounded_lt).induction with
  | h i ih =>
    have e : past (move s b a (move s a b x)) i = past x i := by
      funext j hj
      exact ih j hj
    rw [step,update,e]
    by_cases early : i < s
    · rw [ite_eq_left early,stem s a b x i early]
    · rw [ite_eq_right early,step s a b x i,update,ite_eq_right early,undo]

def Same (t : I) (x y : Branch I) := ∀ i < t, x i = y i

theorem preserves (t : I) (h : Same t x y) : Same t (move s a b x) (move s a b y) := by
  intro i
  induction i using (show WellFounded ((· < ·) : I → I → Prop) from wellFounded_lt).induction with
  | h i ih =>
    intro hit
    have l : past x i = past y i := by
      funext j hj
      exact h j (lt_trans hj hit)
    have r : past (move s a b x) i = past (move s a b y) i := by
      funext j hj
      exact ih j hj (lt_trans hj hit)
    rw [step,step s a b y i,update,update,h i hit,l,r]

theorem tree (t : I) : Same t (move s a b x) (move s a b y) ↔ Same t x y := by
  refine ⟨fun e => ?_, preserves s a b x y t⟩
  have h := preserves s b a _ _ t e
  rwa [inverse,inverse] at h

/-- A strand is sampled at positions d(i,j) as j varies. -/
def Settles {J : Type*} (d : J → I → I) (t : Table I) (w : Branch I) (v : J → Bool) :=
  ∀ i, ∃ h, ∀ j, h ≤ d i j → t (d i j) (past w (d i j)) = some (v i)

theorem synchronize {J : Type*} (d : J → I → I) (z v : J → Bool)
    (l : Settles d a x z) (r : Settles d b (move s a b x) v) :
    ∀ i, ∃ h, ∀ j, h ≤ d i j → move s a b x (d i j) = ((x (d i j) ^^ z i) ^^ v i) := by
  intro i
  obtain ⟨p,hp⟩ := l i
  obtain ⟨q,hq⟩ := r i
  refine ⟨max s (max p q),?_⟩
  intro j hj
  obtain ⟨hs,hh⟩ := max_le_iff.mp hj
  obtain ⟨hl,hr⟩ := max_le_iff.mp hh
  rw [step,update,ite_eq_right (not_lt.mpr hs),hp j hl,hq j hr]
  rfl

#print axioms inverse
#print axioms tree
#print axioms synchronize
end
end UniversalDet.MitchellChoice.Tree
