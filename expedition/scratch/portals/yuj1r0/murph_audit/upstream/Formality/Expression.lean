/-!
# Expressing a shared conclusion

A language is interpreted over a fixed collection of worlds. A predicate is
expressible when a single formula agrees with it across all those worlds.
The example below gives two propositional languages with an exact description
of their common expressive power. It concerns semantic definability, without
assuming a proof calculus or any resource bound.
-/

namespace Formality.Expression

universe u v

variable {W : Type u} {L : Type v}

/-- One expression must describe the predicate in every world. -/
def Expressible (sem : L → W → Prop) (P : W → Prop) : Prop :=
  ∃ e, ∀ w, sem e w ↔ P w

/-- The language cannot distinguish the two worlds by any expression. -/
def Indistinguishable (sem : L → W → Prop) (x y : W) : Prop :=
  ∀ e, sem e x ↔ sem e y

theorem invariant {sem : L → W → Prop} {P : W → Prop} {x y : W}
    (h : Expressible sem P) (same : Indistinguishable sem x y) :
    P x ↔ P y := by
  obtain ⟨e, he⟩ := h
  exact (he x).symm.trans ((same e).trans (he y))

/-- A separation criterion for arbitrary languages on a common space. -/
theorem not_expressible {sem : L → W → Prop} {P : W → Prop} {x y : W}
    (same : Indistinguishable sem x y) (yes : P x) (no : ¬ P y) :
    ¬ Expressible sem P :=
  fun h => no ((invariant h same).mp yes)


/-! ## Finite formulas over an arbitrary vocabulary -/

inductive Formula (α : Type) where
  | atom (a : α)
  | neg (p : Formula α)
  | conj (p q : Formula α)
  | disj (p q : Formula α)

variable {α β : Type}

def eval (val : α → W → Prop) : Formula α → W → Prop
  | .atom a, w => val a w
  | .neg p, w => ¬ eval val p w
  | .conj p q, w => eval val p w ∧ eval val q w
  | .disj p q, w => eval val p w ∨ eval val q w

def relabel (f : α → β) : Formula α → Formula β
  | .atom a => .atom (f a)
  | .neg p => .neg (relabel f p)
  | .conj p q => .conj (relabel f p) (relabel f q)
  | .disj p q => .disj (relabel f p) (relabel f q)

/-- Agreement on atoms extends to every propositional formula. -/
theorem agree_on_formulas {val : α → W → Prop} {x y : W}
    (same : Indistinguishable val x y) :
    Indistinguishable (eval val) x y := by
  intro e
  induction e with
  | atom a => exact same a
  | neg _ ih => exact not_congr ih
  | conj _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- A translation may change the vocabulary and the world of evaluation. -/
theorem relabel_iff (f : α → β) {v : α → W → Prop} {v' : β → W → Prop} {x y : W}
    (same : ∀ a, v a x ↔ v' (f a) y) (e : Formula α) :
    eval v e x ↔ eval v' (relabel f e) y := by
  induction e with
  | atom a => exact same a
  | neg _ ih => exact not_congr ih
  | conj _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂


/-! ## Four worlds and two independent grounds for one conclusion

The two bits record which of A and B hold. Either suffices for G.
The left language can name G and A, the right language G and B.
-/

abbrev World := Bool × Bool

def A (w : World) : Prop := w.1 = true
def B (w : World) : Prop := w.2 = true
def G (w : World) : Prop := (w.1 || w.2) = true

theorem shared_conclusion (w : World) : G w ↔ A w ∨ B w :=
  by
    obtain ⟨x, y⟩ := w
    cases x
    · exact ⟨fun h => .inr h, fun h => h.elim (fun hx => Bool.noConfusion hx) id⟩
    · exact ⟨fun _ => .inl rfl, fun _ => rfl⟩

inductive Atom where
  | goal
  | evidence

def site (evidence : World → Prop) : Atom → World → Prop
  | .goal => G
  | .evidence => evidence

def left := eval (site A)
def right := eval (site B)
def common := eval (fun (_ : Unit) => G)

theorem local_grounds : Expressible left A ∧ Expressible right B :=
  ⟨⟨.atom .evidence, fun _ => Iff.rfl⟩, ⟨.atom .evidence, fun _ => Iff.rfl⟩⟩

theorem shared_goal : Expressible left G ∧ Expressible right G :=
  ⟨⟨.atom .goal, fun _ => Iff.rfl⟩, ⟨.atom .goal, fun _ => Iff.rfl⟩⟩

theorem left_views : Indistinguishable left (true, true) (true, false) := by
  apply agree_on_formulas
  intro a
  cases a <;> exact Iff.rfl

theorem right_views : Indistinguishable right (true, true) (false, true) := by
  apply agree_on_formulas
  intro a
  cases a <;> exact Iff.rfl

theorem mutual_nonexpressibility :
    (¬ Expressible left B) ∧ (¬ Expressible right A) :=
  ⟨not_expressible left_views rfl (fun h => Bool.noConfusion h),
   not_expressible right_views rfl (fun h => Bool.noConfusion h)⟩

def both (w : World) : Prop := A w ∧ B w

def pooled := eval (fun a : Bool => if a then A else B)

/-- Each single language misses the fact that both grounds hold. -/
theorem pooled_only :
    Expressible pooled both ∧ (¬ Expressible left both) ∧ (¬ Expressible right both) :=
  ⟨⟨.conj (.atom true) (.atom false), fun _ => Iff.rfl⟩,
   not_expressible left_views ⟨rfl, rfl⟩ (fun h => Bool.noConfusion h.2),
   not_expressible right_views ⟨rfl, rfl⟩ (fun h => Bool.noConfusion h.1)⟩

/-- A representative of the class of worlds that agree on G. -/
def canonical (w : World) : World :=
  (w.1 || w.2, w.1 || w.2)

private theorem include_common {P : World → Prop} (h : Expressible common P)
    (evidence : World → Prop) : Expressible (eval (site evidence)) P := by
  obtain ⟨e, he⟩ := h
  refine ⟨relabel (fun _ => Atom.goal) e, fun w => ?_⟩
  have hmap : common e w ↔ eval (site evidence) (relabel (fun _ => Atom.goal) e) w :=
    relabel_iff (v := fun _ : Unit => G) (v' := site evidence) (x := w) (y := w)
      (fun _ => Atom.goal) (fun _ => Iff.rfl) e
  exact hmap.symm.trans (he w)

/-- Precisely the predicates expressible using G alone are expressible on both sides. -/
theorem intersection (P : World → Prop) :
    (Expressible left P ∧ Expressible right P) ↔ Expressible common P := by
  constructor
  · intro h
    have stable (w : World) : P (canonical w) ↔ P w := by
      obtain ⟨x, y⟩ := w
      cases x <;> cases y
      · exact Iff.rfl
      · exact invariant h.2 right_views
      · exact invariant h.1 left_views
      · exact Iff.rfl
    obtain ⟨e, he⟩ := h.1
    refine ⟨relabel (fun _ => ()) e, fun w => ?_⟩
    have atoms (a : Atom) : site A a (canonical w) ↔ G w := by
      obtain ⟨x, y⟩ := w
      cases a <;> cases x <;> cases y <;> exact Iff.rfl
    have hmap : left e (canonical w) ↔ common (relabel (fun _ => ()) e) w :=
      relabel_iff (fun _ => ()) atoms e
    exact hmap.symm.trans ((he (canonical w)).trans (stable w))
  · intro h
    exact ⟨include_common h A, include_common h B⟩

end Formality.Expression
