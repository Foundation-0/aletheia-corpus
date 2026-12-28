import OrderLatticeCombinatorics.Order

/-!
# Modular and distributive lattices, the diamond, the pentagon, Birkhoff's theorem
-/

namespace OrderLatticeCombinatorics

universe u v w

/-- A lattice: any two elements have a join and a meet. -/
class Lattice (α : Type u) extends Poset α where
  /-- The join. -/
  sup : α → α → α
  /-- The meet. -/
  inf : α → α → α
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ {a b c}, le a c → le b c → le (sup a b) c
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le c a → le c b → le c (inf a b)

export Lattice (le_sup_left le_sup_right sup_le inf_le_left inf_le_right le_inf)

@[inherit_doc] scoped infixl:65 " ⊔ " => Lattice.sup
@[inherit_doc] scoped infixl:70 " ⊓ " => Lattice.inf

/-- A lattice with a least and a greatest element. -/
class BoundedLattice (α : Type u) extends Lattice α where
  /-- The least element. -/
  bot : α
  /-- The greatest element. -/
  top : α
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top

export BoundedLattice (bot top bot_le le_top)

/-- The modular law. -/
def IsModular (α : Type u) [Lattice α] : Prop :=
  ∀ a b c : α, a ⊑ c → a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ c

/-- The distributive law. -/
def IsDistributive (α : Type u) [Lattice α] : Prop :=
  ∀ a b c : α, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)

/-- Lattices with the modular law. -/
class ModularLattice (α : Type u) extends Lattice α where
  modular : IsModular α

/-- Lattices with the distributive law. -/
class DistributiveLattice (α : Type u) extends Lattice α where
  distributive : IsDistributive α

section Laws
variable {α : Type u} [Lattice α] {a b c d : α}

theorem le_sup_of_left (h : a ⊑ b) : a ⊑ b ⊔ c := le_trans h (le_sup_left _ _)
theorem le_sup_of_right (h : a ⊑ c) : a ⊑ b ⊔ c := le_trans h (le_sup_right _ _)
theorem inf_le_of_left (h : a ⊑ c) : a ⊓ b ⊑ c := le_trans (inf_le_left _ _) h
theorem inf_le_of_right (h : b ⊑ c) : a ⊓ b ⊑ c := le_trans (inf_le_right _ _) h

theorem sup_mono (h : a ⊑ c) (h' : b ⊑ d) : a ⊔ b ⊑ c ⊔ d :=
  sup_le (le_sup_of_left h) (le_sup_of_right h')

theorem inf_mono (h : a ⊑ c) (h' : b ⊑ d) : a ⊓ b ⊑ c ⊓ d :=
  le_inf (inf_le_of_left h) (inf_le_of_right h')

theorem sup_comm (a b : α) : a ⊔ b = b ⊔ a :=
  le_antisymm (sup_le (le_sup_right _ _) (le_sup_left _ _)) (sup_le (le_sup_right _ _) (le_sup_left _ _))

theorem inf_comm (a b : α) : a ⊓ b = b ⊓ a :=
  le_antisymm (le_inf (inf_le_right _ _) (inf_le_left _ _)) (le_inf (inf_le_right _ _) (inf_le_left _ _))

theorem sup_assoc (a b c : α) : a ⊔ b ⊔ c = a ⊔ (b ⊔ c) :=
  le_antisymm
    (sup_le (sup_mono (le_refl _) (le_sup_left _ _)) (le_sup_of_right (le_sup_right _ _)))
    (sup_le (le_sup_of_left (le_sup_left _ _)) (sup_mono (le_sup_right _ _) (le_refl _)))

theorem inf_assoc (a b c : α) : a ⊓ b ⊓ c = a ⊓ (b ⊓ c) :=
  le_antisymm
    (le_inf (inf_le_of_left (inf_le_left _ _)) (inf_mono (inf_le_right _ _) (le_refl _)))
    (le_inf (inf_mono (le_refl _) (inf_le_left _ _)) (inf_le_of_right (inf_le_right _ _)))

theorem sup_eq_right : a ⊔ b = b ↔ a ⊑ b :=
  ⟨fun h => h ▸ le_sup_left a b, fun h => le_antisymm (sup_le h (le_refl _)) (le_sup_right _ _)⟩

theorem inf_eq_left : a ⊓ b = a ↔ a ⊑ b :=
  ⟨fun h => h ▸ inf_le_right a b, fun h => le_antisymm (inf_le_left _ _) (le_inf (le_refl _) h)⟩

theorem sup_eq_left : a ⊔ b = a ↔ b ⊑ a := by rw [sup_comm]; exact sup_eq_right
theorem inf_eq_right : a ⊓ b = b ↔ b ⊑ a := by rw [inf_comm]; exact inf_eq_left

theorem sup_self (a : α) : a ⊔ a = a := sup_eq_right.2 (le_refl _)
theorem inf_self (a : α) : a ⊓ a = a := inf_eq_left.2 (le_refl _)

theorem sup_inf_self (a b : α) : a ⊔ (a ⊓ b) = a := sup_eq_left.2 (inf_le_left _ _)
theorem inf_sup_self (a b : α) : a ⊓ (a ⊔ b) = a := inf_eq_left.2 (le_sup_left _ _)

instance : Std.Commutative (α := α) Lattice.sup := ⟨sup_comm⟩
instance : Std.Associative (α := α) Lattice.sup := ⟨sup_assoc⟩
instance : Std.Commutative (α := α) Lattice.inf := ⟨inf_comm⟩
instance : Std.Associative (α := α) Lattice.inf := ⟨inf_assoc⟩

/-- One half of the modular law holds in every lattice. -/
theorem modular_le (h : a ⊑ c) : a ⊔ (b ⊓ c) ⊑ (a ⊔ b) ⊓ c :=
  sup_le (le_inf (le_sup_left _ _) h) (inf_mono (le_sup_right _ _) (le_refl _))

/-- One half of the distributive law holds in every lattice. -/
theorem distrib_le (a b c : α) : (a ⊓ b) ⊔ (a ⊓ c) ⊑ a ⊓ (b ⊔ c) :=
  sup_le (inf_mono (le_refl _) (le_sup_left _ _)) (inf_mono (le_refl _) (le_sup_right _ _))

/-- Every distributive lattice is modular. -/
theorem IsDistributive.modular (h : IsDistributive α) : IsModular α := by
  intro a b c hac
  rw [inf_comm (a ⊔ b) c, h, inf_eq_right.2 hac, inf_comm]

/-- The dual distributive law. -/
theorem IsDistributive.dual (h : IsDistributive α) (a b c : α) :
    a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  rw [h (a ⊔ b) a c, inf_comm (a ⊔ b) a, inf_sup_self, inf_comm (a ⊔ b) c, h c a b, ← sup_assoc,
    inf_comm c a, sup_inf_self, inf_comm c b]

end Laws

/-- The same elements with the order turned around. -/
@[instance_reducible] def dualLattice (α : Type u) [Lattice α] : Lattice α where
  le a b := b ⊑ a
  le_refl := le_refl
  le_antisymm h h' := le_antisymm h' h
  le_trans h h' := le_trans h' h
  sup a b := a ⊓ b
  inf a b := a ⊔ b
  le_sup_left := inf_le_left
  le_sup_right := inf_le_right
  sup_le h h' := le_inf h h'
  inf_le_left := le_sup_left
  inf_le_right := le_sup_right
  le_inf h h' := sup_le h h'

theorem IsModular.dual {α : Type u} [Lattice α] (h : IsModular α) :
    @IsModular α (dualLattice α) := by
  intro a b c (hca : c ⊑ a)
  show a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ c
  rw [sup_comm b c, inf_comm a, ← h c b a hca, sup_comm, inf_comm]

/-! ## The two minimal obstructions -/

/-- The diamond: a bottom, a top and three pairwise incomparable elements. -/
inductive M3 where
  | bot | a | b | c | top
  deriving DecidableEq

/-- The pentagon: a chain `bot < a < b < top` and an element `c` incomparable with `a` and `b`. -/
inductive N5 where
  | bot | a | b | c | top
  deriving DecidableEq

instance : Fintype M3 := ⟨[.bot, .a, .b, .c, .top], by decide, by intro x; cases x <;> decide⟩
instance : Fintype N5 := ⟨[.bot, .a, .b, .c, .top], by decide, by intro x; cases x <;> decide⟩

theorem size_m3 : size M3 = 5 := rfl
theorem size_n5 : size N5 = 5 := rfl

/-- The order of the diamond. -/
def M3.leb : M3 → M3 → Bool
  | .bot, _ => true
  | _, .top => true
  | x, y => decide (x = y)

/-- The join of the diamond. -/
def M3.join (x y : M3) : M3 := if x.leb y then y else if y.leb x then x else .top

/-- The meet of the diamond. -/
def M3.meet (x y : M3) : M3 := if x.leb y then x else if y.leb x then y else .bot

/-- The order of the pentagon. -/
def N5.leb : N5 → N5 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .b => true
  | x, y => decide (x = y)

/-- The join of the pentagon. -/
def N5.join (x y : N5) : N5 := if x.leb y then y else if y.leb x then x else .top

/-- The meet of the pentagon. -/
def N5.meet (x y : N5) : N5 := if x.leb y then x else if y.leb x then y else .bot

instance : BoundedLattice M3 where
  le x y := x.leb y = true
  le_refl x := by cases x <;> rfl
  le_antisymm {x y} := by cases x <;> cases y <;> decide
  le_trans {x y z} := by cases x <;> cases y <;> cases z <;> decide
  sup := M3.join
  inf := M3.meet
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le {x y z} := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf {x y z} := by cases x <;> cases y <;> cases z <;> decide
  bot := .bot
  top := .top
  bot_le x := by cases x <;> rfl
  le_top x := by cases x <;> rfl

instance : BoundedLattice N5 where
  le x y := x.leb y = true
  le_refl x := by cases x <;> rfl
  le_antisymm {x y} := by cases x <;> cases y <;> decide
  le_trans {x y z} := by cases x <;> cases y <;> cases z <;> decide
  sup := N5.join
  inf := N5.meet
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le {x y z} := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf {x y z} := by cases x <;> cases y <;> cases z <;> decide
  bot := .bot
  top := .top
  bot_le x := by cases x <;> rfl
  le_top x := by cases x <;> rfl

/-- The diamond is modular. -/
theorem m3_modular : IsModular M3 := by
  intro x y z h
  revert h
  cases x <;> cases y <;> cases z <;> first | (intro; rfl) | (intro h; cases h)

/-- The diamond is not distributive: `a ⊓ (b ⊔ c) = a` and `(a ⊓ b) ⊔ (a ⊓ c) = bot`. -/
theorem m3_not_distributive : ¬ IsDistributive M3 := fun h => by cases h .a .b .c

/-- The pentagon is not modular: `a ⊔ (c ⊓ b) = a` and `(a ⊔ c) ⊓ b = b`. -/
theorem n5_not_modular : ¬ IsModular N5 := fun h => by cases h .a .c .b rfl

theorem n5_not_distributive : ¬ IsDistributive N5 := fun h => n5_not_modular h.modular

instance : ModularLattice M3 := ⟨m3_modular⟩

/-- An injective map that preserves joins and meets. -/
structure IsEmbedding {α : Type u} {β : Type v} [Lattice α] [Lattice β] (f : α → β) : Prop where
  inj : ∀ x y, f x = f y → x = y
  sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y
  inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y

section Obstructions
variable {α : Type u} [Lattice α]

/-- Three elements that span a pentagon. -/
theorem pentagon_embedding {a b c : α} (hab : a ⊏ b) (hi : a ⊓ c = b ⊓ c) (hs : a ⊔ c = b ⊔ c) :
    ∃ f : N5 → α, IsEmbedding f := by
  have h1 : a ⊓ c ⊑ a := inf_le_left _ _
  have h2 : a ⊓ c ⊑ c := inf_le_right _ _
  have h3 : a ⊑ a ⊔ c := le_sup_left _ _
  have h4 : c ⊑ a ⊔ c := le_sup_right _ _
  have h5 : b ⊑ a ⊔ c := hs ▸ le_sup_left _ _
  have h6 : a ⊓ c ⊑ b := le_trans h1 hab.1
  have h7 : a ⊓ c ⊑ a ⊔ c := le_trans h1 h3
  -- `c` is comparable with neither `a` nor `b`
  have hca : ¬ c ⊑ b := fun h => hab.2 (le_antisymm hab.1 (by
    rw [inf_eq_right.2 h] at hi
    exact le_trans h5 (sup_le (le_refl _) (hi ▸ h1))))
  have hac : ¬ a ⊑ c := fun h => hab.2 (le_antisymm hab.1 (by
    rw [sup_eq_right.2 h] at hs
    exact le_trans (le_inf (le_refl _) (hs ▸ le_sup_left _ _)) (hi ▸ h1)))
  have hbc : ¬ b ⊑ c := fun h => hac (le_trans hab.1 h)
  have hca' : ¬ c ⊑ a := fun h => hca (le_trans h hab.1)
  refine ⟨fun | .bot => a ⊓ c | .a => a | .b => b | .c => c | .top => a ⊔ c, ?_, ?_, ?_⟩
  · have e1 : a ⊓ c ≠ a := fun e => hac (e ▸ h2)
    have e2 : a ⊓ c ≠ c := fun e => hca' (e ▸ h1)
    have e3 : a ⊓ c ≠ b := fun e => hbc (e ▸ h2)
    have e4 : a ≠ a ⊔ c := fun e => hca' (e ▸ h4)
    have e5 : c ≠ a ⊔ c := fun e => hac (e ▸ h3)
    have e6 : b ≠ a ⊔ c := fun e => hca (e ▸ h4)
    have e7 : a ≠ c := fun e => hac (le_of_eq e)
    have e8 : b ≠ c := fun e => hbc (le_of_eq e)
    have e9 : a ⊓ c ≠ a ⊔ c := fun e => e1 (le_antisymm h1 (e ▸ h3))
    have e0 := hab.2
    intro x y
    cases x <;> cases y <;> intro h <;> first | rfl | (exfalso; first | exact absurd h ‹_› | exact absurd h.symm ‹_›)
  · intro x y
    cases x <;> cases y <;> first
      | exact (sup_self _).symm
      | exact (sup_eq_right.2 ‹_›).symm
      | exact (sup_eq_left.2 ‹_›).symm
      | exact (sup_eq_right.2 hab.1).symm
      | exact (sup_eq_left.2 hab.1).symm
      | rfl
      | exact sup_comm _ _
      | exact hs
      | exact hs.trans (sup_comm _ _)
  · intro x y
    cases x <;> cases y <;> first
      | exact (inf_self _).symm
      | exact (inf_eq_left.2 ‹_›).symm
      | exact (inf_eq_right.2 ‹_›).symm
      | exact (inf_eq_left.2 hab.1).symm
      | exact (inf_eq_right.2 hab.1).symm
      | rfl
      | exact inf_comm _ _
      | exact hi
      | exact hi.trans (inf_comm _ _)

/-- Three elements that span a diamond. -/
theorem diamond_embedding {a b c o i : α} (hoi : o ≠ i)
    (ab : a ⊓ b = o) (bc : b ⊓ c = o) (ac : a ⊓ c = o)
    (ab' : a ⊔ b = i) (bc' : b ⊔ c = i) (ac' : a ⊔ c = i) : ∃ f : M3 → α, IsEmbedding f := by
  have ha : o ⊑ a := ab ▸ inf_le_left _ _
  have hb : o ⊑ b := ab ▸ inf_le_right _ _
  have hc : o ⊑ c := bc ▸ inf_le_right _ _
  have ha' : a ⊑ i := ab' ▸ le_sup_left _ _
  have hb' : b ⊑ i := ab' ▸ le_sup_right _ _
  have hc' : c ⊑ i := bc' ▸ le_sup_right _ _
  have h0 : o ⊑ i := le_trans ha ha'
  -- two elements with the same join and meet to a third cannot be comparable to it
  have key : ∀ {x y z : α}, x ⊓ y = o → y ⊓ z = o → x ⊔ z = i → x ⊔ y = i → y ⊔ z = i → ¬ x ⊑ y := by
    intro x y z h1 h2 h3 h4 h5 h
    rw [inf_eq_left.2 h] at h1
    rw [sup_eq_right.2 h] at h4
    have hzi : z ⊑ i := h3 ▸ le_sup_right _ _
    have hoz : o ⊑ z := h2 ▸ inf_le_right _ _
    rw [h1, sup_eq_right.2 hoz] at h3
    rw [h4, h3, inf_self] at h2
    exact hoi h2.symm
  have nab := key ab bc ac' ab' bc'
  have nba := key ((inf_comm _ _).trans ab) ac bc' ((sup_comm _ _).trans ab') ac'
  have nac := key ac ((inf_comm _ _).trans bc) ab' ac' ((sup_comm _ _).trans bc')
  have nca := key ((inf_comm _ _).trans ac) ab ((sup_comm _ _).trans bc') ((sup_comm _ _).trans ac') ab'
  have nbc := key bc ((inf_comm _ _).trans ac) ((sup_comm _ _).trans ab') bc' ((sup_comm _ _).trans ac')
  have ncb := key ((inf_comm _ _).trans bc) ((inf_comm _ _).trans ab) ((sup_comm _ _).trans ac')
    ((sup_comm _ _).trans bc') ((sup_comm _ _).trans ab')
  have ba := (inf_comm _ _).trans ab
  have cb := (inf_comm _ _).trans bc
  have ca := (inf_comm _ _).trans ac
  have ba' := (sup_comm _ _).trans ab'
  have cb' := (sup_comm _ _).trans bc'
  have ca' := (sup_comm _ _).trans ac'
  refine ⟨fun | .bot => o | .a => a | .b => b | .c => c | .top => i, ?_, ?_, ?_⟩
  · have e1 : a ≠ b := fun e => nab (le_of_eq e)
    have e2 : a ≠ c := fun e => nac (le_of_eq e)
    have e3 : b ≠ c := fun e => nbc (le_of_eq e)
    have e4 : o ≠ a := fun e => nab (e ▸ hb)
    have e5 : o ≠ b := fun e => nba (e ▸ ha)
    have e6 : o ≠ c := fun e => nca (e ▸ ha)
    have e7 : a ≠ i := fun e => nba (e ▸ hb')
    have e8 : b ≠ i := fun e => nab (e ▸ ha')
    have e9 : c ≠ i := fun e => nac (e ▸ ha')
    intro x y
    cases x <;> cases y <;> intro h <;> first | rfl | (exfalso; first | exact absurd h ‹_› | exact absurd h.symm ‹_›)
  · intro x y
    cases x <;> cases y <;> first
      | exact (sup_self _).symm
      | exact (sup_eq_right.2 ‹_›).symm
      | exact (sup_eq_left.2 ‹_›).symm
      | exact Eq.symm ‹_›
  · intro x y
    cases x <;> cases y <;> first
      | exact (inf_self _).symm
      | exact (inf_eq_left.2 ‹_›).symm
      | exact (inf_eq_right.2 ‹_›).symm
      | exact Eq.symm ‹_›

/-- A lattice embedding pulls the modular law back. -/
theorem IsEmbedding.modular {β : Type v} [Lattice β] {f : β → α} (h : IsEmbedding f)
    (hm : IsModular α) : IsModular β := by
  intro a b c hac
  apply h.inj
  rw [h.sup, h.inf, h.inf, h.sup]
  exact hm _ _ _ (sup_eq_right.1 (by rw [← h.sup, sup_eq_right.2 hac]))

/-- A lattice embedding pulls the distributive law back. -/
theorem IsEmbedding.distributive {β : Type v} [Lattice β] {f : β → α} (h : IsEmbedding f)
    (hd : IsDistributive α) : IsDistributive β := by
  intro a b c
  apply h.inj
  simp only [h.sup, h.inf]
  exact hd _ _ _

/-- **Dedekind.** A lattice is modular exactly when it has no pentagon sublattice. -/
theorem modular_iff_no_n5 : IsModular α ↔ ¬ ∃ f : N5 → α, IsEmbedding f := by
  refine ⟨fun hm ⟨f, hf⟩ => n5_not_modular (hf.modular hm), fun hn a b c hac => ?_⟩
  apply Classical.byContradiction
  intro hne
  apply hn
  refine pentagon_embedding (c := b) ⟨modular_le hac, hne⟩ ?_ ?_
  · refine le_antisymm (inf_mono (modular_le hac) (le_refl _)) (le_inf ?_ (inf_le_right _ _))
    exact le_sup_of_right (le_inf (inf_le_right _ _) (inf_le_of_left (inf_le_right _ _)))
  · refine le_antisymm (sup_mono (modular_le hac) (le_refl _)) (sup_le ?_ (le_sup_right _ _))
    exact inf_le_of_left (sup_mono (le_sup_left _ _) (le_refl _))

/-- The element `(x ⊓ (y ⊔ z)) ⊔ (y ⊓ z)` used to build a diamond. -/
def median (x y z : α) : α := (x ⊓ (y ⊔ z)) ⊔ (y ⊓ z)

theorem median_inf (hm : IsModular α) (x y z : α) :
    median x y z ⊓ median y x z = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z) := by
  have h1 : y ⊓ z ⊑ median y x z :=
    le_sup_of_left (inf_mono (le_refl _) (le_sup_right _ _))
  have h2 : x ⊓ z ⊑ x ⊓ (y ⊔ z) := inf_mono (le_refl _) (le_sup_right _ _)
  have e1 := hm (y ⊓ z) (x ⊓ (y ⊔ z)) (median y x z) h1
  have e2 := hm (x ⊓ z) (y ⊓ (x ⊔ z)) (x ⊓ (y ⊔ z)) h2
  have e3 : y ⊓ (x ⊔ z) ⊓ (x ⊓ (y ⊔ z)) = x ⊓ y :=
    le_antisymm (le_inf (inf_le_of_right (inf_le_left _ _)) (inf_le_of_left (inf_le_left _ _)))
      (le_inf (le_inf (inf_le_right _ _) (inf_le_of_left (le_sup_left _ _)))
        (le_inf (inf_le_left _ _) (inf_le_of_right (le_sup_left _ _))))
  rw [e3] at e2
  unfold median at *
  rw [sup_comm (x ⊓ (y ⊔ z)) (y ⊓ z), ← e1, inf_comm (x ⊓ (y ⊔ z)) _,
    sup_comm (y ⊓ (x ⊔ z)) (x ⊓ z), ← e2]
  ac_rfl

theorem median_sup (hm : IsModular α) (x y z : α) :
    median x y z ⊔ median y x z = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (x ⊔ z) := by
  have h := @median_inf α (dualLattice α) hm.dual x y z
  have e : ∀ x y z : α, @median α (dualLattice α) x y z = median x y z := by
    intro x y z
    show (x ⊔ (y ⊓ z)) ⊓ (y ⊔ z) = (x ⊓ (y ⊔ z)) ⊔ (y ⊓ z)
    rw [sup_comm x, ← hm _ x _ (inf_le_of_left (le_sup_left _ _)), sup_comm]
  rw [e, e] at h
  exact h

theorem median_comm (x y z : α) : median x y z = median x z y := by
  unfold median; rw [sup_comm y z, inf_comm y z]

/-- **Birkhoff.** A modular lattice is distributive exactly when it has no diamond sublattice. -/
theorem distributive_iff_no_m3 (hm : IsModular α) :
    IsDistributive α ↔ ¬ ∃ f : M3 → α, IsEmbedding f := by
  refine ⟨fun hd ⟨f, hf⟩ => m3_not_distributive (hf.distributive hd), fun hn x y z => ?_⟩
  apply Classical.byContradiction
  intro hne
  apply hn
  refine diamond_embedding (a := median x y z) (b := median y x z) (c := median z x y)
    (o := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z)) (i := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (x ⊔ z)) ?_
    (median_inf hm x y z) ?_ ?_ (median_sup hm x y z) ?_ ?_
  · intro e
    apply hne
    have e1 : x ⊓ ((x ⊔ y) ⊓ (y ⊔ z) ⊓ (x ⊔ z)) = x ⊓ (y ⊔ z) :=
      le_antisymm (inf_mono (le_refl _) (inf_le_of_left (inf_le_right _ _)))
        (le_inf (inf_le_left _ _) (le_inf (le_inf (inf_le_of_left (le_sup_left _ _))
          (inf_le_right _ _)) (inf_le_of_left (le_sup_left _ _))))
    have h : (x ⊓ y) ⊔ (x ⊓ z) ⊑ x := sup_le (inf_le_left _ _) (inf_le_left _ _)
    have e2 : x ⊓ ((x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z)) = (x ⊓ y) ⊔ (x ⊓ z) := by
      have := hm _ (y ⊓ z) x h
      rw [sup_eq_left.2 (le_sup_of_left (le_inf (inf_le_right _ _)
        (inf_le_of_left (inf_le_left _ _))))] at this
      rw [this, inf_comm]
      ac_rfl
    rw [← e1, ← e, e2]
  · rw [median_comm y x z, median_comm z x y, median_inf hm y z x]; ac_rfl
  · rw [median_comm x y z, median_inf hm x z y]; ac_rfl
  · rw [median_comm y x z, median_comm z x y, median_sup hm y z x]; ac_rfl
  · rw [median_comm x y z, median_sup hm x z y]; ac_rfl

/-- **Dedekind and Birkhoff.** A lattice is distributive exactly when it contains neither the
pentagon nor the diamond. -/
theorem distributive_iff_no_n5_m3 : IsDistributive α ↔
    (¬ ∃ f : N5 → α, IsEmbedding f) ∧ ¬ ∃ f : M3 → α, IsEmbedding f := by
  refine ⟨fun hd => ⟨modular_iff_no_n5.1 hd.modular, (distributive_iff_no_m3 hd.modular).1 hd⟩, ?_⟩
  exact fun ⟨h1, h2⟩ => (distributive_iff_no_m3 (modular_iff_no_n5.2 h1)).2 h2

/-- Every lattice with at most four elements is distributive. -/
theorem distributive_of_size_le_four [Fintype α] (h : size α ≤ 4) : IsDistributive α := by
  refine distributive_iff_no_n5_m3.2 ⟨fun ⟨f, hf⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
  all_goals
    have := card_le_of_inj (s := fun _ => True) (t := fun _ : α => True) f (fun _ _ => trivial)
      fun x y _ _ => hf.inj x y
    rw [card_univ, card_univ] at this
    exact absurd (Nat.le_trans this h) (by decide)

end Obstructions

/-- Five is the exact smallest size, for both laws and with both obstructions. -/
theorem minimal_obstruction_size :
    (∀ (α : Type u) [Lattice α] [Fintype α], size α ≤ 4 → IsDistributive α ∧ IsModular α) ∧
    (size M3 = 5 ∧ IsModular M3 ∧ ¬ IsDistributive M3) ∧
    (size N5 = 5 ∧ ¬ IsModular N5 ∧ ¬ IsDistributive N5) :=
  ⟨fun _ _ _ h => ⟨distributive_of_size_le_four h, (distributive_of_size_le_four h).modular⟩,
    ⟨rfl, m3_modular, m3_not_distributive⟩, rfl, n5_not_modular, n5_not_distributive⟩

/-! ## Downsets -/

/-- A subset of a poset that is closed under going down. -/
@[ext] structure Downset (P : Type u) [Poset P] where
  /-- Membership. -/
  mem : P → Prop
  down : ∀ {a b}, a ⊑ b → mem b → mem a

/-- The downsets of a poset, ordered by inclusion. Join is union and meet is intersection. -/
instance (P : Type u) [Poset P] : BoundedLattice (Downset P) where
  le I J := ∀ x, I.mem x → J.mem x
  le_refl _ _ h := h
  le_antisymm h h' := Downset.ext (funext fun x => propext ⟨h x, h' x⟩)
  le_trans h h' x hx := h' x (h x hx)
  sup I J := ⟨fun x => I.mem x ∨ J.mem x, fun h hb => hb.imp (I.down h) (J.down h)⟩
  inf I J := ⟨fun x => I.mem x ∧ J.mem x, fun h hb => hb.imp (I.down h) (J.down h)⟩
  le_sup_left _ _ _ := .inl
  le_sup_right _ _ _ := .inr
  sup_le h h' x hx := hx.elim (h x) (h' x)
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf h h' x hx := ⟨h x hx, h' x hx⟩
  bot := ⟨fun _ => False, fun _ h => h⟩
  top := ⟨fun _ => True, fun _ h => h⟩
  bot_le _ _ h := h.elim
  le_top _ _ _ := trivial

/-- The downset lattice of any poset is distributive. -/
theorem downset_distributive (P : Type u) [Poset P] : IsDistributive (Downset P) :=
  fun _ _ _ => Downset.ext (funext fun _ => propext and_or_left)

instance (P : Type u) [Poset P] : DistributiveLattice (Downset P) := ⟨downset_distributive P⟩

/-- A distributive lattice as a modular one. -/
@[instance_reducible] def DistributiveLattice.toModular (α : Type u) [h : DistributiveLattice α] :
    ModularLattice α :=
  { h with modular := h.distributive.modular }

/-! ## Birkhoff's representation theorem -/

/-- A bijection that preserves joins and meets, with its inverse. -/
structure LatticeIso (α : Type u) (β : Type v) [Lattice α] [Lattice β] where
  /-- The map. -/
  toFun : α → β
  /-- The inverse map. -/
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_sup : ∀ x y, toFun (x ⊔ y) = toFun x ⊔ toFun y
  map_inf : ∀ x y, toFun (x ⊓ y) = toFun x ⊓ toFun y

theorem LatticeIso.embedding {α : Type u} {β : Type v} [Lattice α] [Lattice β]
    (e : LatticeIso α β) : IsEmbedding e.toFun :=
  ⟨fun x y h => by rw [← e.left_inv x, h, e.left_inv], e.map_sup, e.map_inf⟩

section Birkhoff
variable {L : Type u} [BoundedLattice L]

/-- Join-irreducible: not the least element, and not a join of two other elements. -/
def IsJoinIrreducible (j : L) : Prop := j ≠ bot ∧ ∀ a b, j = a ⊔ b → j = a ∨ j = b

variable (L) in
/-- The poset `J(L)` of join-irreducible elements. -/
abbrev JoinIrr : Type u := {j : L // IsJoinIrreducible j}

/-- The map `x ↦ {j | j ⊑ x}` into the downsets of `J(L)`. -/
def birkhoffMap (x : L) : Downset (JoinIrr L) :=
  ⟨fun j => j.1 ⊑ x, fun h h' => le_trans h h'⟩

/-- The join of a list. -/
def joinList (l : List L) : L := l.foldr Lattice.sup bot

theorem joinList_isLUB (l : List L) : IsLUB (· ∈ l) (joinList l) := by
  induction l with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun v _ => bot_le v⟩
  | cons a l ih =>
    refine ⟨fun x hx => ?_, fun v hv => sup_le (hv a (.head _)) (ih.2 v fun x hx => hv x (.tail _ hx))⟩
    cases hx with
    | head => exact le_sup_left _ _
    | tail _ hx => exact le_sup_of_right (ih.1 x hx)

open Classical in
/-- The join of a subset of a finite bounded lattice. -/
noncomputable def bigJoin [Fintype L] (s : L → Prop) : L :=
  joinList ((Fintype.elems (α := L)).filter fun x => decide (s x))

theorem bigJoin_isLUB [Fintype L] (s : L → Prop) : IsLUB s (bigJoin s) := by
  classical
  have h := joinList_isLUB ((Fintype.elems (α := L)).filter fun x => decide (s x))
  exact ⟨fun x hx => h.1 x (List.mem_filter.2 ⟨Fintype.complete x, decide_eq_true hx⟩),
    fun v hv => h.2 v fun x hx => hv x (of_decide_eq_true (List.mem_filter.1 hx).2)⟩

/-- The inverse map `I ↦ ⋁ I`. -/
noncomputable def birkhoffInv [Fintype L] (I : Downset (JoinIrr L)) : L :=
  bigJoin (underlying I.mem)

/-- In a finite lattice every element is the join of the join-irreducibles below it. -/
theorem le_of_joinIrr_le [Fintype L] : ∀ (x v : L),
    (∀ j, IsJoinIrreducible j → j ⊑ x → j ⊑ v) → x ⊑ v := by
  have key : ∀ (n : Nat) (x v : L), card (fun y => y ⊏ x) < n →
      (∀ j, IsJoinIrreducible j → j ⊑ x → j ⊑ v) → x ⊑ v := by
    intro n
    induction n with
    | zero => intro x v h; omega
    | succ n ih =>
      intro x v hn hv
      by_cases h0 : x = bot
      · exact h0 ▸ bot_le v
      by_cases hj : IsJoinIrreducible x
      · exact hv x hj (le_refl _)
      have : ∃ a b, x = a ⊔ b ∧ x ≠ a ∧ x ≠ b := by
        apply Classical.byContradiction
        intro hc
        refine hj ⟨h0, fun a b e => Classical.byContradiction fun ho => hc ⟨a, b, e, ?_⟩⟩
        exact ⟨fun h => ho (.inl h), fun h => ho (.inr h)⟩
      obtain ⟨a, b, e, ha, hb⟩ := this
      have step : ∀ c, c ⊑ x → x ≠ c → c ⊑ v := by
        intro c hc hne
        have hlt : c ⊏ x := ⟨hc, fun h => hne h.symm⟩
        refine ih c v (Nat.lt_of_lt_of_le (card_lt (fun y hy => lt_of_lt_of_le hy hc) hlt lt_irrefl)
          (Nat.le_of_lt_succ hn)) fun j hj hjc => hv j hj (le_trans hjc hc)
      rw [e]
      exact sup_le (step a (e ▸ le_sup_left _ _) ha) (step b (e ▸ le_sup_right _ _) hb)
  exact fun x v => key _ x v (Nat.lt_succ_self _)

/-- `birkhoffMap` reflects and preserves the order of any finite lattice. -/
theorem birkhoffMap_le_iff [Fintype L] (x y : L) : birkhoffMap x ⊑ birkhoffMap y ↔ x ⊑ y :=
  ⟨fun h => le_of_joinIrr_le x y fun j hj hx => h ⟨j, hj⟩ hx, fun h _ hj => le_trans hj h⟩

theorem birkhoffMap_injective [Fintype L] (x y : L) (h : birkhoffMap x = birkhoffMap y) : x = y :=
  le_antisymm ((birkhoffMap_le_iff x y).1 (le_of_eq h)) ((birkhoffMap_le_iff y x).1 (le_of_eq h.symm))

theorem birkhoffMap_inf (x y : L) : birkhoffMap (x ⊓ y) = birkhoffMap x ⊓ birkhoffMap y :=
  Downset.ext (funext fun _ => propext
    ⟨fun h => ⟨le_trans h (inf_le_left _ _), le_trans h (inf_le_right _ _)⟩, fun h => le_inf h.1 h.2⟩)

/-- In a distributive lattice a join-irreducible below a join is below one of the two parts. -/
theorem joinIrr_prime (hd : IsDistributive L) {j a b : L} (hj : IsJoinIrreducible j)
    (h : j ⊑ a ⊔ b) : j ⊑ a ∨ j ⊑ b := by
  have e : j = (j ⊓ a) ⊔ (j ⊓ b) := by rw [← hd, inf_eq_left.2 h]
  exact (hj.2 _ _ e).imp (fun h => inf_eq_left.1 h.symm) fun h => inf_eq_left.1 h.symm

theorem joinIrr_le_joinList (hd : IsDistributive L) {j : L} (hj : IsJoinIrreducible j) (l : List L)
    (h : j ⊑ joinList l) : ∃ x, x ∈ l ∧ j ⊑ x := by
  induction l with
  | nil => exact absurd (le_antisymm h (bot_le _)) hj.1
  | cons a l ih =>
    rcases joinIrr_prime hd hj h with h | h
    · exact ⟨a, .head _, h⟩
    · obtain ⟨x, hx, hjx⟩ := ih h
      exact ⟨x, .tail _ hx, hjx⟩

/-- **Birkhoff's representation theorem.** For a finite distributive lattice `L`, the map
`x ↦ {j ∈ J(L) | j ⊑ x}` is an isomorphism onto the downsets of `J(L)`, with inverse `I ↦ ⋁ I`. -/
noncomputable def birkhoffIso [Fintype L] (hd : IsDistributive L) :
    LatticeIso L (Downset (JoinIrr L)) where
  toFun := birkhoffMap
  invFun := birkhoffInv
  left_inv x := by
    refine isLUB_unique (bigJoin_isLUB _) ⟨?_, fun v hv => ?_⟩
    · rintro _ ⟨j, hj, rfl⟩; exact hj
    · exact le_of_joinIrr_le x v fun j hj hx => hv j ⟨⟨j, hj⟩, hx, rfl⟩
  right_inv I := by
    classical
    refine Downset.ext (funext fun j => propext ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨x, hx, hjx⟩ := joinIrr_le_joinList hd j.2 _ h
      obtain ⟨k, hk, rfl⟩ := of_decide_eq_true (List.mem_filter.1 hx).2
      exact I.down (a := j) (b := k) hjx hk
    · exact (bigJoin_isLUB _).1 _ ⟨j, h, rfl⟩
  map_sup x y := Downset.ext (funext fun j => propext
    ⟨joinIrr_prime hd j.2, fun h => h.elim le_sup_of_left le_sup_of_right⟩)
  map_inf := birkhoffMap_inf

/-- The theorem as one statement about `birkhoffMap` and `birkhoffInv`. -/
theorem birkhoff_representation [Fintype L] (hd : IsDistributive L) :
    (∀ x : L, birkhoffInv (birkhoffMap x) = x) ∧
    (∀ I : Downset (JoinIrr L), birkhoffMap (birkhoffInv I) = I) ∧
    (∀ x y : L, birkhoffMap (x ⊔ y) = birkhoffMap x ⊔ birkhoffMap y) ∧
    (∀ x y : L, birkhoffMap (x ⊓ y) = birkhoffMap x ⊓ birkhoffMap y) ∧
    (birkhoffMap (bot : L) = bot ∧ birkhoffMap (top : L) = top) ∧
    ∀ x y : L, birkhoffMap x ⊑ birkhoffMap y ↔ x ⊑ y :=
  ⟨(birkhoffIso hd).left_inv, (birkhoffIso hd).right_inv, (birkhoffIso hd).map_sup,
    birkhoffMap_inf, ⟨Downset.ext (funext fun j => propext
      ⟨fun h => j.2.1 (le_antisymm h (bot_le _)), False.elim⟩),
      Downset.ext (funext fun _ => propext ⟨fun _ => trivial, fun _ => le_top _⟩)⟩,
    birkhoffMap_le_iff⟩

/-- For every finite bounded lattice, `birkhoffMap` is onto exactly when the lattice is
distributive. It is always injective. -/
theorem birkhoffMap_surjective_iff [Fintype L] :
    (∀ I : Downset (JoinIrr L), ∃ x, birkhoffMap x = I) ↔ IsDistributive L := by
  refine ⟨fun hs => ?_, fun hd I => ⟨_, (birkhoffIso hd).right_inv I⟩⟩
  have hsup : ∀ x y : L, birkhoffMap (x ⊔ y) = birkhoffMap x ⊔ birkhoffMap y := by
    intro x y
    obtain ⟨z, hz⟩ := hs (birkhoffMap x ⊔ birkhoffMap y)
    refine le_antisymm ?_ (sup_le ((birkhoffMap_le_iff _ _).2 (le_sup_left _ _))
      ((birkhoffMap_le_iff _ _).2 (le_sup_right _ _)))
    rw [← hz, birkhoffMap_le_iff]
    exact sup_le ((birkhoffMap_le_iff _ _).1 (hz ▸ le_sup_left _ _))
      ((birkhoffMap_le_iff _ _).1 (hz ▸ le_sup_right _ _))
  exact IsEmbedding.distributive ⟨birkhoffMap_injective, hsup, birkhoffMap_inf⟩ (downset_distributive _)

end Birkhoff

/-! ## Why the obstructions fail the representation theorem -/

theorem m3_joinIrr (x : M3) : IsJoinIrreducible x ↔ x = .a ∨ x = .b ∨ x = .c := by
  constructor
  · intro h
    cases x with
    | bot => exact absurd rfl h.1
    | top => exact ((h.2 .a .b rfl).elim (fun h => by cases h) fun h => by cases h)
    | a => simp
    | b => simp
    | c => simp
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨(by intro h; cases h), fun x y h => by revert h; cases x <;> cases y <;> decide⟩

/-- On the diamond the map is injective, and the downset `{a, b}` is not in its image. -/
theorem m3_birkhoff : (∀ x y : M3, birkhoffMap x = birkhoffMap y → x = y) ∧
    ∃ I : Downset (JoinIrr M3), (∀ j, I.mem j ↔ j.1 = .a ∨ j.1 = .b) ∧ ∀ x, birkhoffMap x ≠ I := by
  have ha : IsJoinIrreducible M3.a := (m3_joinIrr _).2 (by simp)
  have hb : IsJoinIrreducible M3.b := (m3_joinIrr _).2 (by simp)
  have hc : IsJoinIrreducible M3.c := (m3_joinIrr _).2 (by simp)
  refine ⟨birkhoffMap_injective, ⟨fun j => j.1 = .a ∨ j.1 = .b, ?_⟩, fun _ => Iff.rfl, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ (h : M3.leb x y = true) hm
    have := (m3_joinIrr x).1 hx
    revert h hm this
    cases x <;> cases y <;> simp [M3.leb]
  · intro x h
    have h1 : M3.a ⊑ x := (congrArg (fun I => I.mem ⟨_, ha⟩) h).mpr (.inl rfl)
    have h2 : M3.b ⊑ x := (congrArg (fun I => I.mem ⟨_, hb⟩) h).mpr (.inr rfl)
    have h3 : ¬ M3.c ⊑ x := fun h3 => by
      have := (congrArg (fun I => I.mem ⟨_, hc⟩) h).mp h3
      exact absurd this (by simp)
    replace h1 : M3.leb .a x = true := h1
    replace h2 : M3.leb .b x = true := h2
    replace h3 : ¬ M3.leb .c x = true := h3
    revert h1 h2 h3
    cases x <;> decide

/-- Neither obstruction is isomorphic to the downset lattice of any poset. -/
theorem obstructions_not_downset_lattices (P : Type u) [Poset P] :
    (LatticeIso M3 (Downset P) → False) ∧ (LatticeIso N5 (Downset P) → False) :=
  ⟨fun e => m3_not_distributive (e.embedding.distributive (downset_distributive P)),
    fun e => n5_not_distributive (e.embedding.distributive (downset_distributive P))⟩

/-- The chain with `n` elements has exactly `n + 1` downsets: `i ↦ {a | a < i}` is a bijection from
`Fin (n + 1)`. With `n = 4` this is a poset with five downsets, so the size of the diamond alone
does not rule it out as a downset lattice. -/
theorem chain_downsets (n : Nat) :
    letI := finPoset n
    ∃ f : Fin (n + 1) → Downset (Fin n), (∀ i a, (f i).mem a ↔ a.1 < i.1) ∧
      (∀ i j, f i = f j → i = j) ∧ ∀ I, ∃ i, f i = I := by
  letI := finPoset n
  let f : Fin (n + 1) → Downset (Fin n) :=
    fun i => ⟨fun a => a.1 < i.1, fun {a b} (h : a.1 ≤ b.1) hb => Nat.lt_of_le_of_lt h hb⟩
  refine ⟨f, fun _ _ => Iff.rfl, fun i j h => ?_, fun I => ?_⟩
  · have key : ∀ i j : Fin (n + 1), f i = f j → i.1 ≤ j.1 := by
      intro i j h
      apply Classical.byContradiction
      intro hlt
      have : j.1 < j.1 := (congrArg (fun I => I.mem ⟨j.1, by omega⟩) h).mp (Nat.not_le.1 hlt)
      omega
    exact Fin.ext (Nat.le_antisymm (key i j h) (key j i h.symm))
  · have hl := isLeast_least (p := fun k => k = n ∨ ∃ h : k < n, ¬ I.mem ⟨k, h⟩) (.inl rfl)
    have hle := hl.2 n (.inl rfl)
    refine ⟨⟨least fun k => k = n ∨ ∃ h : k < n, ¬ I.mem ⟨k, h⟩, by omega⟩, ?_⟩
    refine Downset.ext (funext fun a => propext ⟨fun ha => ?_, fun ha => ?_⟩)
    · apply Classical.byContradiction
      intro hn
      exact absurd (hl.2 a.1 (.inr ⟨a.2, hn⟩)) (Nat.not_le.2 ha)
    · apply Classical.byContradiction
      intro hn
      rcases hl.1 with h | ⟨h, h'⟩
      · exact hn (h.symm ▸ a.2 : a.1 < least _)
      · exact h' (I.down (a := ⟨_, h⟩) (b := a) (Nat.not_lt.1 hn) ha)

/-- A least element cannot be dropped from the representation theorem. The empty lattice is
distributive, and no map from it onto the downsets of a poset exists, because every poset has the
empty downset. -/
theorem empty_lattice_obstruction : ∃ L : Lattice Empty, @IsDistributive Empty L ∧
    ∀ (P : Type u) [Poset P], ¬ ∃ f : Empty → Downset P, ∀ I, ∃ x, f x = I :=
  ⟨{ le := fun x => x.elim, le_refl := fun x => x.elim, le_antisymm := fun {x} => x.elim,
     le_trans := fun {x} => x.elim, sup := fun x => x.elim, inf := fun x => x.elim,
     le_sup_left := fun x => x.elim, le_sup_right := fun x => x.elim, sup_le := fun {x} => x.elim,
     inf_le_left := fun x => x.elim, inf_le_right := fun x => x.elim, le_inf := fun {x} => x.elim },
    fun x => x.elim, fun _ _ ⟨_, hf⟩ => (hf bot).elim fun x _ => x.elim⟩

end OrderLatticeCombinatorics
