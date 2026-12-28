import OrderLatticeCombinatorics.Finite

/-!
# Posets, Galois connections, closure operators and fixed points
-/

namespace OrderLatticeCombinatorics

universe u v w

/-- A partially ordered set. -/
class Poset (α : Type u) where
  /-- The order. -/
  le : α → α → Prop
  le_refl : ∀ a, le a a
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_trans : ∀ {a b c}, le a b → le b c → le a c

export Poset (le_refl le_antisymm le_trans)

@[inherit_doc] scoped infix:50 " ⊑ " => Poset.le

/-- The strict order. -/
def Poset.lt {α : Type u} [Poset α] (a b : α) : Prop := a ⊑ b ∧ a ≠ b

@[inherit_doc] scoped infix:50 " ⊏ " => Poset.lt

section Basic
variable {α : Type u} [Poset α] {a b c : α}

theorem le_of_eq (h : a = b) : a ⊑ b := h ▸ le_refl a

theorem lt_of_lt_of_le (h : a ⊏ b) (h' : b ⊑ c) : a ⊏ c :=
  ⟨le_trans h.1 h', fun e => h.2 (le_antisymm h.1 (e ▸ h'))⟩

theorem lt_of_le_of_lt (h : a ⊑ b) (h' : b ⊏ c) : a ⊏ c :=
  ⟨le_trans h h'.1, fun e => h'.2 (le_antisymm h'.1 (e ▸ h))⟩

theorem not_le_of_lt (h : a ⊏ b) : ¬ b ⊑ a := fun h' => h.2 (le_antisymm h.1 h')

theorem lt_irrefl : ¬ a ⊏ a := fun h => h.2 rfl

/-- `u` is the least upper bound of `S`. -/
def IsLUB (S : α → Prop) (u : α) : Prop := (∀ x, S x → x ⊑ u) ∧ ∀ v, (∀ x, S x → x ⊑ v) → u ⊑ v

/-- `u` is the greatest lower bound of `S`. -/
def IsGLB (S : α → Prop) (u : α) : Prop := (∀ x, S x → u ⊑ x) ∧ ∀ v, (∀ x, S x → v ⊑ x) → v ⊑ u

theorem isLUB_unique {S : α → Prop} (h : IsLUB S a) (h' : IsLUB S b) : a = b :=
  le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

theorem isGLB_unique {S : α → Prop} (h : IsGLB S a) (h' : IsGLB S b) : a = b :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

end Basic

/-- A map that preserves the order. -/
def Monotone {α : Type u} {β : Type v} [Poset α] [Poset β] (f : α → β) : Prop :=
  ∀ a b, a ⊑ b → f a ⊑ f b

/-- A map that reverses the order. -/
def Antitone {α : Type u} {β : Type v} [Poset α] [Poset β] (f : α → β) : Prop :=
  ∀ a b, a ⊑ b → f b ⊑ f a

/-- The image of a subset under a map. -/
def image {α : Type u} {β : Type v} (f : α → β) (S : α → Prop) : β → Prop :=
  fun b => ∃ a, S a ∧ f a = b

/-- A subtype inherits the order. -/
instance {α : Type u} [Poset α] (p : α → Prop) : Poset {x // p x} where
  le a b := a.1 ⊑ b.1
  le_refl a := le_refl a.1
  le_antisymm h h' := Subtype.ext (le_antisymm h h')
  le_trans h h' := le_trans (α := α) h h'

/-- Subsets of a type, ordered by inclusion. -/
instance (α : Type u) : Poset (α → Prop) where
  le s t := ∀ x, s x → t x
  le_refl _ _ h := h
  le_antisymm h h' := funext fun x => propext ⟨h x, h' x⟩
  le_trans h h' x hx := h' x (h x hx)

/-! ## Galois connections -/

/-- A monotone Galois connection: `f a ⊑ b` exactly when `a ⊑ g b`. -/
def GaloisConnection {α : Type u} {β : Type v} [Poset α] [Poset β] (f : α → β) (g : β → α) : Prop :=
  ∀ a b, f a ⊑ b ↔ a ⊑ g b

/-- An antitone Galois connection: `b ⊑ f a` exactly when `a ⊑ g b`. -/
def AntitoneGaloisConnection {α : Type u} {β : Type v} [Poset α] [Poset β]
    (f : α → β) (g : β → α) : Prop :=
  ∀ a b, b ⊑ f a ↔ a ⊑ g b

/-- A closure operator: monotone, above the identity, idempotent. -/
structure IsClosure {α : Type u} [Poset α] (c : α → α) : Prop where
  mono : Monotone c
  le_self : ∀ a, a ⊑ c a
  idem : ∀ a, c (c a) = c a

/-- A kernel operator: monotone, below the identity, idempotent. -/
structure IsKernel {α : Type u} [Poset α] (k : α → α) : Prop where
  mono : Monotone k
  self_le : ∀ a, k a ⊑ a
  idem : ∀ a, k (k a) = k a

namespace GaloisConnection

variable {α : Type u} {β : Type v} [Poset α] [Poset β] {f : α → β} {g : β → α}

theorem le_gf (h : GaloisConnection f g) (a : α) : a ⊑ g (f a) := (h a (f a)).1 (le_refl _)

theorem fg_le (h : GaloisConnection f g) (b : β) : f (g b) ⊑ b := (h (g b) b).2 (le_refl _)

theorem mono_left (h : GaloisConnection f g) : Monotone f :=
  fun a b hab => (h a (f b)).2 (le_trans hab (h.le_gf b))

theorem mono_right (h : GaloisConnection f g) : Monotone g :=
  fun a b hab => (h (g a) b).1 (le_trans (h.fg_le a) hab)

/-- `f ∘ g ∘ f = f`. -/
theorem fgf (h : GaloisConnection f g) (a : α) : f (g (f a)) = f a :=
  le_antisymm (h.fg_le _) (h.mono_left _ _ (h.le_gf a))

/-- `g ∘ f ∘ g = g`. -/
theorem gfg (h : GaloisConnection f g) (b : β) : g (f (g b)) = g b :=
  le_antisymm (h.mono_right _ _ (h.fg_le b)) (h.le_gf _)

/-- `g ∘ f` is a closure operator. -/
theorem closure (h : GaloisConnection f g) : IsClosure fun a => g (f a) :=
  ⟨fun a b hab => h.mono_right _ _ (h.mono_left a b hab), h.le_gf, fun a => congrArg g (h.fgf a)⟩

/-- `f ∘ g` is a kernel operator. -/
theorem kernel (h : GaloisConnection f g) : IsKernel fun b => f (g b) :=
  ⟨fun a b hab => h.mono_left _ _ (h.mono_right a b hab), h.fg_le, fun b => congrArg f (h.gfg b)⟩

/-- A left adjoint preserves every join that exists. -/
theorem isLUB_image (h : GaloisConnection f g) {S : α → Prop} {s : α} (hs : IsLUB S s) :
    IsLUB (image f S) (f s) := by
  refine ⟨?_, fun v hv => (h _ _).2 (hs.2 _ fun x hx => (h _ _).1 (hv _ ⟨x, hx, rfl⟩))⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h.mono_left _ _ (hs.1 x hx)

/-- A right adjoint preserves every meet that exists. -/
theorem isGLB_image (h : GaloisConnection f g) {S : β → Prop} {s : β} (hs : IsGLB S s) :
    IsGLB (image g S) (g s) := by
  refine ⟨?_, fun v hv => (h _ _).1 (hs.2 _ fun x hx => (h _ _).2 (hv _ ⟨x, hx, rfl⟩))⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h.mono_right _ _ (hs.1 x hx)

/-- The right adjoint is determined by the left one. -/
theorem right_unique {g₂ : β → α} (h : GaloisConnection f g) (h' : GaloisConnection f g₂) : g = g₂ :=
  funext fun b => le_antisymm ((h' _ _).1 (h.fg_le b)) ((h _ _).1 (h'.fg_le b))

/-- The adjunction law is equivalent to monotonicity with unit and counit. -/
theorem iff_unit_counit : GaloisConnection f g ↔
    Monotone f ∧ Monotone g ∧ (∀ a, a ⊑ g (f a)) ∧ ∀ b, f (g b) ⊑ b :=
  ⟨fun h => ⟨h.mono_left, h.mono_right, h.le_gf, h.fg_le⟩, fun ⟨hf, hg, hu, hc⟩ a b =>
    ⟨fun h => le_trans (hu a) (hg _ _ h), fun h => le_trans (hf _ _ h) (hc b)⟩⟩

/-- `f` and `g` restrict to mutually inverse maps between fixed points of `g ∘ f` and `f ∘ g`. -/
theorem fixed_correspondence (h : GaloisConnection f g) :
    (∀ a, g (f a) = a → f (g (f a)) = f a ∧ g (f a) = a) ∧
      (∀ b, f (g b) = b → g (f (g b)) = g b ∧ f (g b) = b) :=
  ⟨fun a ha => ⟨h.fgf a, ha⟩, fun b hb => ⟨h.gfg b, hb⟩⟩

end GaloisConnection

namespace AntitoneGaloisConnection

variable {α : Type u} {β : Type v} [Poset α] [Poset β] {f : α → β} {g : β → α}

theorem symm (h : AntitoneGaloisConnection f g) : AntitoneGaloisConnection g f :=
  fun b a => (h a b).symm

theorem le_gf (h : AntitoneGaloisConnection f g) (a : α) : a ⊑ g (f a) := (h a (f a)).1 (le_refl _)

theorem le_fg (h : AntitoneGaloisConnection f g) (b : β) : b ⊑ f (g b) := h.symm.le_gf b

theorem anti_left (h : AntitoneGaloisConnection f g) : Antitone f :=
  fun a b hab => (h a (f b)).2 (le_trans hab (h.le_gf b))

theorem anti_right (h : AntitoneGaloisConnection f g) : Antitone g := h.symm.anti_left

theorem fgf (h : AntitoneGaloisConnection f g) (a : α) : f (g (f a)) = f a :=
  le_antisymm (h.anti_left _ _ (h.le_gf a)) (h.le_fg _)

theorem gfg (h : AntitoneGaloisConnection f g) (b : β) : g (f (g b)) = g b := h.symm.fgf b

/-- In the antitone case both composites are closure operators. -/
theorem closure (h : AntitoneGaloisConnection f g) :
    (IsClosure fun a => g (f a)) ∧ IsClosure fun b => f (g b) :=
  ⟨⟨fun a b hab => h.anti_right _ _ (h.anti_left a b hab), h.le_gf, fun a => congrArg g (h.fgf a)⟩,
   ⟨fun a b hab => h.anti_left _ _ (h.anti_right a b hab), h.le_fg, fun b => congrArg f (h.gfg b)⟩⟩

/-- Both maps of an antitone connection turn joins into meets. -/
theorem isGLB_image (h : AntitoneGaloisConnection f g) {S : α → Prop} {s : α} (hs : IsLUB S s) :
    IsGLB (image f S) (f s) := by
  refine ⟨?_, fun v hv => (h _ _).2 (hs.2 _ fun x hx => (h _ _).1 (hv _ ⟨x, hx, rfl⟩))⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h.anti_left _ _ (hs.1 x hx)

end AntitoneGaloisConnection

/-- The polarity of a relation is an antitone Galois connection between subsets. -/
theorem polarity {α : Type u} {β : Type v} (R : α → β → Prop) :
    AntitoneGaloisConnection (fun (s : α → Prop) (b : β) => ∀ a, s a → R a b)
      fun (t : β → Prop) (a : α) => ∀ b, t b → R a b :=
  fun _ _ => ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

/-- Every closure operator arises from a Galois connection onto its closed elements. -/
theorem IsClosure.galois {α : Type u} [Poset α] {c : α → α} (h : IsClosure c) :
    GaloisConnection (fun a => (⟨c a, h.idem a⟩ : {x // c x = x})) Subtype.val :=
  fun a b => ⟨fun hab => le_trans (h.le_self a) hab, fun hab => by
    have := h.mono _ _ hab
    rwa [b.2] at this⟩

/-! ## Complete lattices -/

/-- A complete lattice: every subset has a join and a meet. -/
class CompleteLattice (α : Type u) extends Poset α where
  /-- The join of a subset. -/
  sSup : (α → Prop) → α
  /-- The meet of a subset. -/
  sInf : (α → Prop) → α
  isLUB_sSup : ∀ S, IsLUB S (sSup S)
  isGLB_sInf : ∀ S, IsGLB S (sInf S)

open CompleteLattice

/-- A poset in which every subset has a meet is a complete lattice. -/
@[instance_reducible] noncomputable def completeOfInf {α : Type u} [Poset α] (h : ∀ S : α → Prop, ∃ a, IsGLB S a) :
    CompleteLattice α where
  sInf S := (h S).choose
  isGLB_sInf S := (h S).choose_spec
  sSup S := (h fun u => ∀ x, S x → x ⊑ u).choose
  isLUB_sSup S := by
    have := (h fun u => ∀ x, S x → x ⊑ u).choose_spec
    exact ⟨fun x hx => this.2 x fun u hu => hu x hx, fun v hv => this.1 v hv⟩

/-- Subsets of a type form a complete lattice under union and intersection. -/
instance powersetComplete (α : Type u) : CompleteLattice (α → Prop) where
  sSup S := fun x => ∃ s, S s ∧ s x
  sInf S := fun x => ∀ s, S s → s x
  isLUB_sSup _ := ⟨fun s hs _ hx => ⟨s, hs, hx⟩, fun _ hv x ⟨s, hs, hx⟩ => hv s hs x hx⟩
  isGLB_sInf _ := ⟨fun s hs _ hx => hx s hs, fun _ hv x hx s hs => hv s hs x hx⟩

section Adjoint
variable {α : Type u} {β : Type v} [CompleteLattice α] [CompleteLattice β]

/-- A left adjoint between complete lattices preserves all joins. -/
theorem GaloisConnection.map_sSup {f : α → β} {g : β → α} (h : GaloisConnection f g)
    (S : α → Prop) : f (sSup S) = sSup (image f S) :=
  isLUB_unique (h.isLUB_image (isLUB_sSup S)) (isLUB_sSup _)

/-- A right adjoint between complete lattices preserves all meets. -/
theorem GaloisConnection.map_sInf {f : α → β} {g : β → α} (h : GaloisConnection f g)
    (S : β → Prop) : g (sInf S) = sInf (image g S) :=
  isGLB_unique (h.isGLB_image (isGLB_sInf S)) (isGLB_sInf _)

/-- Between complete lattices, a map preserves all joins exactly when it is a left adjoint. -/
theorem left_adjoint_iff (f : α → β) :
    (∃ g, GaloisConnection f g) ↔ ∀ S, f (sSup S) = sSup (image f S) := by
  refine ⟨fun ⟨g, h⟩ S => h.map_sSup S, fun h => ⟨fun b => sSup fun a => f a ⊑ b, fun a b => ?_⟩⟩
  have mono : Monotone f := by
    intro x y hxy
    have e : sSup (fun z => z = x ∨ z = y) = y :=
      le_antisymm ((isLUB_sSup _).2 _ fun z hz => hz.elim (· ▸ hxy) (· ▸ le_refl _))
        ((isLUB_sSup _).1 _ (.inr rfl))
    have h2 := (isLUB_sSup (image f fun z => z = x ∨ z = y)).1 (f x) ⟨x, .inl rfl, rfl⟩
    rwa [← h, e] at h2
  refine ⟨fun hab => (isLUB_sSup fun a => f a ⊑ b).1 a hab, fun hab => le_trans (mono _ _ hab) ?_⟩
  show f (sSup fun a => f a ⊑ b) ⊑ b
  rw [h]
  refine (isLUB_sSup _).2 _ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

end Adjoint

/-! ## The Knaster-Tarski theorem -/

section KnasterTarski
variable {α : Type u} [CompleteLattice α]

/-- The least fixed point, `inf {x | F x ⊑ x}`. -/
def lfp (F : α → α) : α := sInf fun x => F x ⊑ x

/-- The greatest fixed point, `sup {x | x ⊑ F x}`. -/
def gfp (F : α → α) : α := sSup fun x => x ⊑ F x

/-- The meet of all pre-fixed points above a set `S` of fixed points. -/
def fixSup (F : α → α) (S : α → Prop) : α := sInf fun x => F x ⊑ x ∧ ∀ s, S s → s ⊑ x

/-- The join of all post-fixed points below a set `S` of fixed points. -/
def fixInf (F : α → α) (S : α → Prop) : α := sSup fun x => x ⊑ F x ∧ ∀ s, S s → x ⊑ s

variable {F : α → α}

theorem fixSup_fixed (hF : Monotone F) {S : α → Prop} (hS : ∀ s, S s → F s = s) :
    F (fixSup F S) = fixSup F S := by
  have glb := isGLB_sInf fun x => F x ⊑ x ∧ ∀ s, S s → s ⊑ x
  have h1 : F (fixSup F S) ⊑ fixSup F S :=
    glb.2 _ fun x hx => le_trans (hF _ _ (glb.1 x hx)) hx.1
  refine le_antisymm h1 (glb.1 _ ⟨hF _ _ h1, fun s hs => ?_⟩)
  have : s ⊑ fixSup F S := glb.2 _ fun x hx => hx.2 s hs
  exact hS s hs ▸ hF _ _ this

theorem fixInf_fixed (hF : Monotone F) {S : α → Prop} (hS : ∀ s, S s → F s = s) :
    F (fixInf F S) = fixInf F S := by
  have lub := isLUB_sSup fun x => x ⊑ F x ∧ ∀ s, S s → x ⊑ s
  have h1 : fixInf F S ⊑ F (fixInf F S) :=
    lub.2 _ fun x hx => le_trans hx.1 (hF _ _ (lub.1 x hx))
  refine le_antisymm (lub.1 _ ⟨hF _ _ h1, fun s hs => ?_⟩) h1
  have : fixInf F S ⊑ s := lub.2 _ fun x hx => hx.2 s hs
  exact hS s hs ▸ hF _ _ this

/-- The subset of the ambient lattice behind a set of fixed points. -/
def underlying {p : α → Prop} (S : {x // p x} → Prop) : α → Prop := image Subtype.val S

omit [CompleteLattice α] in
theorem underlying_fixed (S : {x // F x = x} → Prop) : ∀ s, underlying S s → F s = s := by
  rintro _ ⟨s, _, rfl⟩
  exact s.2

/-- **Knaster-Tarski.** The fixed points of a monotone map on a complete lattice form a complete
lattice, with the explicit joins `fixSup` and meets `fixInf`. -/
@[instance_reducible] def fixLattice (hF : Monotone F) : CompleteLattice {x // F x = x} where
  sSup S := ⟨fixSup F (underlying S), fixSup_fixed hF (underlying_fixed S)⟩
  sInf S := ⟨fixInf F (underlying S), fixInf_fixed hF (underlying_fixed S)⟩
  isLUB_sSup S :=
    ⟨fun s hs => (isGLB_sInf fun x => F x ⊑ x ∧ ∀ s, underlying S s → s ⊑ x).2 _
        fun _ hx => hx.2 s.1 ⟨s, hs, rfl⟩,
      fun v hv => (isGLB_sInf fun x => F x ⊑ x ∧ ∀ s, underlying S s → s ⊑ x).1 v.1
        ⟨le_of_eq v.2, by rintro _ ⟨s, hs, rfl⟩; exact hv s hs⟩⟩
  isGLB_sInf S :=
    ⟨fun s hs => (isLUB_sSup fun x => x ⊑ F x ∧ ∀ s, underlying S s → x ⊑ s).2 _
        fun _ hx => hx.2 s.1 ⟨s, hs, rfl⟩,
      fun v hv => (isLUB_sSup fun x => x ⊑ F x ∧ ∀ s, underlying S s → x ⊑ s).1 v.1
        ⟨le_of_eq v.2.symm, by rintro _ ⟨s, hs, rfl⟩; exact hv s hs⟩⟩

/-- `lfp F` is a fixed point and lies below every pre-fixed point. -/
theorem lfp_spec (hF : Monotone F) : F (lfp F) = lfp F ∧ ∀ x, F x ⊑ x → lfp F ⊑ x := by
  have e : lfp F = fixSup F fun _ => False := by
    simp only [lfp, fixSup, false_implies, implies_true, and_true]
  exact ⟨e ▸ fixSup_fixed hF fun _ h => h.elim, (isGLB_sInf fun x => F x ⊑ x).1⟩

/-- `gfp F` is a fixed point and lies above every post-fixed point. -/
theorem gfp_spec (hF : Monotone F) : F (gfp F) = gfp F ∧ ∀ x, x ⊑ F x → x ⊑ gfp F := by
  have e : gfp F = fixInf F fun _ => False := by
    simp only [gfp, fixInf, false_implies, implies_true, and_true]
  exact ⟨e ▸ fixInf_fixed hF fun _ h => h.elim, (isLUB_sSup fun x => x ⊑ F x).1⟩

/-- The three parts of the theorem in one statement. -/
theorem knaster_tarski (hF : Monotone F) :
    (∃ x, F x = x) ∧
    (F (lfp F) = lfp F ∧ ∀ x, F x = x → lfp F ⊑ x) ∧
    (F (gfp F) = gfp F ∧ ∀ x, F x = x → x ⊑ gfp F) ∧
    ∀ S : {x // F x = x} → Prop, (∃ a, IsLUB S a) ∧ ∃ a, IsGLB S a :=
  ⟨⟨_, (lfp_spec hF).1⟩, ⟨(lfp_spec hF).1, fun x h => (lfp_spec hF).2 x (le_of_eq h)⟩,
    ⟨(gfp_spec hF).1, fun x h => (gfp_spec hF).2 x (le_of_eq h.symm)⟩, fun S =>
    ⟨⟨_, (fixLattice hF).isLUB_sSup S⟩, _, (fixLattice hF).isGLB_sInf S⟩⟩

end KnasterTarski

/-- A map on subsets that fixes sets with at most one element and fills up all others. -/
def fillUp (s : Fin 3 → Prop) : Fin 3 → Prop := fun x => s x ∨ ∃ a b, a ≠ b ∧ s a ∧ s b

/-- The join inside the fixed-point lattice can differ from the ambient join: two fixed points of
the monotone map `fillUp` have an ambient join that is not fixed. -/
theorem fix_join_not_ambient : Monotone fillUp ∧
    fillUp (fun x => x = 0) = (fun x => x = 0) ∧ fillUp (fun x => x = 1) = (fun x => x = 1) ∧
    fillUp (fun x => x = 0 ∨ x = 1) ≠ fun x => x = 0 ∨ x = 1 := by
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · rintro s t h x (hx | ⟨a, b, hab, ha, hb⟩)
    · exact .inl (h x hx)
    · exact .inr ⟨a, b, hab, h a ha, h b hb⟩
  · exact funext fun x => propext ⟨fun h => h.elim id fun ⟨a, b, hab, ha, hb⟩ =>
      absurd (ha.trans hb.symm) hab, .inl⟩
  · exact funext fun x => propext ⟨fun h => h.elim id fun ⟨a, b, hab, ha, hb⟩ =>
      absurd (ha.trans hb.symm) hab, .inl⟩
  · have := (congrFun h 2).mp (.inr ⟨0, 1, by decide, .inl rfl, .inr rfl⟩)
    exact absurd this (by decide)

/-! ## Iteration on finite posets -/

/-- The `n`-th iterate of a map. -/
def iter {α : Type u} (F : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => F (iter F n x)

theorem iter_stable {α : Type u} {F : α → α} {x : α} {i : Nat} (h : F (iter F i x) = iter F i x) :
    ∀ n, i ≤ n → iter F n x = iter F i x := by
  intro n hn
  induction n with
  | zero => rw [Nat.le_zero.1 hn]
  | succ n ih =>
    by_cases e : i = n + 1
    · rw [e]
    · rw [iter, ih (by omega), h]

section Kleene
variable {α : Type u} [Poset α] {F : α → α} {x : α}

theorem iter_step (hF : Monotone F) (hx : x ⊑ F x) : ∀ n, iter F n x ⊑ iter F (n + 1) x
  | 0 => hx
  | n + 1 => hF _ _ (iter_step hF hx n)

theorem iter_mono (hF : Monotone F) (hx : x ⊑ F x) {m n : Nat} (h : m ≤ n) :
    iter F m x ⊑ iter F n x := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]; exact le_refl _
  | succ n ih =>
    by_cases e : m = n + 1
    · rw [e]; exact le_refl _
    · exact le_trans (ih (by omega)) (iter_step hF hx n)

/-- An iterate that starts below its image is constant after `size α - 1` steps. -/
theorem iter_fixed [Fintype α] (hF : Monotone F) (hx : x ⊑ F x) :
    F (iter F (size α - 1) x) = iter F (size α - 1) x := by
  apply Classical.byContradiction
  intro hne
  have hstep : ∀ i, i < size α → iter F (i + 1) x ≠ iter F i x := by
    intro i hi e
    have h1 := iter_stable e (size α - 1) (by omega)
    exact hne (by rw [h1]; exact e)
  have hinj : ∀ i j, i < j → j ≤ size α → iter F i x ≠ iter F j x := by
    intro i j hij hj e
    refine hstep i (by omega) (le_antisymm ?_ (iter_step hF hx i))
    exact e ▸ iter_mono hF hx hij
  have hn : ((List.range (size α + 1)).map fun i => iter F i x).Nodup := by
    refine nodup_map_of_inj List.nodup_range fun i j hi hj e => ?_
    rw [List.mem_range] at hi hj
    apply Classical.byContradiction
    intro hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hinj i j h (by omega) e
    · exact hinj j i h (by omega) e.symm
  have := length_le_card (s := fun _ : α => True) hn fun _ _ => trivial
  rw [List.length_map, List.length_range, card_univ] at this
  omega

/-- **Finite Kleene iteration.** On a poset with `n` elements and a least element, iterating a
monotone map from the least element reaches the least fixed point after at most `n - 1` steps. -/
theorem kleene_finite [Fintype α] (hF : Monotone F) {bot : α} (hb : ∀ a, bot ⊑ a) (n : Nat)
    (hn : size α - 1 ≤ n) :
    F (iter F n bot) = iter F n bot ∧ ∀ y, F y ⊑ y → iter F n bot ⊑ y := by
  have hfix := iter_fixed hF (hb (F bot))
  refine ⟨by rw [iter_stable hfix n hn]; exact hfix, fun y hy => ?_⟩
  clear hn hfix
  induction n with
  | zero => exact hb y
  | succ n ih => exact le_trans (hF _ _ ih) hy

/-- On a finite complete lattice the iteration computes `lfp F`. -/
theorem iter_eq_lfp {β : Type u} [CompleteLattice β] [Fintype β] {G : β → β} (hG : Monotone G) :
    iter G (size β) (sSup fun _ => False) = lfp G := by
  have h := kleene_finite hG (bot := sSup fun _ => False)
    (fun a => (isLUB_sSup _).2 a fun _ h => h.elim) (size β) (by omega)
  exact le_antisymm (h.2 _ (le_of_eq (lfp_spec hG).1)) ((lfp_spec hG).2 _ (le_of_eq h.1))

end Kleene

/-- The usual order on `Fin n`. -/
@[instance_reducible] def finPoset (n : Nat) : Poset (Fin n) where
  le a b := a.1 ≤ b.1
  le_refl _ := Nat.le_refl _
  le_antisymm h h' := Fin.ext (Nat.le_antisymm h h')
  le_trans h h' := Nat.le_trans h h'

/-- The successor on `Fin (n + 1)`, stopping at the top. -/
def capSucc (n : Nat) (a : Fin (n + 1)) : Fin (n + 1) := ⟨min (a.1 + 1) n, by omega⟩

/-- The bound `n - 1` is attained: on the chain with `n + 1` elements the capped successor needs
exactly `n` steps. -/
theorem kleene_sharp (n : Nat) :
    letI := finPoset (n + 1)
    Monotone (capSucc n) ∧ ∀ k, capSucc n (iter (capSucc n) k 0) = iter (capSucc n) k 0 ↔ n ≤ k := by
  letI := finPoset (n + 1)
  refine ⟨fun a b (h : a.1 ≤ b.1) => show min (a.1 + 1) n ≤ min (b.1 + 1) n by omega, fun k => ?_⟩
  have hv : ∀ k, (iter (capSucc n) k 0).1 = min k n := by
    intro k
    induction k with
    | zero => simp [iter]
    | succ k ih => simp only [iter, capSucc, ih]; omega
  rw [Fin.ext_iff]
  simp only [capSucc, hv]
  omega

/-- The two-element chain. -/
@[instance_reducible] def boolPoset : Poset Bool where
  le a b := a = true → b = true
  le_refl _ h := h
  le_antisymm {a b} h h' := by cases a <;> cases b <;> simp_all
  le_trans h h' x := h' (h x)

/-- Monotonicity cannot be dropped: negation on the two-element lattice has no fixed point. -/
theorem not_monotone_no_fixed_point :
    letI := boolPoset
    ¬ Monotone Bool.not ∧ ∀ b : Bool, Bool.not b ≠ b := by
  letI := boolPoset
  exact ⟨fun h => absurd (h false true (fun _ => rfl) rfl) (by decide), by decide⟩

/-- Completeness cannot be dropped: the successor on the natural numbers is monotone and has no
fixed point. -/
theorem not_complete_no_fixed_point : (∀ a b : Nat, a ≤ b → a + 1 ≤ b + 1) ∧ ∀ a : Nat, a + 1 ≠ a :=
  ⟨fun _ _ => Nat.succ_le_succ, fun _ => Nat.succ_ne_self _⟩

end OrderLatticeCombinatorics
