import UniversalDet.DefDerivation

/-! Eight elementary operations. Assignment tables contain exactly the
maps belonging to W. At a binder the new variable occupies the last slot. -/
namespace UniversalDet.OrdinalDefinition
noncomputable section
open ZFSet Limit.Hierarchy
variable {W x a b c d : Z} {F G : Operation}

def only (F : Operation) : Operation := fun W a b c d y =>
  F W a b c d y ∧ ∀ z ∈ W, F W a b c d z → z = y

def either (F G : Operation) : Operation := fun W a b c d y =>
  F W a b c d y ∨ G W a b c d y

theorem only_code (f : Code F) : Code (only F) := by
  intro ι i j k l r
  unfold only
  apply Expressible.conj
  · apply f
  apply Expressible.univ
  apply Expressible.impl
  · apply f
  firstOrder

theorem either_code (f : Code F) (g : Code G) : Code (either F G) :=
  fun i j k l r => Expressible.disj (f i j k l r) (g i j k l r)

theorem only_sound (f : Code F) : Preserves (only F) := by
  intro M a b c d y m ha hb hc hd hy h
  exact apply_four m f ha hb hc hd hy fun z hz =>
    ⟨h.2 z hz,fun e => e.symm ▸ h.1⟩

theorem either_sound (f : Preserves F) (g : Preserves G) : Preserves (either F G) :=
  fun m ha hb hc hd hy h => h.elim (f m ha hb hc hd hy) (g m ha hb hc hd hy)

def Table (W n X A : Z) (R : Z → Prop) := ∀ p ∈ W, p ∈ A ↔ IsFunc n X p ∧ R p

def Match (X i j p : Z) (R : Z → Z → Prop) :=
  ∃ u ∈ X, ∃ v ∈ X, pair i u ∈ p ∧ pair j v ∈ p ∧ R u v

def rankOp : Operation := fun W i _ _ _ x => Value W i x
def addOp : Operation := fun W i y t _ x => ∀ z ∈ W, z ∈ x ↔ z = pair i y ∨ z ∈ t
def eqOp : Operation := fun W n X i j A => Table W n X A (fun p => Match X i j p Eq)
def memOp : Operation := fun W n X i j A => Table W n X A (fun p => Match X i j p (· ∈ ·))
def negOp : Operation := fun W n X B _ A => Table W n X A (fun p => p ∉ B)
def bothOp : Operation := fun W n X B C A => Table W n X A (fun p => p ∈ B ∧ p ∈ C)
def someOp : Operation := fun W n X B _ A =>
  Table W n X A (fun p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q)
def readOp : Operation := fun _ B t i _ x =>
  ∃ p ∈ B, (∀ z ∈ t, z ∈ p) ∧ pair i x ∈ p

theorem code_rank : Code rankOp := fun i _ _ _ x => code_value i x
theorem code_add : Code addOp := by intro ι i j k l r; unfold addOp; firstOrder
theorem code_eq : Code eqOp := by intro ι i j k l r; unfold eqOp Table Match; firstOrder
theorem code_mem : Code memOp := by intro ι i j k l r; unfold memOp Table Match; firstOrder
theorem code_neg : Code negOp := by intro ι i j k l r; unfold negOp Table; firstOrder
theorem code_both : Code bothOp := by intro ι i j k l r; unfold bothOp Table; firstOrder
theorem code_some : Code someOp := by intro ι i j k l r; unfold someOp Table; firstOrder
theorem code_read : Code readOp := by intro ι i j k l r; unfold readOp; firstOrder

def rules : Operation :=
  either (either (either (only rankOp) (only addOp)) (either (only eqOp) (only memOp)))
    (either (either (only negOp) (only bothOp)) (either (only someOp) (only readOp)))

theorem rules_code : Code rules :=
  either_code (either_code (either_code (only_code code_rank) (only_code code_add))
    (either_code (only_code code_eq) (only_code code_mem)))
    (either_code (either_code (only_code code_neg) (only_code code_both))
      (either_code (only_code code_some) (only_code code_read)))

theorem rules_sound : Preserves rules :=
  either_sound (either_sound (either_sound (only_sound code_rank) (only_sound code_add))
    (either_sound (only_sound code_eq) (only_sound code_mem)))
    (either_sound (either_sound (only_sound code_neg) (only_sound code_both))
      (either_sound (only_sound code_some) (only_sound code_read)))

abbrev Generated := Term rules
theorem generated_code {ι : Type} (x : ι) :
    Expressible (fun W v => Generated W (v x)) := term_code rules_code x

theorem sound (m : ModelsZF W) (t : Generated W x) : OD W x := t.sound m rules_sound

end
end UniversalDet.OrdinalDefinition
