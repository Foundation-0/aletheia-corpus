import Goldberg.Project

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

def On (D : Z) (A p : Z → Prop) := Positive D fun x => A x ∧ p x
def DecideOn (D : Z) (A p : Z → Prop) := On D A p ∧ On D A fun x => ¬ p x

def ContinuousAt (D : Z) (A : Z → Prop) (f : Z → Z) :=
  Fn D f ∧ (∀ x ∈ Cantor D, A x → f x ∈ Cantor D) ∧
  ∀ {x : Z} {s : ℕ → Z}, x ∈ Cantor D → A x → RealLim s x →
    Soon (fun i => s i ∈ Cantor D ∧ A (s i)) → RealLim (fun i => f (s i)) (f x)

theorem Project.restrict (m : ModelsZF D) (a : Positive D A₀) (h : Project D p₂)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) :
    On D A₀ fun x => p₂ (f x) (g x) := by
  obtain ⟨K,d,⟨T,c,l⟩,⟨U,w,r⟩⟩ := common_labels m a h
  let b := fun x y t => SuslinSelect.At T x y (SuslinSelect.fst D t) ∧ SuslinSelect.At U (f x) (g x) (SuslinSelect.snd D t)
  have ex : Explicit D b := by
    have t := c.old
    have z := w.old
    have i := table_mem m
    have j := m.omega_mem
    have k := natZ_mem m 0
    have n := natZ_mem m 1
    have a' := u.1
    have b' := v.1
    unfold Explicit Pred b SuslinSelect.At SuslinSelect.fst SuslinSelect.snd extract num left right
    model
  have st : Stable D K b := by
    intro x y t s q z i j k X Y Z E
    have o := c.stable i j (d.one k) X Y (Z.one m) (E.map fun _ e =>
      ⟨e.1,e.2.1,d.one e.2.2.1,e.2.2.2.1⟩)
    have ax := (l _ i _ j).mpr ⟨_,d.one k,o⟩
    have ps : Soon (fun n => s n ∈ Cantor D ∧ A₀ (s n)) :=
      E.map fun _ e => ⟨e.1,(l _ e.1 _ e.2.1).mpr ⟨_,d.one e.2.2.1,e.2.2.2.1⟩⟩
    exact ⟨o,w.stable (u.2.1 _ i ax) (v.2.1 _ i ax) (d.two k)
      (u.2.2 i ax X ps) (v.2.2 i ax X ps) (Z.two m) ((ps.both E).map fun _ e =>
        ⟨u.2.1 _ e.1.1 e.1.2,v.2.1 _ e.1.1 e.1.2,d.two e.2.2.2.1,e.2.2.2.2.2⟩)⟩
  refine ⟨K,represented d ex st ?_⟩
  intro x i y j
  constructor
  · rintro ⟨e,z⟩
    obtain ⟨_,o,o'⟩ := (l _ i _ j).mp e
    obtain ⟨_,k,k'⟩ := (r _ (u.2.1 _ i e) _ (v.2.1 _ i e)).mp z
    obtain ⟨_,a',b',c'⟩ := bundled m d.label o k
    exact ⟨_,a',by unfold b; rw [b',c']; exact ⟨o',k'⟩⟩
  rintro ⟨_,q,e,z⟩
  have e' := (l _ i _ j).mpr ⟨_,d.one q,e⟩
  exact ⟨e',(r _ (u.2.1 _ i e') _ (v.2.1 _ i e')).mpr ⟨_,d.two q,z⟩⟩

theorem identity_real (D : Z) (A : Z → Prop) : ContinuousAt D A (fun x => x) :=
  ⟨by model,fun _ j _ => j,fun _ _ h _ => h⟩

theorem Positive.and (m : ModelsZF D) (a : Positive D p₀) (b : Positive D q₀) :
    Positive D fun x => p₀ x ∧ q₀ x :=
  Project.restrict m a b (identity_real _ _) (identity_real _ _)

theorem On.iff (a : On D A₀ p₀) (h : ∀ x ∈ Cantor D, A₀ x → (p₀ x ↔ q₀ x)) :
    On D A₀ q₀ := Positive.iff a (fun _ j => and_congr_right (h _ j))

theorem On.and (m : ModelsZF D) (a : On D A₀ p₀) (b : On D A₀ q₀) :
    On D A₀ fun x => p₀ x ∧ q₀ x :=
  Positive.iff (Positive.and m a b) (by intro x _; tauto)

theorem On.or (m : ModelsZF D) (a : On D A₀ p₀) (b : On D A₀ q₀) :
    On D A₀ fun x => p₀ x ∨ q₀ x :=
  Positive.iff (Positive.or m a b) (by intro x _; tauto)

end
end VerificationMaster.Goldberg
