import Literature.Relations
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

def Allows (X R A F : Z) := ∀ x ∈ A, ∃ y ∈ X, pair x y ∈ F ∧ pair x y ∈ R
def decisions (C X R O : Z) := C.sep fun A =>
  (∃ F ∈ O, Allows X R A F) ∨ ∀ x ∈ A, ¬∃ y ∈ X, pair x y ∈ R

theorem decisions_mem (m : ModelsZF D) (c : C ∈ D) (x : X ∈ D) (a : R ∈ D) (o : O ∈ D) :
    decisions C X R O ∈ powers D C := by
  refine mem_powers.mpr ⟨Rel.sep m c ?_,sep_subset⟩
  unfold Allows
  model

theorem decisions_in (h : Hull H Y) (c : C ∈ H) (x : X ∈ H) (a : R ∈ H) (o : O ∈ H)
    (s : decisions C X R O ∈ Y) : decisions C X R O ∈ H := by
  have p : Expressible (fun W (v : Option (Fin 4) → Z) =>
    ∀ A ∈ W, A ∈ v none ↔ A ∈ v (some 0) ∧
      ((∃ F ∈ v (some 1), Allows (v (some 2)) (v (some 3)) A F) ∨
        ∀ x ∈ A, ¬∃ y ∈ v (some 2), pair x y ∈ v (some 3))) := by unfold Allows; firstOrder
  apply h.unique p ![C,O,X,R] (by intro j; fin_cases j; exact c; exact o; exact x; exact a) s
  intro B b
  constructor
  · intro t
    ext A
    exact ⟨fun z => mem_sep.mpr ((t A (h.trans _ b z)).mp z),
      fun z => (t A (h.trans _ s z)).mpr (mem_sep.mp z)⟩
  rintro rfl A _
  change A ∈ decisions C X R O ↔ _
  rw [decisions,mem_sep]
  rfl

theorem decision_dense (m : ModelsZF D) (u : IsMeasure D I U) (d : P ∈ D)
    (f : IsFunc (Cantor D) I P) (w : Uniform D U P) (c : Collect D U P)
    (o : X ∈ D) (h : R ∈ D) :
    decisions (pos D U P) X R (maps D (Cantor D) X) ∈ dense D (pos D U P) := by
  have r := cantor_mem m
  refine mem_sep.mpr ⟨decisions_mem m (pos_old m u.internal d) o h (maps_old m r o),?_⟩
  intro B y
  let A := B.sep fun x => ∃ z ∈ X, pair x z ∈ R
  have k := mem_powers.mp (mem_sep.mp y).1
  have old : A ∈ D := Rel.sep m k.1 (by model)
  have op : A ∈ powers D (Cantor D) :=
    mem_powers.mpr ⟨old,fun _ t => k.2 (mem_sep.mp t).1⟩
  by_cases z : im A (ev P) ∈ U
  · obtain ⟨C,p,l,F,v,t⟩ := select_partial m w c (mem_sep.mpr ⟨op,z⟩)
      (p := fun x b => b ∈ X ∧ pair x b ∈ R) (by unfold Pred₂; model) (by
        intro x a
        obtain ⟨_,e,j⟩ := (mem_sep.mp a).2
        exact ⟨_,m.trans _ o e,e,j⟩)
    obtain ⟨_,j⟩ := u.nonempty z
    obtain ⟨_,g,_⟩ := im_iff.mp j
    obtain ⟨b,bb,_⟩ := (mem_sep.mp g).2
    have q : Fn D (fun x => if ev F x ∈ X then ev F x else b) := by
      have eb := m.trans _ o bb
      uniform
    have a : ∀ x ∈ Cantor D, (if ev F x ∈ X then ev F x else b) ∈ X := by
      intro x _
      split <;> assumption
    refine ⟨C,mem_sep.mpr ⟨p,.inl ⟨_,maps_iff.mpr ⟨graph_mem (q := fun x => if ev F x ∈ X then ev F x else b) m r q,graph_fn a⟩,?_⟩⟩,
      p,fun _ j => (mem_sep.mp (l j)).1⟩
    intro x e
    exact ⟨_,(t _ e).1,pair_graphOn.mpr ⟨(mem_powers.mp op).2 (l e),(ite_eq_left (t _ e).1).symm⟩,(t _ e).2⟩
  have a : im A (ev P) ∈ powers D I := by
    refine mem_powers.mpr ⟨im_mem m old (by model),?_⟩
    intro i j
    obtain ⟨_,t,rfl⟩ := im_iff.mp j
    exact value f ((mem_powers.mp op).2 t)
  obtain ⟨C,p,s,t⟩ := Pullback.refine m u d y ((u.decides _ a).resolve_left z)
  exact ⟨_,mem_sep.mpr ⟨p,.inr fun x j e => (mem_sdiff.mp (t _ j)).2
    (im_iff.mpr ⟨x,mem_sep.mpr ⟨s j,e⟩,rfl⟩)⟩,p,fun _ i => s i⟩

end Fusion

end
end UniversalDet.Literature
