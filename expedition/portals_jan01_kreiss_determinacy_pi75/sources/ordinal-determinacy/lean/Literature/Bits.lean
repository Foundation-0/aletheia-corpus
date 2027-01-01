import Literature.Thread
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

def bits (C i : Z) := C.sep fun A => (∀ x ∈ A, i ∈ x) ∨ ∀ x ∈ A, i ∉ x

theorem bits_old (m : ModelsZF D) (c : C ∈ D) (i' : i ∈ D) : bits C i ∈ powers D C :=
  mem_powers.mpr ⟨Rel.sep m c (by model),sep_subset⟩

theorem bits_in (h : Hull H Y) (c : C ∈ H) (a : i ∈ H) (s : bits C i ∈ Y) :
    bits C i ∈ H := by
  have p : Expressible (fun W (v : Option (Fin 2) → Z) =>
    ∀ A ∈ W, A ∈ v none ↔ A ∈ v (some 0) ∧
      ((∀ x ∈ A, v (some 1) ∈ x) ∨ ∀ x ∈ A, v (some 1) ∉ x)) := by firstOrder
  apply h.unique p ![C,i] (by intro j; fin_cases j; exact c; exact a) s
  intro B b
  constructor
  · intro r
    ext A
    exact ⟨fun t => mem_sep.mpr ((r A (h.trans _ b t)).mp t),
      fun t => (r A (h.trans _ s t)).mpr (mem_sep.mp t)⟩
  rintro rfl A _
  change A ∈ bits C i ↔ _
  rw [bits,mem_sep]
  rfl

theorem bits_dense (m : ModelsZF D) (u : IsMeasure D I U) (p : P ∈ D)
    (f : IsFunc (Cantor D) I P) (a : i ∈ D) :
    bits (pos D U P) i ∈ dense D (pos D U P) := by
  refine mem_sep.mpr ⟨bits_old m (pos_old m u.internal p) a,?_⟩
  intro A r
  let B := A.sep fun x => i ∈ x
  obtain ⟨d,s⟩ := mem_powers.mp (mem_sep.mp r).1
  have old : B ∈ D := Rel.sep m d (by model)
  by_cases b : im B (ev P) ∈ U
  · have q : B ∈ pos D U P :=
      mem_sep.mpr ⟨mem_powers.mpr ⟨old,fun _ t => s (mem_sep.mp t).1⟩,b⟩
    exact ⟨B,mem_sep.mpr ⟨q,.inl fun _ t => (mem_sep.mp t).2⟩,q,fun _ t => (mem_sep.mp t).1⟩
  have l : im B (ev P) ∈ powers D I := by
    refine mem_powers.mpr ⟨im_mem m old (by model),?_⟩
    intro j t
    obtain ⟨_,v,rfl⟩ := im_iff.mp t
    exact value f (s (mem_sep.mp v).1)
  obtain ⟨Z',z,v,k⟩ := Pullback.refine m u p r ((u.decides _ l).resolve_left b)
  exact ⟨_,mem_sep.mpr ⟨z,.inr fun x t e => (mem_sdiff.mp (k _ t)).2
    (im_iff.mpr ⟨x,mem_sep.mpr ⟨v t,e⟩,rfl⟩)⟩,z,fun _ t => v t⟩

end Fusion

end
end UniversalDet.Literature
