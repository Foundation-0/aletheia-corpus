import Literature.Base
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


def Dense (C E : Z) := ∀ A ∈ C, ∃ B ∈ E, B ∈ C ∧ ∀ x ∈ B, x ∈ A
def dense (D C : Z) := (powers D C).sep (Dense C)
def refines (C T : Z) := ∀ A ∈ C, ∃ B ∈ C, (∀ x ∈ B, x ∈ A) ∧ ∃ F, pair B F ∈ T

def Chain (D C H T q : Z) :=
  q ∈ D ∧ IsFunc omegaZ (C ∩ H) q ∧
    (∀ n : ℕ, ev q (natZ (n+1)) ⊆ ev q (natZ n)) ∧
    (∀ n : ℕ, ∃ F ∈ H, pair (ev q (natZ n)) F ∈ T) ∧
    ∀ E ∈ H, E ∈ dense D C → ∃ n : ℕ, ∃ A ∈ H, A ∈ E ∧ ev q (natZ n) ⊆ A

theorem refine_in (h : Hull H Y) (c : C ∈ H) (t : T ∈ H) (r : refines C T)
    (a : A ∈ C) (b : A ∈ H) :
    ∃ B ∈ C ∩ H, B ⊆ A ∧ ∃ F ∈ H, pair B F ∈ T := by
  have p : Expressible (fun M (v : Option (Fin 3) → Z) => v none ∈ v (some 0) ∧
      (∀ x ∈ v none, x ∈ v (some 1)) ∧ ∃ f ∈ M, pair (v none) f ∈ v (some 2)) := by firstOrder
  obtain ⟨B,x,l,F,g⟩ := r _ a
  obtain ⟨B,y,z,s,w⟩ := h.reflect p ![C,A,T]
    (by intro i; fin_cases i; exact c; exact b; exact t)
    ⟨_,h.trans _ (h.sub c) x,x,l,_,snd_in h.trans (h.trans _ (h.sub t) g),g⟩
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) => pair (v (some 0)) (v none) ∈ v (some 1)) :=
    Expressible.link _ _ _
  exact ⟨_,mem_inter.mpr ⟨z,y⟩,fun i => s i,h.reflect e ![B,T]
    (by intro i; fin_cases i; exact y; exact t) w⟩

theorem meet_in (h : Hull H Y) (c : C ∈ H) (e : E ∈ H) (d : Dense C E)
    (a : A ∈ C ∩ H) : ∃ B ∈ C ∩ H, B ∈ E ∧ B ⊆ A := by
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      v none ∈ v (some 0) ∧ v none ∈ v (some 1) ∧ ∀ x ∈ v none, x ∈ v (some 2)) := by firstOrder
  obtain ⟨B,x,y,t⟩ := d _ (mem_inter.mp a).1
  obtain ⟨_,b,k,l,r⟩ := h.reflect p ![C,E,A]
    (by intro i; fin_cases i; exact c; exact e; exact (mem_inter.mp a).2)
    ⟨_,h.trans _ (h.sub c) y,y,x,t⟩
  exact ⟨_,mem_inter.mpr ⟨k,b⟩,l,fun i => r i⟩

def Next (H T B O z v : Z) :=
  right v ⊆ right z ∧ left v = insert (left z) (left z) ∧
    (∃ F ∈ H, pair (right v) F ∈ T) ∧
    (ev B (left z) ∈ O → ∃ A ∈ H, A ∈ ev B (left z) ∧ right v ⊆ A)

end Fusion

end
end UniversalDet.Literature
