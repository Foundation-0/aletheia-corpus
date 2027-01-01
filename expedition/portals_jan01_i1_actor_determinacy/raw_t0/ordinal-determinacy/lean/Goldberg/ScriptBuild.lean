import Goldberg.Script

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

theorem Recipe.more (u : Recipe D U X H i p j A) (s : H ⊆ G) : Recipe D U X G i p j A := by
  have t : ∀ {k q B}, prior H i q k B → prior G i q k B := fun ⟨_,a,b⟩ => ⟨_,a,s b⟩
  rcases u with a|⟨_,h,f,_,b,g,v⟩|⟨_,h,_,k,f,_,b,_,c,g,l,v⟩|⟨_,h,f,_,k,y,_,b,g,v⟩
  · exact .inl a
  · exact .inr (.inl ⟨_,h,f,_,b,t g,v⟩)
  · exact .inr (.inr (.inl ⟨_,h,_,k,f,_,b,_,c,t g,t l,v⟩))
  exact .inr (.inr (.inr ⟨_,h,f,_,k,y,_,b,t g,v⟩))

theorem TableHome.write (h : TableHome U) (w : CorrectScript D U X H)
    (u : H ∈ U) (v : i ∈ U) (b : A ∈ U)
    (r : Recipe D U X H i (natZ i') (natZ n) A) :
    Proved D U X (natZ i') (natZ n) A := by
  refine ⟨_,h.extend _ (h.pairing v (h.pairing (h.pairing (h.numbers i') (h.numbers n)) b))
    _ u,?_,_,v,mem_insert _ _⟩
  intro j a p c k l T t e
  suffices Recipe D U X H j p k T from this.more (fun _ h => mem_insert_of_mem _ h)
  rcases mem_insert_iff.mp e with e|e
  · obtain ⟨rfl,f⟩ := pair_inj.mp e
    obtain ⟨q,rfl⟩ := pair_inj.mp f
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact r
  exact w j a p c k l T t e

theorem TableHome.beginScript (h : TableHome U) (a : A ∈ U)
    (r : Pieces D U X (natZ n) (natZ i') A) : Proved D U X (natZ i') (natZ n) A :=
  h.write (by intro _ _ _ _ _ _ _ _ l; exact (notMem_empty _ l).elim)
    h.empty h.empty a (.inl r)

theorem TableHome.mergeScripts (h : TableHome U) (a : A ∈ U)
    (l : Proved D U X q i B) (r : Proved D U X s i C)
    (step : ∀ H j, prior H j q i B → prior H j s i C →
      Recipe D U X H j (natZ i') (natZ n) A) :
    Proved D U X (natZ i') (natZ n) A := by
  obtain ⟨H,f,u,k,b,t⟩ := l
  obtain ⟨G,g,v,j,c,o⟩ := r
  have e : CorrectScript D U X (H ∪ G) := by
    intro z hz p hp d hd y hy w
    rcases mem_union.mp w with x|x
    · exact (u _ hz _ hp _ hd _ hy x).more (fun _ i => mem_union.mpr (.inl i))
    exact (v _ hz _ hp _ hd _ hy x).more (fun _ i => mem_union.mpr (.inr i))
  exact h.write e (h.merge _ f _ g) (h.pairs _ b _ c) a (step _ _
    ⟨k,mem_pair.mpr (.inl rfl),mem_union.mpr (.inl t)⟩
    ⟨j,mem_pair.mpr (.inr rfl),mem_union.mpr (.inr o)⟩)
end
end VerificationMaster.Goldberg
