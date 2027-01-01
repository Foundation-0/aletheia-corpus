import Goldberg.FiniteTables

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}
open Foundations Construct OrdinalDefinition
variable {n : ℕ} {P₀ : Z → Prop}

structure TableHome (M : Z) : Prop where
  empty : (∅ : Z) ∈ M
  numbers : ∀ n, natZ n ∈ M
  pairs : ∀ x ∈ M, ∀ y ∈ M, ({x,y} : Z) ∈ M
  merge : ∀ x ∈ M, ∀ y ∈ M, x ∪ y ∈ M
  extend : ∀ x ∈ M, ∀ y ∈ M, insert x y ∈ M

theorem home_zf (m : ModelsZF D) : TableHome D :=
  ⟨m.empty,natZ_mem m,m.pair,fun _ i _ j => m.un i j,fun _ i _ j => m.adjoin i j⟩

theorem home_hc (m : ModelsZF D) (dc : DC D) : TableHome (hereditary D) := by
  have y : hereditary D ∈ D := objects_old m m.omega_mem
  exact ⟨real_object m (empty_real m),ht_index m,fun _ i _ j => hc_pairSet m dc i j,
    fun _ i _ j => hc_closed m dc (combine_small m dc y ((hc_iff m dc).mp i) ((hc_iff m dc).mp j)),
    fun _ i _ j => hc_closed m dc (adjoin_countable m y ((hc_iff m dc).mp j) i)⟩

theorem TableHome.pairing (h : TableHome M) (a : x ∈ M) (b : y ∈ M) : pair x y ∈ M :=
  h.pairs _ (by simpa using h.pairs _ a _ a) _ (h.pairs _ a _ b)

theorem TableHome.append (h : TableHome M) (w : Construct.Good M X F H)
    (u : H ∈ M) (v : i ∈ M) (b : A ∈ M) (r : Construct.Row M X F H i (natZ n) A) :
    Derived M X F (natZ n) A := by
  refine ⟨_,h.extend _ (h.pairing v (h.pairing (h.numbers n) b)) _ u,?_,_,v,mem_insert _ _⟩
  intro j a k l T t e
  suffices Construct.Row M X F H j k T from this.mono (fun _ h => mem_insert_of_mem _ h)
  rcases mem_insert_iff.mp e with e|e
  · obtain ⟨rfl,f⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    exact r
  exact w j a k l T t e

theorem TableHome.atomic (h : TableHome M) (a : A ∈ M)
    (r : Construct.Atom M X F (natZ n) A) : Derived M X F (natZ n) A :=
  h.append (by intro _ _ _ _ _ _ h; exact (notMem_empty _ h).elim)
    h.empty h.empty a (.inl r)

theorem TableHome.combine (h : TableHome M) (a : A ∈ M)
    (l : Derived M X F i B) (r : Derived M X F i C)
    (step : ∀ H j, Prev H j i B → Prev H j i C → Construct.Row M X F H j (natZ n) A) :
    Derived M X F (natZ n) A := by
  obtain ⟨H,f,u,k,b,t⟩ := l
  obtain ⟨G,g,v,j,c,s⟩ := r
  have e : Construct.Good M X F (H ∪ G) := by
    intro z hz d hd q hq w
    rcases mem_union.mp w with x|x
    · exact (u _ hz _ hd _ hq x).mono (fun _ i => mem_union.mpr (.inl i))
    exact (v _ hz _ hd _ hq x).mono (fun _ i => mem_union.mpr (.inr i))
  exact h.append e (h.merge _ f _ g) (h.pairs _ b _ c) a (step _ _
    ⟨k,mem_pair.mpr (.inl rfl),mem_union.mpr (.inl t)⟩
    ⟨j,mem_pair.mpr (.inr rfl),mem_union.mpr (.inr s)⟩)

end
end VerificationMaster.Goldberg
