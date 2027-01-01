import Goldberg.WindowTruth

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


theorem Window.graphs (d : Window D U) : FiniteGraphs U := by
  intro f g b
  let q := fun i : Fin (b+1) => ({natZ i.val,natZ (f i.val)} : Z)
  have e : InModel U q := fun _ =>
    d.home.pairs _ (d.home.numbers _) _ (d.home.numbers _)
  refine ⟨_,d.home.finite e,?_,fun i l => (cell_iff f g b i _).mpr ⟨l,rfl⟩⟩
  intro x i y l z k a c
  obtain ⟨m,rfl⟩ := omegaZ_cases i
  obtain ⟨n,rfl⟩ := omegaZ_cases l
  obtain ⟨p,rfl⟩ := omegaZ_cases k
  rw [((cell_iff f g b m n).mp a).2,((cell_iff f g b m p).mp c).2]

theorem num_missing (D : Z) (h : ¬ (i ∈ omegaZ ∧ j ∈ omegaZ)) : num D i j = ∅ := by
  have p (y : Z) : pair (pair i j) y ∉ numTable D := fun q =>
    h (pair_mem_prod.mp (pair_mem_prod.mp (mem_sep.mp q).1).1)
  unfold num ev
  ext x
  exact ⟨fun r => by obtain ⟨y,a,_⟩ := mem_sUnion.mp r; exact (p _ (mem_sep.mp a).2).elim,
    fun r => (notMem_empty _ r).elim⟩

def naturalPair (U w o i j k : Z) :=
  (i ∈ w ∧ j ∈ w ∧ k ∈ w ∧ cantorIndex U w o i j k) ∨
  (¬(i ∈ w ∧ j ∈ w)) ∧ k = o

theorem naturalPair_code (w o i j k : α) :
    Expressible (fun U v => naturalPair U (v w) (v o) (v i) (v j) (v k)) := by
  unfold naturalPair
  apply Expressible.disj
  · iterate 3 apply Expressible.conj (Expressible.member _ _)
    exact cantor_index_code _ _ _ _ _
  firstOrder

theorem Window.pair_iff (d : Window D U) :
    naturalPair U omegaZ ∅ i j k ↔ k = num D i j := by
  unfold naturalPair
  by_cases h : i ∈ omegaZ ∧ j ∈ omegaZ
  · obtain ⟨a,rfl⟩ := omegaZ_cases h.1
    obtain ⟨b,rfl⟩ := omegaZ_cases h.2
    rw [num_eq d.model]
    have r : natZ 0 = ∅ := by simp [natZ]
    exact ⟨fun p => p.elim (fun t => (cantor_index_iff d.graphs a b t.2.2.1).mp
      (r.symm ▸ t.2.2.2)) (fun e => (e.1 h).elim),fun e => .inl ⟨h.1,h.2,e.symm ▸ natZ_in_omega _,
      r ▸ (cantor_index_iff d.graphs a b (e.symm ▸ natZ_in_omega _)).mpr e⟩⟩
  rw [num_missing D h]
  exact ⟨fun p => p.elim (fun r => (h ⟨r.1,r.2.1⟩).elim) And.right,fun e => .inr ⟨h,e⟩⟩

end
end VerificationMaster.Goldberg
