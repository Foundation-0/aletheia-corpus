import Goldberg.ParameterReflection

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

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

def canonicalLevels (U w o X : Z) :=
  ∀ T ∈ U, Listing.OrdinalTest T → ∃ M ∈ U, ∃ I ∈ U, ∃ H ∈ U,
    Succ T I ∧ ChartShape U M X I H ∧ ChartRecipe U w o X I H ∧ RootedIn U M I H

theorem canonicalLevels_code (w o x : α) :
    Expressible (fun U v => canonicalLevels U (v w) (v o) (v x)) := by
  unfold canonicalLevels
  apply Expressible.univ
  apply Expressible.impl
  · unfold Listing.OrdinalTest
    firstOrder
  iterate 3 apply Expressible.bound
  apply Expressible.conj
  · unfold Succ; firstOrder
  apply Expressible.conj (shape_code _ _ _ _)
  exact (recipe_code _ _ _ _ _).conj (rooted_code _ _ _)

theorem levels_zf (m : ModelsZF D) (x : X ∈ D) : canonicalLevels D omegaZ ∅ X := by
  intro i a u
  have b := m.adjoin a a
  have r := next_ordinal (Listing.ordinal_iff.mp u)
  obtain ⟨H,h,g,j,v⟩ := chronicle_old m x b r
  obtain ⟨M,c,t,p,k,l⟩ := bare_old m b h
  have q := v _ (void_type r ⟨_,mem_insert _ _⟩)
  have y : strata X ∅ = X := by
    ext z
    rw [mem_strata isOrdinal_empty]
    simp
  have z := snd_in t (t _ k q.1)
  rw [q.2,y] at z
  have s : Ledger M X (insert i i) H :=
    ⟨t,z,p,k,r,j,fun _ e => (v _ e).1⟩
  exact ⟨_,c,_,b,_,h,⟨mem_insert _ _,fun _ e => mem_insert_of_mem _ e,
    fun _ e => (mem_insert_iff.mp e).symm⟩,(shape_iff m.trans c).mpr ⟨s,g⟩,
    (recipe_iff (test_zf m) c s).mpr ⟨s,fun _ e => (v _ e).2⟩,
    l.rooted_in (home_zf m) m.trans c t p k⟩

theorem Window.contains (d : Window D U) (l : canonicalLevels U omegaZ ∅ X)
    (o : Origin φ M X z T I H) (b : T ∈ U) : M ∈ U := by
  obtain ⟨N,c,J,_,G,_,e,s,p,h⟩ := l _ b (Listing.ordinal_iff.mpr (o.ord.mem o.top))
  have y : J = I := by
    rw [o.index]
    ext i
    rw [mem_insert_iff]
    exact ⟨fun j => (e.2.2 _ j).symm,fun j => j.elim (fun v => v.symm ▸ e.1) (e.2.1 _)⟩
  subst J
  obtain ⟨r,g⟩ := (shape_iff d.trans c).mp s
  have v := (recipe_iff d.domain c r).mp p
  have k : G = H := g.trans ((graph_on_eq fun _ a =>
    (v.stages _ a).trans (o.stages _ a).symm).trans o.graph.symm)
  subst G
  have eq := subset_antisymm (h.bare _ o.trans o.time o.book) (o.bare _ r.trans r.time r.book)
  exact eq ▸ c

end
end VerificationMaster.Goldberg
