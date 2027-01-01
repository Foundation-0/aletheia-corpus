import Goldberg.FirstSegment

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

def timeline (U w o X : Z) :=
  ∀ i ∈ U, Listing.OrdinalTest i → ∃ M ∈ U, ∃ I ∈ U, ∃ H ∈ U,
    i ∈ I ∧ ChartShape U M X I H ∧ ChartRecipe U w o X I H

theorem timeline_code (w o x : α) :
    Expressible (fun U v => timeline U (v w) (v o) (v x)) := by
  unfold timeline
  apply Expressible.univ
  apply Expressible.impl
  · unfold Listing.OrdinalTest
    firstOrder
  iterate 3 apply Expressible.bound
  apply Expressible.conj (Expressible.member _ _)
  exact (shape_code _ _ _ _).conj (recipe_code _ _ _ _ _)

theorem timeline_zf (m : ModelsZF D) (x : X ∈ D) : timeline D omegaZ ∅ X := by
  intro i a u
  have b := m.adjoin a a
  have r := next_ordinal (Listing.ordinal_iff.mp u)
  obtain ⟨H,h,g,j,v⟩ := chronicle_old m x b r
  obtain ⟨M,c,t,p,k⟩ := m.bound (m.pair _ x _ b) h
  have l : Ledger M X (insert i i) H :=
    ⟨t,t _ p (mem_pair.mpr (.inl rfl)),t _ p (mem_pair.mpr (.inr rfl)),k,r,j,fun _ e => (v _ e).1⟩
  exact ⟨_,c,_,b,_,h,mem_insert _ _,(shape_iff m.trans c).mpr ⟨l,g⟩,
    (recipe_iff (test_zf m) c l).mpr ⟨l,fun _ e => (v _ e).2⟩⟩

theorem Window.timeline_value (d : Window D U) (s : timeline U omegaZ ∅ X)
    (a : i ∈ U) (h : i.IsOrdinal) : strata X i ∈ U := by
  obtain ⟨_,b,_,_,_,_,j,l,c⟩ := s _ a (Listing.ordinal_iff.mpr h)
  obtain ⟨r,_⟩ := (shape_iff d.trans b).mp l
  rw [←((recipe_iff d.domain b r).mp c).stages _ j]
  exact d.trans _ b (r.old j)

theorem Window.timeline_bound (d : Window D (strata X T))
    (s : timeline (strata X T) omegaZ ∅ X) (o : T.IsOrdinal)
    (a : i ∈ strata X T) (h : i.IsOrdinal) : i ∈ T := by
  have y := d.timeline_value s a h
  rcases h.mem_trichotomous o with j|j|j
  · exact j
  · subst i
    exact (mem_irrefl _ y).elim
  exact (mem_irrefl _ (Construct.mono (rank_lt_of_mem j).le y)).elim

end
end VerificationMaster.Goldberg
