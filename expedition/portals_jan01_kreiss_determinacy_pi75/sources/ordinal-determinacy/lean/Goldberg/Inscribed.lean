import Goldberg.StageNames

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

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

open Search.Code.Listing
variable {τ : Form (Option (Fin n))} {mask : Fin n → Bool}

def inscribed (τ : Form (Option (Fin n))) (U w o X T x : Z) (v : Fin n → Z) :=
  ∃ M ∈ U, ∃ I ∈ U, ∃ H ∈ U,
    T ∈ I ∧ ChartShape U M X I H ∧ ChartRecipe U w o X I H ∧
    ∃ Y ∈ U, pair T Y ∈ H ∧ NamesOne Y τ v x

theorem inscribed_code (τ : Form (Option (Fin n))) (w o x t a : α) (j : Fin n → α) :
    Expressible (fun U v => inscribed τ U (v w) (v o) (v x) (v t) (v a) (v ∘ j)) := by
  unfold inscribed
  iterate 3 apply Expressible.bound
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.conj (shape_code _ _ _ _)
  apply Expressible.conj (recipe_code _ _ _ _ _)
  apply Expressible.bound
  exact (Expressible.link _ _ _).conj
    (namesOne_code _ _ _ (some ∘ some ∘ some ∘ some ∘ j))

theorem Window.inscribed_iff (d : Window D U) (s : timeline U omegaZ ∅ X)
    (a : T ∈ U) (b : T.IsOrdinal) :
    inscribed τ U omegaZ ∅ X T x vₙ ↔ NamesOne (strata X T) τ vₙ x := by
  constructor
  · rintro ⟨_,i,_,_,_,_,k,l,q,_,_,y,g⟩
    obtain ⟨r,_⟩ := (shape_iff d.trans i).mp l
    rw [←((recipe_iff d.domain i r).mp q).stages _ k,ev_eq r.unique y]
    exact g
  intro g
  obtain ⟨_,i,_,j,_,h,k,l,q⟩ := s _ a (Listing.ordinal_iff.mpr b)
  obtain ⟨r,_⟩ := (shape_iff d.trans i).mp l
  exact ⟨_,i,_,j,_,h,k,l,q,_,d.trans _ i (r.old k),r.lines _ k,
    by rwa [((recipe_iff d.domain i r).mp q).stages _ k]⟩

def pinnedArgs (mask : Fin n → Bool) (U z : Z) (v : Fin n → Z) :=
  ∀ i, if mask i then fetch i.val U z (v i) else OrdinalTest (v i)

theorem pinnedArgs_code (mask : Fin n → Bool) (z : α) (j : Fin n → α) :
    Expressible (fun U v => pinnedArgs mask U (v z) (v ∘ j)) := by
  unfold pinnedArgs
  apply finite_conjunction z
  intro i
  split
  · exact fetch_code _ _ _
  unfold OrdinalTest
  firstOrder

end
end VerificationMaster.Goldberg
