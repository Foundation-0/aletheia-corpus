import Goldberg.BoardWitness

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

def haveCopy (τ : Form (Option (Fin n))) (mask : Fin n → Bool) (U w o X z : Z) :=
  ∃ b ∈ X, columnAt 0 U z b ∧ ∃ s ∈ X, columnAt 1 U z s ∧ ∃ t ∈ X, columnAt 2 U z t ∧
    ∃ x ∈ U, boardSeen U w o X x s t ∧ ∃ T ∈ U, OrdinalTest T ∧
    ∃ v, InModel U v ∧ pinnedArgs mask U b v ∧ inscribed τ U w o X T x v

theorem copy_code (τ : Form (Option (Fin n))) (mask : Fin n → Bool) :
    windowCode (haveCopy τ mask) := by
  intro α w o x z
  unfold haveCopy
  iterate 3
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj (boardSeen_code _ _ _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply open_tuple
  intro β i j
  exact (pinnedArgs_code _ _ j).conj (inscribed_code _ _ _ _ _ _ j)

def earlyName (τ : Form (Option (Fin n))) (mask : Fin n → Bool) (u : Fin n → Z)
    (D K x : Z) :=
  ∃ T ∈ K, ∃ v, InModel D v ∧ boundedArgs mask u K v ∧ NamesOne (strata (Cantor D) T) τ v x

theorem copy_early (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (a : Theta D K)
    (r : firstSup D K ∈ K) (e : x ∈ Sample.tuples D K)
    (b : InModel (Cantor D) uₙ) (h : InModel D vₙ) (l : pinnedArgs mask D (stack D uₙ) vₙ)
    (i : T ∈ D) (o : T.IsOrdinal) (name : NamesOne (strata (Cantor D) T) τ vₙ x)
    (c : s ∈ Cantor D) (d : t ∈ Cantor D) (q : batchOK D x s t) :
    ∃ y ∈ Sample.tuples D K, left y ∈ firstSup D K ∧ batchOK D y s t ∧
      earlyName τ mask uₙ D (firstSup D K) y := by
  have m := lr.1.1
  have p := window_self m
  have f := stack_in (cantor_names m) b
  obtain ⟨z,g,u,v,j⟩ := join_three m f c d
  have y : haveCopy τ mask D omegaZ ∅ (Cantor D) z := by
    rw [haveCopy,p.onCol g,p.onCol g,p.onCol g,u,v,j]
    exact ⟨_,m.trans _ (Sample.tuples_old m a.1) e,boardSeen_zf m a.1 a.2.1 e c d q,
      _,i,Listing.ordinal_iff.mpr o,_,h,l,
      (p.inscribed_iff (timeline_zf m (cantor_mem m)) i o).mpr name⟩
  obtain ⟨_,k,h'⟩ := early_reflection w lr ad a (copy_code _ _) g y
  rw [haveCopy,k.onCol g,k.onCol g,k.onCol g,u,v,j] at h'
  obtain ⟨_,_,a',_,i',o',v',c',l',n'⟩ := h'
  obtain ⟨e',d',g'⟩ := k.boardSeen_end a r c d a'
  have ord := Listing.ordinal_iff.mp o'
  exact ⟨_,e',d',g',_,k.bound _ i' ord,v',fun j => k.old (c' j),k.bound_args b c' l',
    (k.inscribed_iff k.levels i' ord).mp n'⟩

end
end VerificationMaster.Goldberg
