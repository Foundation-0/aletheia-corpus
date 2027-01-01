import Continuum.RefereeUnion
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "game" => OwnMoves.payoff
open UniversalDet.Search.Code.Collapse
local notation "Γ" => γ.toZFSet
local notation "𝟚" => natZ 2
local notation "St" => strings M K

theorem binary_closed (m : ModelsZF M) (k : Γ ∈ M) (l : Order.IsSuccLimit γ)
    (c : ¬ Omega.CofOmega M γ) :
    LiteralClosed M (strings M Γ) (reverse (strings M Γ)) := by
  intro x h d
  obtain ⟨_,i,v⟩ := string_union m k (isOrdinal_toZFSet _) ((uncountable_iff m k l).mpr c)
    x h (fun n => (reverse_mem.mp (d n)).2.2)
  exact ⟨_,i,fun n => reverse_mem.mpr ⟨i,(x n).property,v n⟩⟩

def BinaryStep (V W T : Z) :=
  ∃ H, Generic V (strings V T) (reverse (strings V T)) H ∧ W = extension V H

theorem binary_step (m : ModelsZF M) (dc : Forcing.DC M) (k : Γ ∈ M)
    (l : Order.IsSuccLimit γ) (c : ¬ Omega.CofOmega M γ) (p : Step M V)
    (q : BinaryStep V W Γ) : Step V W := by
  obtain ⟨v,s,d,_⟩ := p.preserved (Limit.Runs.omega_dc m dc)
  have a : ¬ Omega.CofOmega V γ := by
    rintro ⟨t,_,e,h,w⟩
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp h
    exact c ⟨t,_,d _ k x e,h,w⟩
  obtain ⟨_,g,rfl⟩ := q
  exact ⟨_,_,_,⟨v,reverse_order v (strings_in v (s k))⟩,binary_closed v (s k) l a,g,rfl⟩

theorem lists323 (m : ModelsZF I) (dc : Forcing.DC I) (k : Γ ∈ I) (l : Order.IsSuccLimit γ)
    (c : ¬ Omega.CofOmega I γ) (p : Step I V) (q : BinaryStep V W Γ) :
    I ⊆ W ∧ OldPlays I W ∧ ∀ F ∈ W, IsFunc omegaZ I F → F ∈ I :=
  two_steps m dc p (binary_step m dc k l c p q)

end
end CanonicalContinuum.RefereePlay
