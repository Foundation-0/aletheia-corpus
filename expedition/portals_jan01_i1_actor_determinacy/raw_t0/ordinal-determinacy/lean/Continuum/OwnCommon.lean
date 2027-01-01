import Continuum.OwnIntersects
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

theorem common_club (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (a : OD M Y) (s : SmallAt M Λ Y) :
    Omega.Club M κ (common Λ Y) := by
  have w := (uncountable_iff m.1 k l).mpr r
  have b := (od_iff.mp a).1
  obtain ⟨D,d,g⟩ := club_of_steps m k w (intersects_in m.1 k b)
    (fun _ p => intersects_total m.1 k (isOrdinal_toZFSet _) ((Limit.noLast_iff _).mpr l) b s p)
    (fun _ _ _ _ p => (pair_filterPairs.mp p).2.1)
  apply (Omega.closed_iff (HOD.od (common_in m.1 k a)).1).mp
  refine ⟨fun _ p => (mem_sep.mp p).1,?_,?_⟩
  · intro x i
    obtain ⟨z,h,v,t⟩ := Omega.unbounded_iff.mpr d.unbounded _ i
    refine ⟨_,h,v,mem_sep.mpr ⟨h,?_⟩⟩
    intro C p j
    apply j.2.2 _ h (g _ t).1
    intro u y
    obtain ⟨_,_,_,e,q,n⟩ := (g _ t).2 _ y
    obtain ⟨_,u₀,u₁,u₂⟩ := (pair_filterPairs.mp n).2.2 C p j
    have o := (isOrdinal_toZFSet κ).mem h
    exact ⟨_,o.mem_trans u₀ e,(o.mem (o.mem_trans u₀ e)).mem_trans q u₁,u₂⟩
  intro z i v t
  refine mem_sep.mpr ⟨i,?_⟩
  intro C p h
  apply h.2.2 _ i v
  intro x j
  obtain ⟨_,b,q,u⟩ := t x j
  exact ⟨_,b,q,(mem_sep.mp u).2 _ p h⟩

theorem avoids_families (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (c : Omega.Club M κ C) (d : Avoids M C)
    (a : OD M Y) (s : SmallAt M Λ Y) : C ∉ Y := by
  intro p
  exact club_infinite l (common_club m k l r a s)
    (d _ (common_in m.1 k a) fun _ i => (mem_sep.mp i).2 _ p ((Omega.closed_iff c.mem).mpr c))

theorem avoids_definitions (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (c : Omega.Club M κ C) (d : Avoids M C)
    (a : OD M T) (s : SmallAt M Λ T) (i : t ∈ T) :
    ¬ Def M (Params {t}) C := by
  intro h
  have j : Def M IsOrdinal Λ := parameter k (isOrdinal_toZFSet _)
  obtain ⟨_,b,p,_,v⟩ := image_bound m.1 k a s i h (od_iff.mpr (j.power m.1))
    (in_space.mpr ⟨c.sub,c.mem⟩)
  exact avoids_families m k l r c d b v p

end
end CanonicalContinuum.OwnMoves
