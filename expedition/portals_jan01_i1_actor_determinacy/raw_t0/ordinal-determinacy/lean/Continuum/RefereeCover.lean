import Continuum.RefereeTarget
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

theorem uncountable (b : Omega.Big W κ) : ¬ Omega.CofOmega W κ := by
  rintro ⟨_,_,i,f,u⟩
  obtain ⟨β,h,p⟩ := b.reg _ b.uncountable _ i f
  obtain ⟨_,j,_,_,e,r⟩ := u _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  exact mem_irrefl _ (p _ j _ e r)

theorem club_map (m : ModelsZF W) (k : Λ ∈ W) (c : Omega.Club W κ C) :
    ∃ F ∈ W, IsFunc Λ Λ F ∧ ∀ x y, pair x y ∈ F → x ∈ y ∧ y ∈ C := by
  let F := filterPairs (prod Λ Λ) fun x y =>
    x ∈ y ∧ y ∈ C ∧ ∀ z ∈ C, x ∈ z → y ∈ z ∨ y = z
  have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      v (some none) ∈ v none ∧ v none ∈ v (some (some (some 0))) ∧
      ∀ z ∈ v (some (some (some 0))), v (some none) ∈ z → v none ∈ z ∨ v none = z) := by
    firstOrder
  have a : F ∈ W := Long.filter_in m (m.product k k) e (i := fun _ => C)
    (fun _ => c.mem) (fun _ _ _ => Iff.rfl)
  refine ⟨_,a,⟨sep_subset,?_⟩,fun _ _ h => ⟨(pair_filterPairs.mp h).2.1,
    (pair_filterPairs.mp h).2.2.1⟩⟩
  intro x i
  obtain ⟨y,j,⟨p,q⟩,d⟩ := minimal (isOrdinal_toZFSet κ) (fun y => x ∈ y ∧ y ∈ C)
    (Omega.unbounded_iff.mpr c.unbounded x i)
  refine ⟨y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,p,q,
    fun z u t => d z (c.sub u) ⟨t,u⟩⟩,?_⟩
  intro z v
  obtain ⟨_,s,t,u⟩ := pair_filterPairs.mp v
  rcases u y q p with h|h
  · exact ((d z (c.sub t) ⟨s,t⟩).resolve_left (mem_asymm h)).symm
  exact h

theorem narrow_slots (d : ModelsZF D) (b : Omega.Big D κ) (s : Gap.Slim D Λ Λ H κ)
    (i : x ∈ Λ) : ∃ z ∈ Λ, ∀ y ∈ Λ, pair x y ∈ H → y ∈ z := by
  obtain ⟨α,h,_,a,f,u⟩ := s.2 _ i
  obtain ⟨β,j,l⟩ := b.reg α h _ a (widen (show Gap.slot Λ H x ⊆ Λ from sep_subset) f)
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((b.limit d).succ_lt j),?_⟩
  intro y g e
  obtain ⟨_,v,t⟩ := u y (mem_sep.mpr ⟨g,e⟩)
  obtain ⟨η,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp g
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Order.lt_succ_of_le (Ordinal.toZFSet_subset_toZFSet_iff.mp (l _ v _ t)))

end
end CanonicalContinuum.RefereePlay
