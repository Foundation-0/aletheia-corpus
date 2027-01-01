import Continuum.BranchPrefix
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

def Prescribed (M w o a H R A E C K F : Z) :=
  ∀ i ∈ w, ∃ j ∈ w, pair i j ∈ E ∧ ∃ z ∈ w, Route M w o a H R A i z ∧
    ∃ x ∈ K, pair z x ∈ C ∧ pair j x ∈ F

theorem prescribed_code (w o a H R A E C K F : ι) :
    Expressible (fun M v => Prescribed M (v w) (v o) (v a) (v H) (v R) (v A)
      (v E) (v C) (v K) (v F)) := by
  unfold Prescribed
  apply Expressible.boundedAll
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj (route_code _ _ _ _ _ _ _ _)
  firstOrder

theorem prescribed_iff (m : ModelsZF M) :
    Prescribed M w₀ o₀ o₁ (Positions M w₀) R A (rounds .second) (playZ c) K (playZ x₁) ↔
    ∀ n, x₁ (2*n+1) = c (path R A n) := by
  constructor
  · intro h n
    obtain ⟨_,_,j,_,_,q,_,_,g,t⟩ := h _ (natZ_in_omega n)
    obtain rfl := (rounds_at _ _ _).mp j
    obtain rfl := (route_iff m).mp q
    exact Subtype.ext (((at_nat x₁ (2*n+1)).mp t).trans ((at_nat c _).mp g).symm)
  intro h i p
  obtain ⟨n,rfl⟩ := omegaZ_cases p
  exact ⟨_,natZ_in_omega _,(rounds_at _ _ _).mpr rfl,_,natZ_in_omega _,
    (route_iff m).mpr rfl,_,(c _).property,(at_nat c _).mpr rfl,
    (at_nat x₁ _).mpr (congrArg Subtype.val (h n))⟩

theorem played (v : Follows .first σ x₁) (w : ∀ n, x₁ (2*n+1) = c (f n)) :
    x₁ = followsInput σ c f := by
  have t (i) (l : turn i = .second) : x₁ i = followsInput σ c f i := by
    have e := turn_index l
    simp only [playerIndex] at e
    rw [e,w,supplied]
  funext i
  cases l : turn i with
  | first =>
    apply same_reply v (show Follows .first σ (followsInput σ c f) from against_first _ _) _ l
    intro j _ p
    exact t j (by cases e : turn j; exact absurd e p; rfl)
  | second => exact t i l

end
end CanonicalContinuum.Branches
