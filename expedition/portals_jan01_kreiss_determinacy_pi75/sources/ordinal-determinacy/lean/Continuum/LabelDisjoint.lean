import Continuum.LabelBlocked
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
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
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T

theorem disjoint {seat : Seat} (m : ModelsZF M) (t : T ∈ I₀) (k : K ∈ I₀)
    (a : K.Nonempty) (d : Def M π w.code)
    (z : ∀ x : Play (Letter K), playZ x ∈ I₀ → (playZ x ∈ A ↔ playZ x ∈ X))
    (u : w.Wins seat A) (h : ¬ Weak.Can I₀ K X seat) : Blocked T w seat := by
  obtain ⟨i⟩ := translate m t k a d
  exact Classical.byContradiction fun r => h ⟨_,i.wins m k r z u⟩

theorem own_disjoint (m : ModelsZF M) (t : T ∈ I₀) (k : K ∈ I₀) (a : K.Nonempty)
    (d : Def M π w.code) (u : w.Wins .second (OwnMoves.payoff M K X))
    (h : ¬ Weak.Can I₀ K (OwnMoves.payoff I₀ K X) .second) : Blocked T w .second := by
  have v := Parameters.model m (Parameters.definable m t)
  refine disjoint m t k a d ?_ u h
  intro x p
  unfold OwnMoves.payoff
  rw [mem_sep,mem_sep]
  exact and_congr (iff_of_true (all_sequences x (Parameters.sub p)) (all_sequences x p))
    (shared_scores m v)

theorem cannot_stay (m : ModelsZF M) (i : Blocked T w .second) :
    ∃ (x : Play (Letter K)) (r : Play (Letter b₀)), playZ x ∈ M ∧ playZ r ∈ M ∧
      ∃ n, turn n = .second ∧ Before T w .second x r n ∧ ∃ y ∈ w.ask (prefixAt x n) (r n), y ∉ I₀ := by
  obtain ⟨x,r,p,q,n,e,h,b⟩ := i
  obtain ⟨_,y⟩ := w.total (prefixAt x n) (r n)
  exact ⟨_,_,p,q,n,e,h,_,y,fun j => b _ y (Parameters.definable m j)⟩

end
end CanonicalContinuum.Labels
