import Continuum.RefereeRead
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
local notation "Z₀" => Positions M w.state
variable {σ₀ : Letter w.state} {y₀ : Letter K}

variable {h₀ : ℕ → Z}
theorem transcript {r : Play (Letter w.state)}
    (i : Initial w (recordAt x₁ r 0))
    (t : ∀ n, NextRow w n (recordAt x₁ r n) (recordAt x₁ r (n+1)) (g n) (h₀ n)) :
    w.Transcript .first x₁ r ∧ (∀ n, turn n = .second → Good x₁ n) := by
  have d (n) := (t n).read
  refine ⟨⟨i.read.1,fun n => ⟨?_,?_⟩⟩,?_⟩
  · intro u
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨_,turn_index u⟩
    cases k with
    | zero => exact i.read.2
    | succ k => rw [Nat.mul_succ]; exact (d k).2.2.2.2
  · intro u
    have p : turn n = .second := by cases h : turn n; exact (u h).elim; rfl
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨_,turn_index p⟩
    exact (d k).2.2.2.1
  intro n u
  obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨_,turn_index u⟩
  exact (d k).2.2.1

theorem on_target (m : ModelsZF M) (k : K ∈ M) (u : w.Wins .first (OwnMoves.payoff M K X))
    (v : seqZ f ∈ M) (i : Initial w (f 0))
    (t : ∀ n, NextRow w n (f n) (f (n+1)) (g n) (h₀ n)) :
    ∃ x : Play (Letter K), Increasing x ∧ playZ (own x) ∈ X ∧
      ∀ n, (x (2*n+1)).val = g n ∧ (x (2*n+2)).val = h₀ n := by
  obtain ⟨x,r,y,z,e⟩ := extract m k v t
  rw [e 0] at i
  have d (n) := t n
  simp only [e] at d
  obtain ⟨c,a⟩ := transcript i d
  obtain ⟨b,h⟩ := first_wins m (show playZ x ∈ OwnMoves.payoff M K X from u x y r z c) a
  exact ⟨x,b,h,fun n => ⟨(d n).read.1,(d n).read.2.1⟩⟩

end
end CanonicalContinuum.RefereePlay
