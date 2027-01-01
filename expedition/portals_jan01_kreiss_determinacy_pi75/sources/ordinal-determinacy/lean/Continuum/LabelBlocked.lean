import Continuum.LabelTranslator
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

def Before (T : Z) (w : Weak.Program M K) (seat : Seat) (x : Play (Letter K))
    (r : Play (Letter w.state)) (n : ℕ) :=
  r 0 = w.start ∧ ∀ i < n,
    (turn i = seat → pair (r (i+1)).val (x i).val ∈ w.ask (prefixAt x i) (r i) ∧
      Def M (Params T) (pair (r (i+1)).val (x i).val)) ∧
    (turn i ≠ seat → r (i+1) = r i)

def Blocked (T : Z) (w : Weak.Program M K) (seat : Seat) :=
  ∃ (x : Play (Letter K)) (r : Play (Letter w.state)), playZ x ∈ M ∧ playZ r ∈ M ∧
    ∃ n, turn n = seat ∧ Before T w seat x r n ∧
      ∀ y ∈ w.ask (prefixAt x n) (r n), ¬ Def M (Params T) y

namespace Translation
variable {seat : Seat} (interp : Translation T w)
include interp

theorem follows (m : ModelsZF M) (k : K ∈ I₀) (h : ¬ Blocked T w seat)
    (x : Play (Letter K)) (i : playZ x ∈ I₀)
    (r : Play (Letter interp.program.state)) (j : playZ r ∈ I₀)
    (p : interp.program.Transcript seat x r) :
    playZ (interp.read ∘ r) ∈ M ∧ w.Transcript seat x (interp.read ∘ r) := by
  have u := compose_play m m.omega_mem (Parameters.sub interp.program.states) w.states
    interp.read interp.graph r (Parameters.sub j)
  have d (n) : Before T w seat x (interp.read ∘ r) n := by
    induction n with
    | zero =>
      exact ⟨(congrArg interp.read p.1).trans interp.initial,fun i v => (Nat.not_lt_zero _ v).elim⟩
    | succ n ih =>
      refine ⟨ih.1,?_⟩
      intro b z
      rcases Nat.lt_succ_iff_lt_or_eq.mp z with q|rfl
      · exact ih.2 _ q
      refine ⟨?_,fun e => congrArg interp.read ((p.2 _).2 e)⟩
      intro y
      have l : Available T w (prefixAt x b) (interp.read (r b)) := by
        by_contra g
        exact h ⟨x,_,Parameters.sub i,u,_,y,ih,fun _ j c => g ⟨_,j,c⟩⟩
      exact ⟨interp.next _ _ l _ _ ((p.2 b).1 y),Referee.pair_def m (interp.names _)
        (Parameters.definable m (Parameters.trans m _ k (x b).property))⟩
  exact ⟨u,(d 0).1,fun n => ⟨fun e => (((d (n+1)).2 _ (Nat.lt_succ_self _)).1 e).1,
    ((d (n+1)).2 _ (Nat.lt_succ_self _)).2⟩⟩

theorem wins (m : ModelsZF M) (k : K ∈ I₀) (h : ¬ Blocked T w seat)
    (z : ∀ x : Play (Letter K), playZ x ∈ I₀ → (playZ x ∈ A ↔ playZ x ∈ X))
    (u : w.Wins seat A) : interp.program.Wins seat X := by
  intro x i r j p
  obtain ⟨l,d⟩ := interp.follows m k h x i r j p
  have e := u x (Parameters.sub i) _ l d
  cases seat
  · exact (z x i).mp e
  exact fun v => e ((z x i).mpr v)

end Translation

end
end CanonicalContinuum.Labels
