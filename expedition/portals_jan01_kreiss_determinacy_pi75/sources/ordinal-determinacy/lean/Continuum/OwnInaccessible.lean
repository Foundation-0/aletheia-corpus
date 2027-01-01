import Continuum.OwnParameters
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
variable {D₁ : Z → Z → Prop}

open CanonicalContinuum.Coding (Short PowerBound)

theorem short_level (m : ModelsZFC M) (o : Omega.Big M κ) (p : PowerBound M κ)
    (a : α < κ) : Short M κ (rankIn M α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    have e : rankIn M 0 = ∅ := by
      ext z; rw [rankIn_iff]
      exact ⟨fun h => (not_lt_of_ge (show 0 ≤ z.rank from bot_le) h.2).elim,fun i => (notMem_empty _ i).elim⟩
    rw [e]
    exact Gap.empty_short m.1 (o.limit m.1).pos
  | add_one β ih =>
    have l := (Order.lt_succ β).trans (show Order.succ β < κ by
      rwa [Order.succ_eq_add_one])
    have j := m.1.rank_mem (o.low m.1 l)
    apply ((ih l).power m.1 o.card.1 p j).sub m.1 (m.1.power _ j) (m.1.rank_mem (o.low m.1 a))
    · exact ⟨∅,rankIn_iff.mpr ⟨m.1.empty,by simp⟩⟩
    intro x i
    obtain ⟨b,r⟩ := rankIn_iff.mp i
    rw [← Order.succ_eq_add_one] at r
    exact in_space.mpr ⟨fun _ t => rankIn_iff.mpr ⟨m.1.trans _ b t,
      (rank_lt_of_mem t).trans_le (Order.lt_succ_iff.mp r)⟩,b⟩
  | limit β l ih =>
    have j := o.low m.1 a
    have v := m.1.rank_mem j
    obtain ⟨R,r,u,h⟩ := rank_table m.1 j
    have d : SmallDomain M κ (rankIn M β : Set Z) := by
      apply small_union m.1 o.card.1 (short_choice m.1 o.card.1
        (fun _ i => Coding.history m (o.low m.1 i))) o.reg
        (packs m.1 o.card o.uncountable.le) a v r u
      · intro i X b
        obtain ⟨_,c,_,rfl⟩ := (h _ _).mp b
        exact Low.shorten (ih _ c (c.trans a))
      intro x g
      obtain ⟨b,c⟩ := rankIn_iff.mp g
      exact ⟨_,_,(h _ _).mpr ⟨_,l.succ_lt c,rfl,rfl⟩,rankIn_iff.mpr ⟨b,Order.lt_succ _⟩⟩
    obtain ⟨_,b,F,f,w,q⟩ := d
    exact Gap.short_of_partial m.1 (Coding.small_ordinal m.1 o.card.1 b)
      (o.low m.1 b) v f (fun _ _ _ _ _ _ i j => w i j) q

theorem inaccessible (m : ModelsZFC M) (u : UniversalOD M)
    (o : Omega.Big M κ) (p : PowerBound M κ) :
    IsPayoff M Λ (payoff M Λ (old M Λ)) ∧ OD M (payoff M Λ (old M Λ)) ∧
    ¬ Wins M Λ (payoff M Λ (old M Λ)) .first ∧
    Wins M Λ (payoff M Λ (old M Λ)) .second ∧
    ∀ σ, WinsWith M Λ (old M Λ) .second σ →
      ∀ t ∈ rankIn M κ, ¬ Def M (Params {t}) (strategyZ σ) := by
  have k := o.card.1
  have g := old_game m.1 k
  have l := o.limit m.1
  have r := hod_second m u k l
  refine ⟨g.1,g.2,r.1,r.2.1,?_⟩
  intro σ w t j
  obtain ⟨i,a⟩ := rankIn_iff.mp j
  have b := l.succ_lt a
  have h := rank_def m.1 (o.low m.1 b)
  exact avoids_parameters m k l w (od_iff.mpr h)
    (small_of_short m.1 o h.1 (short_level m o p b)) (rankIn_iff.mpr ⟨i,Order.lt_succ _⟩)

end
end CanonicalContinuum.OwnMoves
