import Continuum.Note317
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

def own (x : Play (Letter K)) : Play (Letter K) := fun n => x (2*n)

def EvenPart (M w o K F H : Z) := IsFunc w K H ∧
  ∀ i ∈ w, ∀ j ∈ w, Doubling M w o i j → ∀ x ∈ K, pair i x ∈ H → pair j x ∈ F

def Scores (M w o K X F : Z) := Forfeit M w o K F ∨
  (∀ i ∈ w, SoundAt K F i) ∧ ∃ H ∈ X, EvenPart M w o K F H

def payoff (M K X : Z) := (sequences M K).sep (Scores M w₀ o₀ K X)

theorem scores_code (w o k x f : ι) :
    Expressible (fun M v => Scores M (v w) (v o) (v k) (v x) (v f)) := by
  unfold Scores
  apply Expressible.disj
  · unfold Forfeit RightTurn Doubling Succ SoundAt; firstOrder
  apply Expressible.conj
  · unfold SoundAt; firstOrder
  unfold EvenPart Doubling
  firstOrder

theorem part_iff (m : ModelsZF M) : EvenPart M w₀ o₀ K (playZ x₁) H ↔ H = playZ (own x₁) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨y,rfl⟩ := isFunc_iff_play.mp a
    apply congrArg playZ
    funext i
    exact Subtype.ext ((at_nat x₁ (2*i)).mp (b _ (natZ_in_omega i) _ (natZ_in_omega _)
      ((doubling_iff m _ _).mpr rfl) _ (y i).property ((at_nat y i).mpr rfl))).symm
  rintro rfl
  refine ⟨play_isFunc _,?_⟩
  intro i a j _ v x _ w
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain rfl := (doubling_iff m n _).mp v
  exact (at_nat x₁ (2*n)).mpr ((at_nat (own x₁) n).mp w)

theorem defined (m : ModelsZF M) (k : Λ ∈ M) (x : OD M X) :
    IsPayoff M Λ (payoff M Λ X) ∧ OD M (payoff M Λ X) := by
  have d := sequences_def m k
  have e : Expressible (fun M (v : Option (Fin 5) → Z) =>
      v none ∈ v (some 0) ∧ Scores M (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) :=
    (Expressible.member _ _).conj (scores_code _ _ _ _ _)
  have a : Def M IsOrdinal (payoff M Λ X) := by
    apply Def.subsets m d (show payoff M Λ X ⊆ sequences M Λ from sep_subset)
      e ![sequences M Λ,w₀,o₀,Λ,X]
    · intro i; fin_cases i
      · exact d
      · exact parameter m.omega_mem (isOrdinal_toZFSet _)
      · exact parameter (natZ_mem m 0) ((isOrdinal_toZFSet Ω₀).mem (natZ_in_omega 0))
      · exact parameter k (isOrdinal_toZFSet _)
      exact od_iff.mp x
    exact fun _ _ => by rw [payoff,mem_sep]; rfl
  exact ⟨⟨a.1,fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩,od_iff.mpr a⟩

end
end CanonicalContinuum.OwnMoves
