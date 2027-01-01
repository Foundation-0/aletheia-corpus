import Continuum.OwnLegal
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

def old (M K : Z) := (sequences M K).sep fun x =>
  x ∈ HOD M ∧ ∀ i ∈ omegaZ, SoundAt K x i

theorem old_iff (m : ModelsZF M) :
    playZ x₁ ∈ old M K ↔ playZ x₁ ∈ HOD M ∧ Increasing x₁ := by
  rw [old,mem_sep,legal_iff]
  exact ⟨And.right,fun h => ⟨all_sequences x₁ (Parameters.sub (by
    rw [Parameters.hod m]; exact h.1)),h⟩⟩

theorem old_od (m : ModelsZF M) (a : Λ ∈ M) : OD M (old M Λ) := by
  have h := sequences_def m a
  have b : Class M IsOrdinal (HOD M) := by
    rw [← Parameters.hod m]
    exact Parameters.description m (Def.empty m)
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v (some 0), SoundAt (v (some 1)) (v none) i) := by
    unfold SoundAt
    firstOrder
  have d := (Pred.of_code (T := IsOrdinal) m e).constants (f := ![omegaZ,Λ]) (by
    intro i; fin_cases i
    · exact parameter m.omega_mem (isOrdinal_toZFSet _)
    exact parameter a (isOrdinal_toZFSet _))
  apply od_iff.mpr
  apply Class.capture m _ h.1 (by unfold old; exact sep_subset)
  exact (h.members.conj (b.conj d)).change (fun _ _ => by rw [old,mem_sep]; rfl)

theorem old_game (m : ModelsZF M) (a : Λ ∈ M) :
    IsPayoff M Λ (payoff M Λ (old M Λ)) ∧ OD M (payoff M Λ (old M Λ)) :=
  defined m a (old_od m a)

theorem same_reply (f : Follows seat σ₁ x₁) (g : Follows seat σ₁ x₂)
    (e : ∀ i < n, turn i ≠ seat → x₁ i = x₂ i) (v : turn n = seat) :
    x₁ n = x₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [f _ v,g _ v]
    apply congrArg σ₁
    apply congrArg List.ofFn
    funext i
    by_cases k : turn i.val = seat
    · exact ih i.val i.isLt (fun j a => e _ (a.trans i.isLt)) k
    exact e _ i.isLt k

end
end CanonicalContinuum.OwnMoves
