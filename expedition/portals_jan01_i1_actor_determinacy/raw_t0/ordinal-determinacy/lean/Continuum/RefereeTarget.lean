import Continuum.RefereeCode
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

def target (D K : Z) := (sequences D K).sep fun F => ∀ i ∈ omegaZ, SoundAt K F i

theorem target_in (d : ModelsZF D) (k : K ∈ D) : target D K ∈ D := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v (some 0), SoundAt (v (some 1)) (v none) i) := by unfold SoundAt; firstOrder
  exact e.sep d (sequences_in d k) ![omegaZ,K] (by intro i; fin_cases i; exact d.omega_mem; exact k)

theorem target_iff : playZ x₁ ∈ target D K ↔ playZ x₁ ∈ D ∧ Increasing x₁ := by
  rw [target,mem_sep,legal_iff]
  exact ⟨fun h => ⟨(mem_inter.mp (mem_sep.mp h.1).1).2,h.2⟩,fun h => ⟨all_sequences _ h.1,h.2⟩⟩

theorem valid (m : ModelsZF M) (k : K ∈ M) (x : X ∈ M) : IsPayoff M K (game M K X) := by
  have e : Expressible (fun Y (v : Option (Fin 4) → Z) =>
      Scores Y (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none)) :=
    scores_code _ _ _ _ _
  exact ⟨e.sep m (sequences_in m k) ![omegaZ,natZ 0,K,X] (by
    intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0; exact k; exact x),
    fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩

theorem same_game (m : ModelsZF M) (v : ModelsZF V) (e : sequences M K = sequences V K) :
    game M K X = game V K X := by
  unfold OwnMoves.payoff
  rw [e]
  ext z
  rw [mem_sep,mem_sep]
  apply and_congr_right
  intro h
  obtain ⟨_,_,rfl⟩ := as_play h
  exact shared_scores m v

theorem no_extra (p : M ⊆ V) (h : OldPlays M V) (k : K ∈ M) :
    sequences M K = sequences V K := by
  ext z
  constructor
  · intro t
    obtain ⟨x,u,rfl⟩ := as_play t
    exact all_sequences x (p u)
  intro t
  obtain ⟨x,u,rfl⟩ := as_play t
  exact all_sequences x (h _ k x u)

theorem second (m : ModelsZF M) (dc : Forcing.DC M) (k : K ∈ M)
    (o : K.IsOrdinal) (l : Limit.NoLast K) (d : ModelsZF D) (p : X ⊆ D)
    (x : X ∈ M) (h : A ∈ M) (a : A ⊆ omegaZ) (r : A ∉ D) (u : Weak.Universal M) :
    Weak.Can M K (game M K X) .second := by
  obtain ⟨_,j,_⟩ := l.1
  exact (u _ k ⟨_,j⟩ _ (valid m k x)).resolve_left (no_first m dc k o l d p h a r)

end
end CanonicalContinuum.RefereePlay
