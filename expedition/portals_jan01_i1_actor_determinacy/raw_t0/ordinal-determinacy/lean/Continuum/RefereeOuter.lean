import Continuum.RefereeSubclub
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

theorem restrict_program {seat : Seat} (m : ModelsZF M) (v : ModelsZF V)
    (s : M ⊆ V) {u : Weak.Program V K} (h : u.code ∈ M)
    (y : u.Wins seat (game V K X)) : Weak.Can M K (game M K X) seat := by
  have t := snd_in m.trans h
  let p : Weak.Program M K :=
    ⟨u.state,u.start,u.rule,fst_in m.trans h,snd_in m.trans t,u.total⟩
  refine ⟨p,?_⟩
  intro x a r i l
  have d := y x (s a) r (s i) l
  have j : playZ x ∈ game M K X ↔ playZ x ∈ game V K X := by
    unfold OwnMoves.payoff
    rw [mem_sep,mem_sep]
    exact and_congr (iff_of_true (all_sequences _ a) (all_sequences _ (s a))) (shared_scores m v)
  cases seat
  · exact j.mpr d
  exact fun e => d (j.mp e)

theorem meets (d : ModelsZFC D) (b : Omega.Big D κ) (m : ModelsZF W) (p : D ⊆ W)
    (v : CoversMaps D W κ) : MeetsClubs W (target D Λ) κ := by
  intro C c
  obtain ⟨_,a,s⟩ := subclub d b m (p b.card.1) v c
  obtain ⟨x,h,t,q⟩ := extract_sequence d b.card.1 (isOrdinal_toZFSet _) a.mem a.sub
    (club_infinite (b.limit d.1) a)
  exact ⟨_,p h,target_iff.mpr ⟨h,t⟩,t,fun n => s (q n)⟩

theorem undetermined (d : ModelsZFC D) (b : Omega.Big D κ) (m : ModelsZFC W)
    (j : Omega.Big W κ) (p : D ⊆ W) (v : CoversMaps D W κ)
    (h : A ∈ W) (a : A ⊆ omegaZ) (r : A ∉ D) :
    ¬ WinnerIn W Λ (game W Λ (target D Λ)) := by
  exact fun t => t.elim
    (missing m j.card.1 (j.limit m.1) d.1 (d.1.trans _ (target_in d.1 b.card.1)) h a r)
    (regular_no_second m j (meets d b m.1 p v))

theorem inner (m : ModelsZF I) (v : ModelsZFC W) (s : I ⊆ W) (e : OldPlays I W)
    (k : K ∈ I) (h : ¬ WinnerIn W K (game W K X)) :
    ¬ Weak.Determined I K (game I K X) := by
  intro t
  have p := t.outer v s e k
  rw [same_game m v.1 (no_extra s e k)] at p
  exact h p

end
end CanonicalContinuum.RefereePlay
