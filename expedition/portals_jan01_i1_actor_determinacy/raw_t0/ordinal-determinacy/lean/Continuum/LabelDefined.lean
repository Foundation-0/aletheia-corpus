import Continuum.LabelLegal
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
open CanonicalContinuum.RefereePlay
variable {xs : Play (Letter K)} {rs : Play (Letter w.state)}
local notation "S₀" => Positions M w.state

theorem defined_program {seat : Seat} {σ : Z → Prop} (m : ModelsZF M)
    (o : ∀ x : Z, x.IsOrdinal → σ x) (v : Def M σ K) (a : Def M σ A)
    (c : Weak.Can M K A seat) :
    ∃ p : Weak.Program M K, Def M σ p.code ∧ p.Wins seat A := by
  obtain ⟨α,k,t⟩ := Referee.stock m v.1 c
  have u := (rank_def m k).enlarge o
  let w : Weak.Program M K := ⟨Referee.states seat M K A (rankIn M α),
    ⟨o₀,(Referee.state_iff m u.1).mpr (.inl rfl)⟩,Referee.scripts seat M K A (rankIn M α),
    (Referee.states_def m o v a u seat).1,(Referee.scripts_def m o v a u seat).1,
      Referee.total_request m v.1 u.1 t⟩
  refine ⟨w,Referee.pair_def m (Referee.states_def m o v a u seat)
    (Referee.pair_def m (Referee.zero_def m o) (Referee.scripts_def m o v a u seat)),?_⟩
  intro x j z b d
  exact Referee.legal_win (seat := seat) (A := A) (z₀ := fun i => (z i).val) m v.1 u.1 j b
    ⟨congrArg Subtype.val d.1,fun n => (d.2 n).1,fun n i => congrArg Subtype.val ((d.2 n).2 i)⟩

theorem payoff_def (m : ModelsZF M) (k : Λ ∈ M) (x : Def M π X) :
    Def M π (OwnMoves.payoff M Λ X) := by
  have d := (sequences_def m k).enlarge (U := Params T) (fun _ h => .inl h)
  have e : Expressible (fun M (v : Option (Fin 5) → Z) =>
      v none ∈ v (some 0) ∧ Scores M (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) :=
    (Expressible.member _ _).conj (scores_code _ _ _ _ _)
  apply Def.subsets m d (show OwnMoves.payoff M Λ X ⊆ sequences M Λ from sep_subset)
    e ![sequences M Λ,w₀,o₀,Λ,X]
  · intro i; fin_cases i
    · exact d
    · exact parameter m.omega_mem (.inl (isOrdinal_toZFSet _))
    · exact Parameters.number m 0
    · exact parameter k (.inl (isOrdinal_toZFSet _))
    exact x
  exact fun _ _ => by rw [OwnMoves.payoff,mem_sep]; rfl

theorem defined_target (m : ModelsZF M) (k : Λ ∈ M) (d : Def M π U) :
    Def M π (target (Parameters.hereditary M U) Λ) := by
  let D := Parameters.hereditary M U
  have a := (sequences_def m k).enlarge (U := Params T) (fun _ h => .inl h)
  have b := Parameters.description m d
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v (some 0), SoundAt (v (some 1)) (v none) i) := by unfold SoundAt; firstOrder
  have v := (Pred.of_code (T := Params T) m e).constants (f := ![omegaZ,Λ]) (by
    intro i; fin_cases i
    · exact parameter m.omega_mem (.inl (isOrdinal_toZFSet _))
    exact parameter k (.inl (isOrdinal_toZFSet _)))
  have s : target D Λ ⊆ sequences M Λ := by
    intro z u
    obtain ⟨x,h,rfl⟩ := as_play (mem_sep.mp u).1
    exact all_sequences _ (Parameters.sub h)
  apply Class.capture m _ a.1 s
  apply (a.members.conj (b.conj v)).change
  intro r _
  let z := r ()
  change (z ∈ sequences M Λ ∧ z ∈ D ∧ ∀ i ∈ w₀, SoundAt Λ z i) ↔ z ∈ target D Λ
  clear_value z
  constructor
  · rintro ⟨j,l,t⟩
    obtain ⟨x,_,rfl⟩ := as_play j
    exact target_iff.mpr ⟨l,legal_iff.mp t⟩
  intro y
  obtain ⟨x,h,rfl⟩ := as_play (mem_sep.mp y).1
  exact ⟨s y,h,(mem_sep.mp y).2⟩

end
end CanonicalContinuum.Labels
