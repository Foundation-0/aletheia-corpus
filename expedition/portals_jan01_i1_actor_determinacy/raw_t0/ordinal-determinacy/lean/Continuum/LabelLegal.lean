import Continuum.LabelComplete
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

def LegalBlock (T : Z) (w : Weak.Program M K) :=
  ∃ (x : Play (Letter K)) (r : Play (Letter w.state)), playZ x ∈ M ∧ playZ r ∈ M ∧
    ∃ n, turn n = .second ∧ Before T w .second x r n ∧
      (∀ j < n, Good x j) ∧ ∀ y ∈ w.ask (prefixAt x n) (r n), ¬ Def M (Params T) y

theorem legal_so_far (m : ModelsZF M) (dc : Forcing.DC M) (k : K ∈ M)
    (win : w.Wins .second (OwnMoves.payoff M K X)) (s : Before T w .second xs rs n)
    (h : playZ xs ∈ OwnMoves.payoff M K X) : ∀ j < n, Good xs j := by
  rcases (mem_sep.mp h).2 with ⟨_,i,t,z,p⟩|⟨a,_⟩
  · obtain ⟨l,rfl⟩ := omegaZ_cases i
    have q (j) (v : j < l) : Good xs j := (sound_iff _).mp (p _ (natZ_lt.mpr v))
    have y : n ≤ l := by
      by_contra! b
      exact z ((sound_iff _).mpr (respects m dc k win s b ((right_iff m _).mp t) q))
    exact fun _ i => q _ (i.trans_le y)
  exact fun j _ => (sound_iff _).mp (a _ (natZ_in_omega j))

theorem legal_disjoint (m : ModelsZF M) (dc : Forcing.DC M) (t : T ∈ I₀) (k : K ∈ I₀)
    (a : K.Nonempty) (d : Def M π w.code)
    (win : w.Wins .second (OwnMoves.payoff M K X))
    (z : ¬ Weak.Can I₀ K (OwnMoves.payoff I₀ K X) .second) : LegalBlock T w := by
  obtain ⟨v⟩ := translate m t k a d
  by_contra bad
  apply z
  refine ⟨v.program,?_⟩
  intro x i r j p h
  have u := compose_play m m.omega_mem (Parameters.sub v.program.states) w.states
    v.read v.graph r (Parameters.sub j)
  have q := (mem_sep.mp h).2
  have y : playZ x ∈ OwnMoves.payoff M K X := by
    unfold OwnMoves.payoff
    exact mem_sep.mpr ⟨all_sequences x (Parameters.sub i),
      (shared_scores (Parameters.model m (Parameters.definable m t)) m).mp q⟩
  have e (n) : Before T w .second x (v.read ∘ r) n := by
    induction n with
    | zero => exact ⟨(congrArg v.read p.1).trans v.initial,fun i q => (Nat.not_lt_zero _ q).elim⟩
    | succ n ih =>
      refine ⟨ih.1,?_⟩
      intro b h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with q|rfl
      · exact ih.2 _ q
      refine ⟨?_,fun e => congrArg v.read ((p.2 _).2 e)⟩
      intro g
      have l : Available T w (prefixAt x b) (v.read (r b)) := by
        by_contra f
        exact bad ⟨x,_,Parameters.sub i,u,_,g,ih,legal_so_far m dc (Parameters.sub k) win ih y,
          fun _ j c => f ⟨_,j,c⟩⟩
      exact ⟨v.next _ _ l _ _ ((p.2 b).1 g),Referee.pair_def m (v.names _)
        (Parameters.definable m (Parameters.trans m _ k (x b).property))⟩
  exact win x (Parameters.sub i) _ u ⟨(e 0).1,fun n =>
    ⟨fun a => (((e (n+1)).2 _ (Nat.lt_succ_self _)).1 a).1,
      ((e (n+1)).2 _ (Nat.lt_succ_self _)).2⟩⟩ y

end
end CanonicalContinuum.Labels
