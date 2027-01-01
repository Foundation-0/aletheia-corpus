import Continuum.RefereeRegular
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

theorem closed_omega (b : Base M P R) (a : P.Nonempty) (c : LiteralClosed M P R) :
    OrdinalClosed M P R Ordinal.omega0 := by
  intro α h F i f d
  rcases h.eq_or_lt with rfl|l
  · obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
    have step (n : ℕ) : relates R (x (n+1)).val (x n).val :=
      d _ (natZ_in_omega _) _ (natZ_lt.mpr (Nat.lt_succ_self n)) _ (x _).property _
        (x n).property ((at_nat x _).mpr rfl) ((at_nat x n).mpr rfl)
    obtain ⟨_,j,t⟩ := c x i step
    refine ⟨_,j,?_⟩
    intro n u y _ e
    obtain ⟨k,rfl⟩ := omegaZ_cases u
    obtain rfl := (at_nat x k).mp e
    exact t k
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp l
  cases n with
  | zero =>
    obtain ⟨_,v⟩ := a
    refine ⟨_,v,?_⟩
    intro z j
    obtain ⟨_,w,_⟩ := natZ_cases (n := 0) j
    omega
  | succ n =>
    obtain ⟨_,v,e⟩ := (isFunc_iff.mp f).2.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))
    refine ⟨_,v,?_⟩
    intro z j y w r
    obtain ⟨l,u,rfl⟩ := natZ_cases (n := n+1) j
    rcases (Nat.lt_succ_iff.mp u).eq_or_lt with rfl|q
    · obtain rfl := isFunc_unique f e r
      exact b.reflexive w
    exact d _ (natZ_lt.mpr (Nat.lt_succ_self n)) _ (natZ_lt.mpr q) _ v _ w e r

def Step (I V : Z) := ∃ P R G, Base I P R ∧ LiteralClosed I P R ∧ Generic I P R G ∧
  V = extension I G

theorem Step.preserved (p : Step I V) (d : HistoryDC I Ordinal.omega0) :
    ModelsZF V ∧ I ⊆ V ∧ OldPlays I V ∧ HistoryDC V Ordinal.omega0 ∧
    ∀ F ∈ V, IsFunc omegaZ I F → F ∈ I := by
  obtain ⟨_,_,_,b,c,g,rfl⟩ := p
  obtain ⟨_,a⟩ := g.nonempty
  have u := closed_omega b ⟨_,g.cond _ a⟩ c
  exact ⟨b.zf g,b.ground g,
    fun _ h x i => no_lists_bounded b b.model.omega_mem h d u g i (play_isFunc x),
    preserve_history b g b.model.omega_mem d u,
    fun _ i f => no_lists b b.model.omega_mem d u g i f⟩

theorem two_steps (m : ModelsZF I) (d : Forcing.DC I) (p : Step I V) (q : Step V W) :
    I ⊆ W ∧ OldPlays I W ∧ ∀ F ∈ W, IsFunc omegaZ I F → F ∈ I := by
  obtain ⟨_,s,a,h,u⟩ := p.preserved (Limit.Runs.omega_dc m d)
  obtain ⟨_,t,b,_,v⟩ := q.preserved h
  exact ⟨fun _ r => t (s r),fun _ k x i => a _ k x (b _ (s k) x i),
    fun _ i f => u _ (v _ i (widen s f)) f⟩

end
end CanonicalContinuum.RefereePlay
