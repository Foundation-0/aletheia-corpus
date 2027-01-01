import Continuum.LabelContinue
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

theorem prefix_eq {x y : Play (Letter K)}
    (e : posZ (prefixAt x n) = posZ (prefixAt y n)) (i : l ≤ n) :
    prefixAt x l = prefixAt y l := by
  rw [← Search.prefix_take x i,← Search.prefix_take y i,posZ_injective e]

theorem entry_eq {x y : Play (Letter K)}
    (e : posZ (prefixAt x n) = posZ (prefixAt y n)) (i : l < n) : x l = y l := by
  have h : pair (natZ l) (y l).val ∈ posZ (prefixAt x n) := by
    rw [e]; exact (Match.history_mem _ _ _).mpr ⟨l,i,rfl⟩
  exact Subtype.ext (read_prefix h)

theorem complete (m : ModelsZF M) (dc : Forcing.DC M) (k : K ∈ M)
    (i : 0 < n) (s : Before T w .second xs rs n) :
    ∃ (x : Play (Letter K)) (r : Play (Letter b₀)), playZ x ∈ M ∧ playZ r ∈ M ∧
      w.Transcript .second x r ∧ (∀ l < n, x l = xs l) ∧ (∀ l ≤ n, r l = rs l) := by
  have t : Line M K b₀ n (lineAt xs rs n) :=
    ⟨_,position m k _,_,position m w.states _,rfl,Match.history _ _,Match.history _ _⟩
  obtain ⟨x,r,h,j,e,u⟩ := from_line (w := w) m dc k i t
  obtain ⟨a,b⟩ := pair_inj.mp e
  have q (l) (w : l ≤ n) : r l = rs l := entry_eq b.symm (Nat.lt_succ_of_le w)
  have z (l) (w : l < n) : x l = xs l := entry_eq a.symm w
  refine ⟨_,_,h,j,⟨(q _ (Nat.zero_le n)).trans s.1,?_⟩,z,q⟩
  intro l
  rcases lt_or_ge l n with d|v
  · rw [q (l+1) d,z l d,q l d.le,prefix_eq a.symm d.le]
    exact ⟨fun v => ((s.2 _ d).1 v).1,(s.2 _ d).2⟩
  exact u l v

theorem prior (s : Before T w .second xs rs n) (i : l ≤ n) : Before T w .second xs rs l :=
  ⟨s.1,fun _ j => s.2 _ (j.trans_le i)⟩

theorem respects (m : ModelsZF M) (dc : Forcing.DC M) (k : K ∈ M)
    (win : w.Wins .second (OwnMoves.payoff M K X)) (s : Before T w .second xs rs n)
    (i : l < n) (v : turn l = .second) (g : ∀ j < l, Good xs j) : Good xs l := by
  obtain ⟨x,r,h,j,u,p,_⟩ := complete m dc k (Nat.zero_lt_succ l) (prior s i)
  have t := win x h r j u
  by_contra e
  apply t
  refine mem_sep.mpr ⟨all_sequences x h,.inl ⟨_,natZ_in_omega l,(right_iff m l).mpr v,?_,?_⟩⟩
  · intro q
    apply e
    intro a b
    rw [← p a (by omega),← p l (by omega)]
    exact (sound_iff _).mp q a b
  intro a b
  obtain ⟨z,c,rfl⟩ := natZ_cases b
  apply (sound_iff z).mpr
  intro y d
  rw [p y (by omega),p z (by omega)]
  exact g z c y d

end
end CanonicalContinuum.Labels
