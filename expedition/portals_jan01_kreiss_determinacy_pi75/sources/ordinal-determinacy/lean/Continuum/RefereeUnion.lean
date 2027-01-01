import Continuum.RefereeStrings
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
open UniversalDet.Search.Code.Collapse
local notation "Γ" => γ.toZFSet
local notation "𝟚" => natZ 2
local notation "St" => strings M K

theorem string_union (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (s : SmallAt M K omegaZ) (x : Play (Letter (strings M K))) (h : playZ x ∈ M)
    (d : ∀ n, (x n).val ⊆ (x (n+1)).val) :
    ∃ p ∈ St, ∀ n, (x n).val ⊆ p := by
  let Y := (prod K 𝟚).sep fun a => ∃ n ∈ omegaZ, ∃ p ∈ St, pair n p ∈ playZ x ∧ a ∈ p
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ n ∈ v (some 0), ∃ p ∈ v (some 1), pair n p ∈ v (some 2) ∧ v none ∈ p) := by firstOrder
  have y : Y ∈ M := e.sep m (m.product k (natZ_mem m 2)) ![omegaZ,St,playZ x]
    (by intro i; fin_cases i; exact m.omega_mem; exact strings_in m k; exact h)
  have sub (n) : (x n).val ⊆ Y := by
    intro a i
    have b := (mem_powerset.mp (mem_inter.mp (mem_sep.mp (x n).property).1).1) i
    exact mem_sep.mpr ⟨b,_,natZ_in_omega n,_,(x n).property,(at_nat x n).mpr rfl,i⟩
  have at_x {a} (i : a ∈ Y) : ∃ n, a ∈ (x n).val := by
    obtain ⟨_,_,u,_,_,p,q⟩ := mem_sep.mp i
    obtain ⟨n,rfl⟩ := omegaZ_cases u
    obtain rfl := (at_nat x n).mp p
    exact ⟨n,q⟩
  choose f i a using fun n => ((string_iff o).mp (x n).property).2
  obtain ⟨_,j,b⟩ := string_bound m k s x h
  obtain ⟨z,u,c,l⟩ := minimal o (fun z => ∀ n, f n ⊆ z)
    ⟨_,j,fun n => (o.mem j).isTransitive _ (b n _ (i n) (a n))⟩
  have inc {n t} (q : n ≤ t) : (x n).val ⊆ (x t).val := by
    induction t,q using Nat.le_induction with
    | base => exact fun _ p => p
    | succ t _ ih => exact fun _ p => d t (ih p)
  have uv : UniqueValues Y := by
    intro i p q g r
    obtain ⟨n,v⟩ := at_x g
    obtain ⟨t,w⟩ := at_x r
    exact isFunc_unique (a (max n t)) (inc (le_max_left _ _) v) (inc (le_max_right _ _) w)
  refine ⟨Y,(string_iff o).mpr ⟨y,_,u,?_,?_⟩,sub⟩
  · intro p r
    obtain ⟨n,v⟩ := at_x r
    obtain ⟨_,g,_,w,rfl⟩ := mem_prod.mp ((a n).1 v)
    exact pair_mem_prod.mpr ⟨c n g,w⟩
  intro t q
  have r := o.isTransitive _ u q
  have w : ∃ n, t ∈ f n := by
    by_contra! bad
    have g := l t r (by
      intro n
      rcases (o.mem (i n)).mem_trichotomous (o.mem r) with v|v|v
      · exact (o.mem r).isTransitive _ v
      · exact fun _ p => v ▸ p
      exact (bad n v).elim)
    exact mem_irrefl _ ((g.resolve_left (mem_asymm q)) ▸ q)
  obtain ⟨n,v⟩ := w
  obtain ⟨_,p,_⟩ := (a n).2 t v
  exact ⟨_,sub n p,fun _ e => uv e (sub n p)⟩

end
end CanonicalContinuum.RefereePlay
