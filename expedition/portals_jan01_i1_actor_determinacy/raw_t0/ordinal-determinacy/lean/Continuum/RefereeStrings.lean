import Continuum.RefereeExtensions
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

def strings (M K : Z) := (space M (prod K (natZ 2))).sep fun p =>
  ∃ i ∈ K, IsFunc i (natZ 2) p

theorem string_iff (o : K.IsOrdinal) :
    p ∈ strings M K ↔ p ∈ M ∧ ∃ i ∈ K, IsFunc i (natZ 2) p := by
  constructor
  · intro h
    obtain ⟨d,f⟩ := mem_sep.mp h
    exact ⟨(mem_inter.mp d).2,f⟩
  rintro ⟨a,i,r,t⟩
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,a⟩,_,r,t⟩
  intro z d
  obtain ⟨_,j,_,v,rfl⟩ := mem_prod.mp (t.1 d)
  exact pair_mem_prod.mpr ⟨o.isTransitive _ r j,v⟩

theorem strings_in (m : ModelsZF M) (k : K ∈ M) : strings M K ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ i ∈ v (some 0), IsFunc i (v (some 1)) (v none)) := by firstOrder
  have b := natZ_mem m 2
  exact e.sep m (m.power _ (m.product k b)) ![K,natZ 2] (by intro i; fin_cases i; exact k; exact b)

theorem string_bound (m : ModelsZF M) (k : K ∈ M)
    (s : SmallAt M K omegaZ) (x : Play (Letter (strings M K))) (h : playZ x ∈ M) :
    ∃ z ∈ K, ∀ n, ∀ i ∈ K, IsFunc i (natZ 2) (x n).val → i ∈ z := by
  let R := filterPairs (prod omegaZ K) fun n i =>
    ∃ p ∈ strings M K, pair n p ∈ playZ x ∧ IsFunc i (natZ 2) p
  let u := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
    ∃ p ∈ v (u 0), pair (v (some none)) p ∈ v (u 1) ∧ IsFunc (v none) (v (u 2)) p) := by
    firstOrder
  have r : R ∈ M := Long.filter_in m (m.product m.omega_mem k) e
    (i := ![strings M K,playZ x,natZ 2]) (by
      intro i; fin_cases i; exact strings_in m k; exact h; exact natZ_mem m 2) (fun _ _ _ => Iff.rfl)
  have a : UniqueValues R := by
    intro n i j p q
    obtain ⟨_,_,_,t,f⟩ := pair_filterPairs.mp p
    obtain ⟨_,_,_,v,g⟩ := pair_filterPairs.mp q
    obtain rfl := isFunc_unique (play_isFunc x) t v
    exact equal_length f g
  obtain ⟨_,j,w⟩ := s _ r a
  exact ⟨_,j,fun n _ i d => w _ (natZ_in_omega n) _ i (pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,i⟩,_,(x n).property,(at_nat x n).mpr rfl,d⟩)⟩

end
end CanonicalContinuum.RefereePlay
