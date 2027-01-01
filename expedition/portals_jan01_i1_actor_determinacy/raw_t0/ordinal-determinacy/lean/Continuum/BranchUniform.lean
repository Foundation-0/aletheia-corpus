import Continuum.BranchTree
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ
variable {f₀ : Z → Play (Letter K)}
local notation "ww" => space M omegaZ
local notation "s₁" => natZ 1


theorem limit_bit {p : Play (Letter S)} {a : ℕ → Z} (v : ∀ n, (p n).val = pair (natZ n) (a n))
    (r : ∀ n, a n ∈ re) (n : ℕ) :
    natZ n ∈ limitBits M S (playZ p) ↔ natZ n ∈ a (n+1) := by
  constructor
  · intro h
    obtain ⟨_,_,_,j,_,_,q,_,_,e,t⟩ := mem_sep.mp h
    obtain rfl := (succ_iff _ _).mp j
    obtain rfl := (at_nat p _).mp t
    exact (pair_inj.mp ((v _).symm.trans e)).2.symm ▸ q
  intro h
  exact mem_sep.mpr ⟨natZ_in_omega _,_,natZ_in_omega _,(succ_iff n _).mpr rfl,_,r _,h,
    _,(p _).property,v _,(at_nat _ _).mpr rfl⟩

theorem uniform (m : ModelsZFC M) (y : Y ∈ M) (g : G ∈ M) (u : U ∈ M)
    (cover : ∀ A ∈ re, ∃ n : ℕ, GoodAt re Y G U (natZ n) A) :
    ∃ n : ℕ, ∀ A ∈ re, GoodAt re Y G U (natZ n) A := by
  by_contra q
  let S := bad M Y G U
  have s : S ∈ M := bad_in m.1 y g u
  have em : ∅ ∈ re := in_space.mpr ⟨fun _ j => (notMem_empty _ j).elim,m.1.empty⟩
  have b : pair (natZ 0) ∅ ∈ S := by
    apply (bad_iff em).mpr
    rintro ⟨_,i,t⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    exact q ⟨n,fun A a => t A a (links_iff.mpr fun _ h => (Nat.not_lt_zero _ h).elim)⟩
  obtain ⟨p,h,j,t⟩ := dc_zfc m _ s _ (tree_in m.1 s) (fun _ => tree_total m.1) ⟨_,b⟩
  choose i _ a r e using fun n => mem_prod.mp (mem_sep.mp (p n).property).1
  have d (n) : i n = natZ n := by
    induction n with
    | zero => exact (pair_inj.mp ((e 0).symm.trans (congrArg Subtype.val j))).1
    | succ n ih =>
      have l := (pair_filterPairs.mp (t n)).2
      rw [e n,ih,e (n+1)] at l
      exact (split_read l).1
  have v (n) : (p n).val = pair (natZ n) (a n) := by rw [e,d]
  have w (n) : Agree (a n) (a (n+1)) n := by
    have l := (pair_filterPairs.mp (t n)).2
    rw [v,v] at l
    exact (split_read l).2
  let D := limitBits M S (playZ p)
  have f (n) : Agree D (a n) n := by
    induction n with
    | zero => exact fun _ g => (Nat.not_lt_zero _ g).elim
    | succ n ih =>
      intro i l
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with x|rfl
      · exact (ih.trans (w n)) _ x
      exact limit_bit v r _
  obtain ⟨n,H,z,l⟩ := cover D (limit_in m.1 s h)
  have b₀ := (p n).property
  rw [v] at b₀
  apply (bad_iff (r n)).mp b₀
  refine ⟨_,natZ_in_omega n,?_⟩
  intro A _ x
  refine ⟨_,z,?_⟩
  intro B a t
  exact l _ a (links_iff.mpr (((f n).trans (links_iff.mp x)).trans (links_iff.mp t)))

end
end CanonicalContinuum.Branches
