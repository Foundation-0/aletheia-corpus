import Continuum.LabelChoice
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

theorem fixed_zfc (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal) :
    ModelsZFC (Fixed M x) := by
  have v := fixed_model m i o
  refine ⟨v,?_⟩
  intro A a h
  let F := filterPairs (prod A (⋃₀ A)) (Pick M x)
  have b := v.union _ a
  have q : F ⊆ prod A (⋃₀ A) := by unfold F filterPairs; exact sep_subset
  have d : Def M (Params {x}) x := parameter i (.inr (mem_singleton.mpr rfl))
  have r : Def M (Params {x}) F := Parameters.pairs m (Parameters.definable m a)
    (Parameters.definable m b)
    ((Pred.of_code m (pick_code none (some none) (some (some ())))).fix d)
  have e : F ∈ Fixed M x := Parameters.introduce m (m.sing i) r
    (fun _ j => v.trans _ (v.product a b) (q j))
  refine ⟨F,e,isFunc_iff.mpr ⟨q,?_,?_⟩,fun _ _ _ k => (pair_filterPairs.mp k).2.1⟩
  · exact fun _ _ _ p t => pick_unique m (pair_filterPairs.mp p).2 (pair_filterPairs.mp t).2
  intro y j
  obtain ⟨z,p⟩ := pick_exists m i (v.trans _ a j) (h y j)
  have l := mem_sUnion_of_mem p.1 j
  exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,l⟩,p⟩⟩

theorem in_fixed (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal)
    (k : Λ ∈ M) :
    Def M (Params {x}) (RefereePlay.table M (Fixed M x) Λ) := by
  exact payoff_def m k (defined_target m k (Parameters.definable m (seed m i o)))

theorem absent (m : ModelsZF M) (i : x ∈ M) (o : ∀ y ∈ x, y.IsOrdinal)
    (a : Star.AD M) :
    ∃ A ∈ Inner M x, A ⊆ omegaZ ∧ A ∉ Fixed M x := by
  obtain ⟨_,j,p,t⟩ := TailGame.ByChoice.missing_real m a (fixed_zfc m i o) Parameters.sub
  have r := Parameters.real_sets_in m
  exact ⟨_,mono (T := Ext M x) m (fun _ k => mem_insert_of_mem _ k)
    (Parameters.trans m _ r (Parameters.reals_sub m (in_space.mpr ⟨p,j⟩))),p,t⟩

end
end CanonicalContinuum.Labels
