import Continuum.LabelBound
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

theorem components {σ : Z → Prop} (m : ModelsZF M) (a : Def M σ (pair x y)) :
    Def M σ x ∧ Def M σ y := by
  have p := fst_in m.trans a.1
  have q := snd_in m.trans a.1
  constructor
  · have e : Expressible (fun M (v : Option (Fin 1) → Z) =>
        ∃ y ∈ M, v (some 0) = pair (v none) y) := by firstOrder
    refine Def.by_unique m p e (fun _ => pair x y) (fun _ => a) ?_
    intro z _
    exact ⟨fun ⟨_,_,h⟩ => (pair_inj.mp h).1.symm,by rintro rfl; exact ⟨_,q,rfl⟩⟩
  have e : Expressible (fun M (v : Option (Fin 1) → Z) =>
      ∃ x ∈ M, v (some 0) = pair x (v none)) := by firstOrder
  refine Def.by_unique m q e (fun _ => pair x y) (fun _ => a) ?_
  intro z _
  exact ⟨fun ⟨_,_,h⟩ => (pair_inj.mp h).2.symm,by rintro rfl; exact ⟨_,p,rfl⟩⟩

structure Codes (M T X B : Z) (φ : Letter B → Letter X) : Prop where
  small : B ∈ Parameters.hereditary M T
  graph : Def M (Params T) (letterZ φ)
  range : ∀ x : Letter X, Def M (Params T) x.val ↔ ∃ y : Letter B, φ y = x

theorem codebook (m : ModelsZF M) (t : T ∈ I₀) (a : Def M π X) :
    ∃ B, ∃ φ : Letter B → Letter X, Codes M T X B φ := by
  obtain ⟨A,b,r⟩ := label_set m t a.1
  let B := A.sep fun y => ∃ x ∈ X, Reads M x y
  have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
      v none ∈ v (some 0) ∧ ∃ x ∈ v (some 1), Reads M x (v none)) := by
    exact (Expressible.member _ _).conj (Expressible.bounded _ (reads_code _ _))
  have d : Def M π B := Def.subsets m (Parameters.definable m b)
    (show B ⊆ A from sep_subset) e ![A,X] (by
      intro i; fin_cases i; exact Parameters.definable m b; exact a)
    (fun _ _ => by unfold B; rw [mem_sep]; rfl)
  have i : B ∈ I₀ := Parameters.introduce m (Parameters.sub t) d
    (fun _ p => Parameters.trans m _ b (mem_sep.mp p).1)
  have have_one (y : Letter B) : ∃ x : Letter X, Reads M x.val y.val := by
    obtain ⟨_,h,g⟩ := (mem_sep.mp y.property).2
    exact ⟨⟨_,h⟩,g⟩
  choose φ g using have_one
  have u : letterZ φ = filterPairs (prod B X) (fun y x => Reads M x y) := by
    ext z
    constructor
    · intro j
      obtain ⟨y,rfl⟩ := mem_range.mp j
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y.property,(φ y).property⟩,g y⟩
    intro j
    have p : z ∈ prod B X := sep_subset j
    obtain ⟨_,h,_,l,rfl⟩ := mem_prod.mp p
    exact (letterZ_at φ ⟨_,h⟩ _).mpr
      (unique m (g _) (pair_filterPairs.mp j).2 (m.trans _ a.1 l))
  refine ⟨B,φ,i,?_,?_⟩
  · rw [u]
    exact Parameters.pairs m d a (Pred.of_code m (reads_code _ _))
  intro x
  constructor
  · intro h
    obtain ⟨y,v,w⟩ := (r _ x.property).mp h
    have j : y ∈ B := mem_sep.mpr ⟨v,_,x.property,w⟩
    exact ⟨⟨_,j⟩,Subtype.ext (unique m (g _) w (m.trans _ a.1 x.property))⟩
  rintro ⟨y,rfl⟩
  exact (r _ (φ y).property).mpr ⟨_,(mem_sep.mp y.property).1,g y⟩

end
end CanonicalContinuum.Labels
