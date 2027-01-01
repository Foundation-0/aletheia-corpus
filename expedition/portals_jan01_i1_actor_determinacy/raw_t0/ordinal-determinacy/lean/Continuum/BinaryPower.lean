import Continuum.GenericSplit
namespace CanonicalContinuum.Binary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


def row (M I U b j : Z) := I.sep fun i => Cell M U i j b

def Column (M I U b j X : Z) :=
  ∀ i ∈ M, i ∈ X ↔ i ∈ I ∧ Cell M U i j b

def graph (M I J U b : Z) :=
  filterPairs (prod J (Matrix.space M I)) (Column M I U b)

theorem column_code (i u b j x : ι) :
    Expressible (fun M v => Column M (v i) (v u) (v b) (v j) (v x)) := by
  unfold Column Cell; firstOrder

theorem column_mem (m : ModelsZF M) (k : I ∈ M) (u : U ∈ M) (e : b ∈ M) (x : j ∈ M) :
    row M I U b j ∈ M := by
  have l : Expressible (fun M (v : Option (Fin 3) → Z) =>
      Cell M (v (some 0)) (v none) (v (some 1)) (v (some 2))) := by
    unfold Cell; firstOrder
  exact l.sep m k ![U,j,b] (by intro i; fin_cases i; exact u; exact x; exact e)

theorem column_iff (m : ModelsZF M) (k : I ∈ M) (x : X ∈ M) :
    Column M I U b j X ↔ X = row M I U b j := by
  constructor
  · intro c
    ext i
    exact ⟨fun d => mem_sep.mpr ((c i (m.trans _ x d)).mp d),
      fun d => (c i (m.trans _ k (mem_sep.mp d).1)).mpr (mem_sep.mp d)⟩
  rintro rfl i _
  exact mem_sep

theorem graph_mem (m : ModelsZF M) (k : I ∈ M) (l : J ∈ M) (u : U ∈ M) (e : b ∈ M) :
    graph M I J U b ∈ M := by
  let c := fun i : Fin 3 => some (some (some i))
  have d : InModel M ![I,U,b] := by intro i; fin_cases i; exact k; exact u; exact e
  exact Long.filter_in m (m.product l (m.power _ k))
    (column_code (c 0) (c 1) (c 2) (some none) none) d (fun _ _ _ => Iff.rfl)

theorem graph_func (m : ModelsZF M) (k : I ∈ M) (l : J ∈ M) (u : U ∈ M) (e : b ∈ M) :
    IsFunc J (Matrix.space M I) (graph M I J U b) := by
  refine ⟨?_,fun j t => ?_⟩
  · unfold graph filterPairs
    exact sep_subset
  have d := column_mem m k u e (m.trans _ l t)
  refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,in_space.mpr ⟨?_,d⟩⟩,
    (column_iff m k d).mpr rfl⟩,?_⟩
  · unfold row
    exact sep_subset
  intro y r
  obtain ⟨a,h⟩ := pair_filterPairs.mp r
  exact (column_iff m k (in_space.mp (pair_mem_prod.mp a).2).2).mp h

include w

theorem large (g : Forcing.Generic M P₀ R₀ G) :
    Diagram.Blocks.LargePower V₁ Γ E₀ := by
  have z := base w
  have m := z.zf g
  have k := z.ground g w.row
  have l := z.ground g w.height
  have u := m.union _ (z.generic_mem g)
  have e := natZ_mem m 1
  refine ⟨_,graph_mem m k l u e,graph_func m k l u e,?_⟩
  intro x a y b X h t
  by_contra ne
  obtain ⟨i,j,o,d⟩ := generic_split w g a b ne
  have v := m.trans _ k j
  have r := ((pair_filterPairs.mp t).2 i v).mpr ⟨j,(cell_iff m v (m.trans _ l b)).mpr d⟩
  have s := (cell_iff m v (m.trans _ l a)).mp (((pair_filterPairs.mp h).2 i v).mp r).2
  have eq := union_unique g o s
  have c := natZ_lt.mpr (show 0 < 1 by decide)
  rw [eq] at c
  exact (lt_irrefl 1) (natZ_lt.mp c)

end
end CanonicalContinuum.Binary
