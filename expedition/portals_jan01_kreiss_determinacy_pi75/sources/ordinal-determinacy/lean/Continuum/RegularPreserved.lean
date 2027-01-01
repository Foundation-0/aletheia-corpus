import Continuum.RowAnswers
namespace CanonicalContinuum.ChainCondition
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

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

def bounds (A I P F : Z) := filterPairs (prod A I) (Bound P I F)

theorem bounds_mem (m : ModelsZF M) (a : A ∈ M) (i : I ∈ M) (p : P ∈ M) (f : F ∈ M) :
    bounds A I P F ∈ M := by
  let c := fun j : Fin 3 => some (some (some j))
  have d : Expressible (fun _ (v : Forcing.Three (Fin 3) → Z) =>
      Bound (v (c 0)) (v (c 1)) (v (c 2)) (v (some none)) (v none)) := by
    unfold Bound
    iterate 2 apply Expressible.boundedAll
    exact Expressible.impl (Limit.pair_link _ _ _ _) (by firstOrder)
  have e : InModel M ![P,I,F] := by intro j; fin_cases j; exact p; exact i; exact f
  exact Long.filter_in m (m.product a i) d e (fun _ _ _ => Iff.rfl)

namespace Control
variable (w : Control M P R δ)
include w

theorem regular (l : δ ≤ κ) (k : Rows.Level M κ) (g : Forcing.Generic M P R G) :
    RegularBound V₁ κ := by
  intro α d f u h
  have b := w.base
  have m := b.model
  have i := k.cardinal.1
  have a := low m i d
  obtain ⟨F,v,r,s⟩ := Limit.decisions b w.count g a i u (isFunc_unique h)
  have ex : ∀ x ∈ α.toZFSet, ∃ y, pair x y ∈ bounds α.toZFSet Λ P F := by
    intro x t
    obtain ⟨y,j,o⟩ := w.one l k v r a t
    exact ⟨y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨t,j⟩,o⟩⟩
  have c := short_choice m i k.dc
  obtain ⟨T,t,q,z⟩ := c α d _ i _ (bounds_mem m a i b.order.conditions v)
    (by unfold bounds filterPairs; exact sep_subset) ex
  obtain ⟨β,y,j⟩ := k.regular _ d T t q
  refine ⟨β,y,?_⟩
  intro x o b g
  obtain ⟨u,h₁,_⟩ := q.2 _ o
  have e := (pair_mem_prod.mp (h.1 g)).2
  obtain ⟨p,y,w⟩ := s x o b e g
  have v := (pair_filterPairs.mp (z h₁)).2 b e p y w
  exact (isOrdinal_toZFSet β).isTransitive _ (j x o u h₁ v)

theorem cardinal (l : δ ≤ κ) (k : Rows.Level M κ) (g : Forcing.Generic M P R G) :
    CardinalIn V₁ κ :=
  Rows.cardinal (w.base.ground g k.cardinal.1) (k.cardinal.limit w.base.model k.infinite.le)
    (w.regular l k g)

theorem next (l : δ ≤ κ) (k : Rows.Level M κ) (g : Forcing.Generic M P R G)
    (a : A₀ ∈ M) (r : Next M α κ) : Next V₁ α κ :=
  ⟨w.base.ground g r.mem,
    fun t => t.contra (w.base.zf g) (w.cardinal l k g) (r.above w.base.model a),
    fun _ h => Gap.enlarge (r.small _ h) (fun _ x => w.base.ground g x)⟩

end Control

end
end CanonicalContinuum.ChainCondition
