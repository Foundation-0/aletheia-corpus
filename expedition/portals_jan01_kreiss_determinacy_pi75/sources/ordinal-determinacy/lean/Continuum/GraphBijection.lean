import Continuum.SmallBijection
namespace CanonicalContinuum.Arithmetic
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

open CanonicalContinuum.ChainCondition

open CanonicalContinuum.Diagram.Blocks

theorem constants (m : ModelsZF M) (a : Γ ∈ M) (z : 0 < γ) :
    Lists M (SmallGraphs M Γ) Γ := by
  let H := filterPairs (prod (SmallGraphs M Γ) Γ) (fun F i => IsFunc i Γ F)
  have w := graphs_mem m a
  have d : Expressible (fun _ (v : Forcing.Three (Fin 1) → Z) =>
      IsFunc (v none) (v (some (some (some 0)))) (v (some none))) := by firstOrder
  have k : H ∈ M := Long.filter_in m (m.product w a) d (i := fun _ => Γ)
    (fun _ => a) (fun _ _ _ => Iff.rfl)
  refine ⟨H,k,fun {_ _ _} r s => equal_length (pair_filterPairs.mp r).2
    (pair_filterPairs.mp s).2,?_⟩
  intro i b
  have o := isOrdinal_toZFSet γ
  have j := o.isTransitive _ b
  have t : (∅ : Z) ∈ Γ := by simpa using Ordinal.toZFSet_mem_toZFSet_iff.mpr z
  let F := prod i ({∅} : Z)
  have q : ({∅} : Z) ∈ M := by simpa using m.pair _ m.empty _ m.empty
  have h : IsFunc i Γ F := by
    constructor
    · intro x h
      obtain ⟨y,c,k,u,rfl⟩ := mem_prod.mp h
      exact pair_mem_prod.mpr ⟨c,by rwa [mem_singleton.mp u]⟩
    exact fun _ r => ⟨∅,pair_mem_prod.mpr ⟨r,mem_singleton.mpr rfl⟩,
      fun _ s => mem_singleton.mp (pair_mem_prod.mp s).2⟩
  have p : F ∈ SmallGraphs M Γ :=
    mem_sep.mpr ⟨in_histories j (m.product (m.trans _ a b) q) h,i,b,h⟩
  exact ⟨F,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,b⟩,h⟩⟩

theorem graphs_size (m : ModelsZF M) (c : CardinalIn M γ) (z : 0 < γ)
    (d : HistoryDC M γ) (p : Lists M Γ (SmallGraphs M Γ)) :
    EqualSize M Γ (SmallGraphs M Γ) := by
  have a := c.1
  have v := constants m a z
  have b := graphs_mem m a
  have h : Collapse.Size M (SmallGraphs M Γ) γ :=
    ⟨a,p,fun _ l r => (r.chain v m (low m a l) b a).contra m c l⟩
  obtain ⟨_,_,_,u⟩ := v
  obtain ⟨i,k,_⟩ := u _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr z)
  exact equal_size m d h b ⟨i,k⟩

theorem Double.sizes (w : Double M N V γ δ ε) :
    EqualSize V Γ (SmallGraphs V Γ) ∧ EqualSize V Θ (Matrix.space V Γ) := by
  obtain ⟨a,_,b,c,_,_,s,_,_,t,_⟩ := w.arithmetic
  have m := w.second.tgt
  exact ⟨graphs_size m a.cardinal (Ordinal.omega0_pos.trans a.infinite)
    (b.dc _ w.ready.below) s,
    power_size m a.cardinal.1 (b.dc _ w.second.ready.below) c t⟩

end
end CanonicalContinuum.Arithmetic
