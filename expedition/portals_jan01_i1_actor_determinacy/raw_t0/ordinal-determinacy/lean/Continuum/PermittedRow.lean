import Continuum.SameBinary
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
open CanonicalContinuum.Diagram.Blocks

def GenericRow (M : Z) (γ δ : UniversalDet.Ord) (G : Z) :=
  Forcing.Generic M (Columns.order M γ δ) (reverse (Columns.order M γ δ)) G

structure Row (M N : Z) (γ δ : UniversalDet.Ord) : Prop extends ShortLists M N γ where
  ready : Ready M γ δ
  level : Rows.Level N δ
  covers : ∀ X ∈ rankIn M δ, Lists N γ.toZFSet X

theorem row (m : ModelsZF M) (c : (M : Set Z).Countable)
    (l : Rows.Level M γ) (a : Θ ∈ M) (r : Seed.Permit M Γ Θ) (g : GenericRow M γ δ G) :
    Row M V₁ γ δ := by
  obtain ⟨d,_,_,t⟩ := (Seed.permit_iff m c l.cardinal.1
    (Ordinal.omega0_pos.trans l.infinite) a).mp r
  have w := l.ready m a d
  have v := w.base.zf g
  refine ⟨⟨m,v,fun _ k => w.base.ground g k,fun _ h _ i z => w.old g h i z⟩,
    w,t _ g,?_⟩
  intro X h
  by_cases n : X.Nonempty
  · obtain ⟨F,f,q⟩ := w.cover g h n
    exact ⟨F,f,isFunc_unique q.1,q.2⟩
  exact (Lists.idle v (w.base.ground g w.row)).adjust (fun _ i => i) (fun _ i => (n ⟨_,i⟩).elim)

namespace Row
variable (w : Row M N γ δ)
include w

theorem advance : Next N γ δ := by
  have r := w.ready
  refine ⟨w.level.cardinal.1,fun t => t.contra w.tgt w.level.cardinal r.below,?_⟩
  intro β b
  exact w.covers _ (rankIn_iff.mpr
    ⟨w.src.trans _ r.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr b),
      (Ordinal.rank_toZFSet β).trans_lt b⟩)

theorem high : Order.IsSuccLimit δ :=
  w.level.cardinal.limit w.tgt w.level.infinite.le

theorem graphs : Lists N Γ (SmallGraphs N Γ) := by
  have r := w.ready
  rw [w.toShortLists.graphs le_rfl r.row]
  apply w.covers
  refine rankIn_iff.mpr ⟨graphs_mem w.src r.row,?_⟩
  have s : SmallGraphs M Γ ⊆ (prod Γ Γ).powerset :=
    fun _ i => (mem_inter.mp (mem_sep.mp i).1).1
  apply (rank_mono s).trans_lt
  rw [rank_powerset]
  have a := (Ordinal.rank_toZFSet γ).trans_lt r.below
  exact w.high.succ_lt (rank_prod_lt w.high a a)

theorem power (h : α < γ) : Lists N Γ (Matrix.space N A₀) := by
  have r := w.ready
  rw [w.toShortLists.power r.row h]
  apply w.covers
  refine rankIn_iff.mpr ⟨w.src.power _ (w.src.trans _ r.row
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)),?_⟩
  have s : Matrix.space M A₀ ⊆ (A₀).powerset := fun _ i => (mem_inter.mp i).1
  apply (rank_mono s).trans_lt
  rw [rank_powerset,Ordinal.rank_toZFSet]
  exact (Order.succ_le_iff.mpr h).trans_lt r.below

theorem keeps : Rows.Level N γ := by
  have r := w.ready
  exact ⟨r.infinite,w.cardinal le_rfl r.cardinal,(w.regular le_rfl r.row).mp r.regular,
    fun _ i => w.level.dc _ (i.trans r.below)⟩

end Row

end
end CanonicalContinuum.Arithmetic
