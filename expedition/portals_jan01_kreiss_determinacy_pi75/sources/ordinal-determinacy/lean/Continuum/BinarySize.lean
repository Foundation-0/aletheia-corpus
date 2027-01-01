import Continuum.CardinalLists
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

theorem singletons (w : Columns.Ready M γ ε) :
    Lists M (Binary.conditions M Γ E₀) E₀ := by
  let U := filterPairs (prod (Binary.conditions M Γ E₀) E₀) (fun p j =>
    pair (pair ∅ j) (natZ 0) ∈ p ∧ ∀ x ∈ p, ∀ y ∈ p, x = y)
  have m := w.model
  have a : U ∈ M := by
    let c := fun i : Fin 2 => some (some (some i))
    have d : Expressible (fun _ (v : Forcing.Three (Fin 2) → Z) =>
        pair (pair (v (c 0)) (v none)) (v (c 1)) ∈ v (some none) ∧
          ∀ x ∈ v (some none), ∀ y ∈ v (some none), x = y) :=
      Expressible.conj (Limit.pair_link _ _ _ _) (by firstOrder)
    have h : InModel M ![∅,natZ 0] := by intro k; fin_cases k; exact m.empty; exact natZ_mem m 0
    exact Long.filter_in m (m.product (Binary.base w).order.conditions w.height)
      d h (fun _ _ _ => Iff.rfl)
  refine ⟨U,a,?_,?_⟩
  · intro p i j t s
    obtain ⟨_,r,u⟩ := pair_filterPairs.mp t
    exact (pair_inj.mp (pair_inj.mp (u _ r _ (pair_filterPairs.mp s).2.1)).1).2
  intro j l
  have b : (∅ : Z) ∈ Γ := by
    simpa using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans w.infinite)
  have p := Binary.add w (Binary.top w).1 b l (natZ_lt.mpr (show 0 < 2 by decide))
    (fun ⟨_,e⟩ => notMem_empty _ e)
  refine ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,l⟩,mem_insert _ _,?_⟩⟩
  intro x t y z
  exact ((mem_insert_iff.mp t).resolve_right (notMem_empty _)).trans
    ((mem_insert_iff.mp z).resolve_right (notMem_empty _)).symm

theorem all_ranks (w : Columns.Ready M δ ε) (l : Rows.Level V₁ ε)
    (g : GenericRow M δ ε G) : Lists V₁ E₀ (rankIn M ε) := by
  have n := w.base.zf g
  have t : Lists V₁ (prod E₀ E₀) (rankIn M ε) := by
    refine ⟨_,n.union _ (w.base.generic_mem g),w.unique g,?_⟩
    intro x h
    obtain ⟨v,r⟩ := rankIn_iff.mp h
    have b := l.cardinal.limit n l.infinite.le
    have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr (b.succ_lt r)
    obtain ⟨i,k,e⟩ := w.hit w.limit (Ordinal.omega0_pos.trans w.infinite) w.cardinal
      g u v (.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ x.rank)))
    exact ⟨_,pair_mem_prod.mpr ⟨sub w.below.le k,u⟩,e⟩
  have a := l.cardinal.1
  exact (packing n l.cardinal l.infinite.le).2.chain t n a (n.product a a)
    (w.base.ground g (w.model.rank_mem w.height))

theorem forcing_size (d₀ : Double M N (extension N H) γ δ ε) (g : GenericRow N δ ε H) :
    EqualSize (extension N H) E₀ (Binary.conditions (extension N H) Γ E₀) := by
  obtain ⟨_,_,e,_,_,_,_,h,_⟩ := d₀.arithmetic
  have w := d₀.ready
  have a := all_ranks d₀.second.ready e g
  apply shorten w.model (Binary.base w).order.conditions e.cardinal _ (singletons w)
  refine a.adjust (fun _ i => i) ?_
  intro p k
  have r := order_rank w.model e w.below k
  rw [h] at k
  exact rankIn_iff.mpr ⟨(Binary.member.mp k).1,r⟩

end
end CanonicalContinuum.Arithmetic
