import Continuum.AfterBlock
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

theorem rank_bound (m : ModelsZF M) (w : Rows.Level M ε) (a : A ∈ M)
    (s : SmallDomain M ε (A : Set Z)) (h : ∀ x ∈ A, x.rank < ε) :
    A.rank < ε := by
  have k := w.cardinal.1
  have l := w.cardinal.limit m w.infinite.le
  by_cases ne : A.Nonempty
  · obtain ⟨α,d,T,t,u,c⟩ := s
    have i := low m k d
    obtain ⟨F,f,g,b⟩ := Columns.total m i a ne t u c
    let H := filterPairs (prod A E₀) (RankIs M)
    have r : H ∈ M := Long.filter_in m (m.product a k)
      (rank_is (some none) none) (i := Fin.elim0) (fun j => Fin.elim0 j) (fun _ _ _ => Iff.rfl)
    have p (x) (z : x ∈ A) : pair x x.rank.toZFSet ∈ H := by
      have v := m.trans _ a z
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,Ordinal.toZFSet_mem_toZFSet_iff.mpr (h x z)⟩,
        (rankIs_iff m v (m.rankOrdinal v)).mpr rfl⟩
    have q : IsFunc A E₀ H := by
      refine ⟨by unfold H filterPairs; exact sep_subset,?_⟩
      intro x z
      refine ⟨_,p x z,?_⟩
      intro y v
      obtain ⟨e,g⟩ := pair_filterPairs.mp v
      exact (rankIs_iff m (m.trans _ a z) (m.trans _ k (pair_mem_prod.mp e).2)).mp g
    obtain ⟨β,j,t⟩ := w.regular _ d _ (m.compose_mem i a k f r) (compose_function g q)
    refine lt_of_le_of_lt (rank_le_iff.mpr ?_) (l.succ_lt j)
    intro x z
    obtain ⟨y,v,e⟩ := b x z
    have o := t y v _ (pair_mem_compose.mpr ⟨v,Ordinal.toZFSet_mem_toZFSet_iff.mpr (h x z),
      x,z,e,p x z⟩)
    exact Order.lt_succ_iff.mpr (Ordinal.toZFSet_subset_toZFSet_iff.mp o)
  have e : A = ∅ := by ext x; exact ⟨fun t => (ne ⟨_,t⟩).elim,by simp⟩
  rw [e,rank_empty]
  exact Ordinal.omega0_pos.trans w.infinite

theorem cell_rank (l : Order.IsSuccLimit ε) (s : x.rank < ε) (t : y.rank < ε) :
    (pair x y).rank < ε := by
  unfold pair
  rw [rank_pair,rank_singleton,rank_pair]
  exact max_lt (l.succ_lt (l.succ_lt s))
    (l.succ_lt (max_lt (l.succ_lt s) (l.succ_lt t)))

theorem order_rank (m : ModelsZF M) (w : Rows.Level M ε) (u : γ < ε)
    (a : p ∈ Binary.conditions M Γ E₀) : p.rank < ε := by
  obtain ⟨k,r,_,α,d,h⟩ := Binary.member.mp a
  apply rank_bound m w k ⟨α,d.trans u,h⟩
  intro x b
  obtain ⟨i,f,j,g,rfl⟩ := mem_prod.mp (r b)
  obtain ⟨y,q,z,s,rfl⟩ := mem_prod.mp f
  have l := w.cardinal.limit m w.infinite.le
  have o (α : UniversalDet.Ord) (v : α ≤ ε) (x : Z) (b : x ∈ α.toZFSet) : x.rank < ε :=
    (rank_lt_of_mem b).trans_le ((Ordinal.rank_toZFSet α).trans_le v)
  exact cell_rank l (cell_rank l (o γ u.le _ q) (o ε le_rfl _ s))
    ((rank_lt_of_mem g).trans (o _ w.infinite.le _ (natZ_in_omega 2)))

end
end CanonicalContinuum.Arithmetic
