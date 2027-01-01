import Erdos1183.TerminalColumnNear
import Erdos1183.TerminalMultiplicity

/-! Multiplicity transfer through the incidence-column lattice.
A sparse support test may be applied to the generated poset with
its own width and weights, independently of the initial width. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset Columns
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {D : Neighbourhood} {wt : α → ℕ} {K : IdealKey α} {E G : Finset (Finset α)}
variable {q P N w t k a R : ℕ} {S : Finset ℕ}

def RankInput (D : Neighbourhood) (S : Finset ℕ) (q i R : ℕ) (β : Type*)
    [PartialOrder β] [DecidableEq β] [Fintype β] : Prop :=
  ∀ T ⊆ S, ∀ y ∈ S, (∀ x ∈ T, D.Near q i ((x : ℤ)-y)) →
    ∀ (u : β → ℕ) (b : ℕ), (∀ x, 0 < u x) →
      (∀ I, IsIdeal I → b+weight u I ∈ T) → ∀ z, (rankFamily u z).card ≤ R

def FibreInput (D : Neighbourhood) (S : Finset ℕ) (q i R : ℕ) (α : Type*)
    [DecidableEq α] [Fintype α] : Prop :=
  ∀ E : Finset (Finset α), D.RankInput S q i R ↥(active E)

theorem OrderedRank.column_count (h : D.OrderedRank wt K E P N t)
    (hq : ∀ a, 0 < a → a ≤ P → a ∣ q) (hw : WidthLE α w)
    (hp : D.PairNear wt E q (pairRadius N)) (hE : E.Nonempty)
    (hpos : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hr : D.RankInput S q (latticeRadius w N) R ↥(active E)) : E.card ≤ R := by
  let b := a + weight wt (block E ∅)
  let u := colWeight wt E
  let T := S.filter fun x : ℕ => D.Near q (latticeRadius w N) ((x : ℤ)-((a+t:ℕ):ℤ))
  have ht : ∀ U, IsIdeal U → b+weight u U ∈ T := by
    intro U hi
    have hm : b+weight u U = a+weight wt (expand U) := by
      rw [expand_weight wt hi,← Nat.add_assoc]
    rw [hm]
    refine mem_filter.mpr ⟨hs _ (expand_ideal h.ideal U),?_⟩
    rw [Nat.cast_add,Nat.cast_add,show (a:ℤ)+weight wt (expand U)-(a+t) =
      (weight wt (expand U) : ℤ)-t by ring]
    exact h.near_rank hq hw hp hE U
  obtain ⟨I,hI⟩ := hE
  have hy := hs _ (h.ideal _ hI)
  rw [h.rank _ hI] at hy
  have hb := hr T (filter_subset _ _) (a+t) hy (fun _ hx => (mem_filter.mp hx).2)
    u b (colWeight_pos hpos) ht (t-weight wt (block E ∅))
  refine le_trans ?_ hb
  apply card_le_card_of_injOn (realize E)
  · intro I hi
    refine mem_filter.mpr ⟨mem_ideals.mpr (realize_ideal E I),?_⟩
    have he := expand_weight wt (realize_ideal E I)
    rw [expand_realize hi,h.rank _ hi] at he
    unfold u
    omega
  · intro I hi J hj he
    exact (expand_realize hi).symm.trans ((congrArg expand he).trans (expand_realize hj))

def fibreCost (k R : ℕ) := (k*k*k*R)^(2^(2*(k*k*k)))

theorem Guard.fibre_count (h : D.Guard S k) (hk : 0 < k)
    (hpos : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q) (hw : WidthLE α w)
    (hr : D.FibreInput S q (latticeRadius w (D.errorSize k)) R α) (t : ℕ) :
    (rankFamily wt t).card ≤ fibreCost k R := by
  by_cases hn : (rankFamily wt t).Nonempty
  · obtain ⟨K⟩ := ideal_key α
    obtain ⟨G,_,hG,hc,ho,hp⟩ := h.cluster hk hpos hs hq K hn
      (fun _ hm => mem_ideals.mp (mem_filter.mp hm).1) (fun _ hm => (mem_filter.mp hm).2)
    exact hc.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (ho.column_count hq hw hp hG hpos hs (hr G))) _)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

end Erdos1183.Terminal.Neighbourhood
