import Erdos1183.TerminalOrient
import Erdos1183.TerminalNet

/-! Comparing a pair of equal-rank ideals with their projections onto
the extreme differences. Corrections outside the selected endpoint
side have cardinal at most twice the one-sided error. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {wt : α → ℕ}
variable {I J X L R V : Finset α} {K : IdealKey α} {E : Finset (Finset α)}

theorem weight_split (wt : α → ℕ) (I J : Finset α) :
    weight wt (I ∩ J) + weight wt (I \ J) = weight wt I := sum_inter_add_sum_sdiff _ _ _

theorem weight_gap (wt : α → ℕ) (I J : Finset α) :
    (weight wt I : ℤ)-weight wt J = (weight wt (I \ J) : ℤ)-weight wt (J \ I) := by
  have h := weight_split wt I J
  have h' := weight_split wt J I
  rw [inter_comm] at h'
  omega

theorem weight_project_gap (wt : α → ℕ) (I J X : Finset α) :
    (weight wt (I \ J) : ℤ) =
      ((weight wt (I ∩ X) : ℤ)-weight wt (J ∩ X))+weight wt ((I \ J) \ X)+
      weight wt ((J \ I) ∩ X) := by
  have he : ∀ I J : Finset α, (I ∩ X) \ (J ∩ X) = (I \ J) ∩ X := by
    intro A B
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  have h := weight_gap wt (I ∩ X) (J ∩ X)
  rw [he,he] at h
  have := weight_split wt (I \ J) X
  omega

structure Tracks (V I J X : Finset α) : Prop where
  inside : ∀ x ∈ V, x ∈ I \ J → x ∈ X
  outside : ∀ x ∈ V, x ∈ J \ I → x ∉ X

structure Ends (K : IdealKey α) (E : Finset (Finset α)) (L R : Finset α) : Prop where
  left : L ∈ E
  right : R ∈ E
  min : ∀ I ∈ E, K.idx L ≤ K.idx I
  max : ∀ I ∈ E, K.idx I ≤ K.idx R

omit [DecidableEq α] in
theorem exists_ends (K : IdealKey α) (hn : E.Nonempty) : ∃ L R, Ends K E L R := by
  obtain ⟨L,hl,hlo⟩ := exists_min_image E K.idx hn
  obtain ⟨R,hr,hhi⟩ := exists_max_image E K.idx hn
  exact ⟨L,R,hl,hr,hlo,hhi⟩

theorem Ends.track (he : Ends K E L R) (ho : Oriented K E V)
    (hi : I ∈ E) (hj : J ∈ E) (hle : K.idx I ≤ K.idx J) :
    Tracks V I J (L \ R) ∧ Tracks V J I (R \ L) := by
  have h1 : ∀ x ∈ V, x ∈ I \ J → x ∈ L \ R := by
    intro x hx hm
    obtain ⟨hI,hJ⟩ := mem_sdiff.mp hm
    have hf := (ho x hx).resolve_left fun h => hJ (h _ hi _ hj hle hI)
    exact mem_sdiff.mpr ⟨hf _ he.left _ hi (he.min _ hi) hI,
      fun hR => hJ (hf _ hj _ he.right (he.max _ hj) hR)⟩
  have h2 : ∀ x ∈ V, x ∈ J \ I → x ∈ R \ L := by
    intro x hx hm
    obtain ⟨hJ,hI⟩ := mem_sdiff.mp hm
    have hf := (ho x hx).resolve_right fun h => hI (h _ hi _ hj hle hJ)
    exact mem_sdiff.mpr ⟨hf _ hj _ he.right (he.max _ hj) hJ,
      fun hL => hI (hf _ he.left _ hi (he.min _ hi) hL)⟩
  exact ⟨⟨h1,fun _ hx hm hn => (mem_sdiff.mp (h2 _ hx hm)).2 (mem_sdiff.mp hn).1⟩,
    ⟨h2,fun _ hx hm hn => (mem_sdiff.mp (h1 _ hx hm)).2 (mem_sdiff.mp hn).1⟩⟩

namespace Neighbourhood

variable [Fintype α] {D : Neighbourhood} {q P N : ℕ}

def pairRadius (N : ℕ) := 4+2*(2*N)+2*N

theorem projection_near (hq : ∀ a, 0 < a → a ≤ P → a ∣ q)
    (ht : Tracks (D.visible wt P) I J X)
    (hbase : D.Near q 4 ((weight wt (I ∩ X) : ℤ)-weight wt (J ∩ X)))
    (h1 : ((I \ J) \ X).card ≤ 2*N) (h2 : ((J \ I) ∩ X).card ≤ N) :
    D.Near q (pairRadius N) (weight wt (I \ J)) := by
  have h1' : ∀ x ∈ (I \ J) \ X, D.Small P (wt x) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun h => hn (ht.inside x (mem_visible.mpr h) hx)
  have h2' : ∀ x ∈ (J \ I) ∩ X, D.Small P (wt x) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_inter.mp hx
    exact Classical.byContradiction fun h => ht.outside x (mem_visible.mpr h) hx hn
  rw [weight_project_gap wt I J X]
  exact (hbase.add (small_weight hq h1' h1)).add (small_weight hq h2' h2)

end Neighbourhood
end Erdos1183.Terminal
