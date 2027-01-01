import Foundations.VectorCollection

/-! Closure points for a definable ordinal relation decreasing in the
first argument. Each step bounds all earlier entries simultaneously. -/
namespace UniversalDet.Foundations.Closing
noncomputable section
open ZFSet Recurrence Search.Code.Listing Iteration
variable {M X F I H x y z : Z} {α β : Ord} {R : Rule}

def Total (R : Rule) (M X F : Z) :=
  ∀ α : Ord, α.toZFSet ∈ M → ∃ β > α, β.toZFSet ∈ M ∧ R M X F α.toZFSet β.toZFSet

def Down (R : Rule) (M X F : Z) :=
  ∀ {a b c : Ord}, a ≤ b → R M X F b.toZFSet c.toZFSet → R M X F a.toZFSet c.toZFSet

def Good (R : Rule) (M z i H y : Z) :=
  OrdinalTest y ∧ ∃ X ∈ M, ∃ F ∈ M, ∃ d ∈ M, ∃ p ∈ M,
    z = pair p d ∧ p = pair X F ∧ d ∈ y ∧
    ∀ k ∈ i, ∀ x ∈ M, pair k x ∈ H → OrdinalTest x → x ∈ y ∧ R M X F x y

def rule (R : Rule) : Rule := fun M z i H y =>
  Good R M z i H y ∧ ∀ x ∈ y, ¬ Good R M z i H x

theorem good_code (c : Code R) : Code (Good R) := by
  intro ι z i h y
  unfold Good
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  iterate 4 apply Expressible.bound
  iterate 3
    apply Expressible.conj
    · firstOrder
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl
  · unfold OrdinalTest
    firstOrder
  apply Expressible.conj
  · firstOrder
  apply c

theorem code (c : Code R) : Code (rule R) := by
  intro ι z i h y
  unfold rule
  apply Expressible.conj (good_code c _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.neg
  apply good_code c

theorem least (m : ModelsZF M) (h : ∃ y ∈ M, Good R M z I H y) :
    ∃! y, y ∈ M ∧ rule R M z I H y := by
  obtain ⟨y,⟨hy,g⟩,l⟩ := ZFSet.mem_wf.has_min {y | y ∈ M ∧ Good R M z I H y} h
  have k : rule R M z I H y := ⟨g,fun _ e a => l _ ⟨m.trans _ hy e,a⟩ e⟩
  refine ⟨y,⟨hy,k⟩,?_⟩
  rintro x ⟨_,r⟩
  rcases Arena.compare (ordinal_iff.mp r.1.1) (ordinal_iff.mp g.1) with lt|eq|lt
  · exact (k.2 _ lt r.1).elim
  · exact eq
  exact (r.2 _ lt g).elim

theorem rank_entry {i : Z} (e : pair i x ∈ H) : x.rank < H.rank :=
  ((rank_lt_of_mem (show x ∈ ({i,x} : Z) from mem_pair.mpr (.inr rfl))).trans
    (rank_lt_of_mem (show ({i,x} : Z) ∈ pair i x by simp [pair]))).trans (rank_lt_of_mem e)

def input (X F : Z) (α : Ord) := pair (pair X F) α.toZFSet

theorem advance (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (hi : α.toZFSet ∈ M)
    (tot : Total R M X F) (dn : Down R M X F) (hh : H ∈ M) :
    ∃! y, y ∈ M ∧ rule R M (input X F α) I H y := by
  have h : (max α H.rank).toZFSet ∈ M := by
    rcases le_total α H.rank with l|l
    · rw [max_eq_right l]; exact m.rankOrdinal hh
    rw [max_eq_left l]; exact hi
  obtain ⟨b,l,hb,k⟩ := tot _ h
  apply least m
  refine ⟨_,hb,ordinal_iff.mpr (isOrdinal_toZFSet b),_,hx,_,hf,_,hi,_,m.ordered hx hf,rfl,rfl,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left _ _).trans_lt l),?_⟩
  intro i _ x _ e o
  have t := (rank_entry e).trans_le (le_max_right α _)
  rw [← (ordinal_iff.mp o).toZFSet_rank_eq]
  exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (t.trans l),dn t.le k⟩

end
end UniversalDet.Foundations.Closing
