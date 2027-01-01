import Continuum.SmallTrace
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G

/-- All approximations are taken inside the proposed lower model. -/
def Approximated (M V : Z) (κ : UniversalDet.Ord) :=
  ∀ x ∈ V, x ⊆ M → (∀ A ∈ M, Short M κ A → x ∩ A ∈ M) → x ∈ M

theorem approximated (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (l : Short M κ P) : Approximated M V₁ κ := by
  intro x v a' k'
  by_contra n
  have r' := Successor.old_ordinal o ((o.zf g).rankOrdinal v)
  have sub : x ⊆ rankIn M x.rank :=
    fun _ i' => rankIn_iff.mpr ⟨a' i',rank_lt_of_mem i'⟩
  obtain ⟨A,h,_,⟨F,j',f'⟩,b'⟩ := trace m o g (m.1.rank_mem r') v sub n
  have ne : A.Nonempty := by
    obtain ⟨p,t'⟩ := g.nonempty
    obtain ⟨y,u,_⟩ := (isFunc_iff.mp f'.1).2.2 _ (g.cond _ t')
    exact ⟨y,u⟩
  exact b' (k' _ h (l.partialImage m.1 o.order.conditions h ne j'
    (fun _ _ _ _ _ _ i j => isFunc_unique f'.1 i j) f'.2))

/-- An individual small test taken from a larger ground segment
already settles membership. -/
theorem test_iff (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (l : Short M κ P) (k' : K ∈ M) (v : x ∈ V₁) (s' : x ⊆ K) :
    x ∈ M ↔ ∀ A ∈ M, A ⊆ K → Short M κ A → x ∩ A ∈ M := by
  refine ⟨fun h _ i' _ _ => m.1.intersection h i',?_⟩
  intro h
  apply approximated m o g l x v (fun _ i' => m.1.trans _ k' (s' i'))
  intro A a' b'
  have u := m.1.intersection a' k'
  have eq : x ∩ A = x ∩ (A ∩ K) := by
    ext y
    exact ⟨fun i => mem_inter.mpr ⟨(mem_inter.mp i).1,mem_inter.mpr
      ⟨(mem_inter.mp i).2,s' (mem_inter.mp i).1⟩⟩,
      fun i => mem_inter.mpr ⟨(mem_inter.mp i).1,(mem_inter.mp (mem_inter.mp i).2).1⟩⟩
  rw [eq]
  by_cases ne : (A ∩ K).Nonempty
  · exact h _ u (fun _ i => (mem_inter.mp i).2)
      (b'.sub m.1 a' u ne (fun _ i => (mem_inter.mp i).1))
  have q' : x ∩ (A ∩ K) = ∅ := ZFSet.ext fun _ =>
    ⟨fun i => (ne ⟨_,(mem_inter.mp i).2⟩).elim,fun i => (notMem_empty _ i).elim⟩
  rw [q']
  exact m.1.empty
end
end CanonicalContinuum.Gap
