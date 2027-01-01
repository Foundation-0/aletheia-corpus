import UniversalDet.ForcingEq
/-! The first-order certificate is equivalent to its one-step unfolding.
No choice is made from a family of certificates. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code

variable {M P R B x y p q r c : Z}

theorem triple_inj {x y p a b s : Z} :
    triple x y p = triple a b s ↔ (x = a ∧ y = b) ∧ p = s := by
  rw [triple,triple,pair_inj,pair_inj]

theorem cell_insert {a b s : Z} :
    Cell (insert (triple x y p) c) a b s ↔
      ((a = x ∧ b = y) ∧ s = p) ∨ ((b = x ∧ a = y) ∧ s = p) ∨ Cell c a b s := by
  simp only [Cell,mem_insert_iff,triple_inj]
  tauto

theorem one_add (t : B.IsTransitive) (hx : x ∈ B) (hy : y ∈ B)
    (h : One M P R x y p (EqAt M P R)) (z : Z) :
    One M P R x y p (Cell (insert z (pool M P R B))) := by
  intro u hu s hs hu' q hq l e
  obtain ⟨r,hr,w,v,hv,t',ht,hv',d,k⟩ := h _ hu _ hs hu' _ hq l e
  refine ⟨r,hr,w,v,hv,t',ht,hv',d,?_⟩
  have g := (cell_pool (fst_in t (t _ hx hu')) (fst_in t (t _ hy hv')) hr).mpr k
  exact g.imp (mem_insert_of_mem z) (mem_insert_of_mem z)

namespace Base
variable (b : Base M P R)
include b

theorem eq_iff (hx : x ∈ M) (hy : y ∈ M) (hp : p ∈ P) :
    EqAt M P R x y p ↔
      One M P R x y p (EqAt M P R) ∧ One M P R y x p (EqAt M P R) := by
  refine ⟨fun h => ⟨step hx hy hp h,step hy hx hp (eq_symm.mp h)⟩,?_⟩
  rintro ⟨h,k⟩
  obtain ⟨B,hB,t,u,v⟩ := b.model.bound hx hy
  have hz := b.model.ordered (b.model.ordered hx hy) (b.point hp)
  refine ⟨_,b.model.adjoin hz (b.pool_mem hB),.inl (mem_insert _ _),?_⟩
  intro a ha d hd s hs c
  rcases cell_insert.mp c with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩ | w
  · exact one_add t u v h _
  · exact one_add t v u k _
  · obtain ⟨aa,dd⟩ := cell_range w
    exact one_add t aa dd (step ha hd hs ((cell_pool aa dd hs).mp w)) _

theorem one_mono (h : One M P R x y p (EqAt M P R)) (l : relates R q p) :
    One M P R x y q (EqAt M P R) :=
  fun _ hu _ hs e _ hr w k => h _ hu _ hs e _ hr (b.chain w l) k

theorem eq_mono (hx : x ∈ M) (hy : y ∈ M) (h : EqAt M P R x y p)
    (l : relates R q p) : EqAt M P R x y q := by
  obtain ⟨h,k⟩ := (b.eq_iff hx hy (b.right l)).mp h
  exact (b.eq_iff hx hy (b.left l)).mpr ⟨b.one_mono h l,b.one_mono k l⟩

end Base
end
end UniversalDet.Forcing
