import UniversalDet.ColumnClosed
import UniversalDet.IterationBinary
import UniversalDet.Projection

/-! Restricting the columns is a projection, including in a choiceless
ground. This uses literal union with a compatible smaller condition. -/
namespace UniversalDet.Columns
open ZFSet Iteration Search.Code.Collapse Forcing
noncomputable section
variable {M p q : Z} {γ δ θ : Ord}

theorem Good.enlarge (h : Good M γ δ p) (le : δ < θ) : Good M γ θ p := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro t ht
  obtain ⟨a,ha,b,hb,Z,hz,k⟩ := h.2.2.2 _ ht
  exact ⟨a,ha,b,(isOrdinal_toZFSet θ).mem_trans hb (Ordinal.toZFSet_mem_toZFSet_iff.mpr le),Z,hz,k⟩

theorem Good.restrict (h : Good M γ θ p) (r : Ground M γ δ) :
    Good M γ δ (p ∩ space M γ δ) := by
  have hs := r.model.product (r.model.product r.row r.height) (r.model.rank_mem r.height)
  refine ⟨r.model.intersection h.1 hs,fun {_ _ _} a b =>
    h.2.1 (mem_inter.mp a).1 (mem_inter.mp b).1,?_,?_⟩
  · obtain ⟨i,hi,f,hf,u,c⟩ := h.2.2.1
    refine ⟨i,hi,f,hf,u,?_⟩
    rintro x ⟨z,k⟩
    exact c _ ⟨z,(mem_inter.mp k).1⟩
  · intro t ht
    obtain ⟨a,ha,b,_,z,hz,rfl,k⟩ := h.2.2.2 _ (mem_inter.mp ht).1
    have hb := (pair_mem_prod.mp (pair_mem_prod.mp (mem_inter.mp ht).2).1).2
    exact ⟨a,ha,b,hb,z,hz,rfl,k⟩

theorem Good.overlap (h : Good M γ θ p) (k : Good M γ δ q)
    {x y z : Z} (e : pair x y ∈ p) (d : pair x z ∈ q) :
    pair x y ∈ p ∩ space M γ δ := by
  obtain ⟨a,_,b,_,w,hw,eq,ad⟩ := h.2.2.2 _ e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  have hxb := (pair_mem_prod.mp (k.sub d)).1
  have hb := (pair_mem_prod.mp hxb).2
  refine mem_inter.mpr ⟨e,pair_mem_prod.mpr ⟨hxb,rankIn_iff.mpr ⟨hw,?_⟩⟩⟩
  apply Ordinal.toZFSet_mem_toZFSet_iff.mp
  rcases ad with t|⟨_,eq⟩
  · exact (isOrdinal_toZFSet δ).mem_trans t hb
  · exact eq.symm ▸ hb

theorem Ready.union (r : Ready M γ θ) (h : Good M γ θ p) (k : Good M γ θ q)
    (agree : ∀ x y z, pair x y ∈ p → pair x z ∈ q → y = z) : Good M γ θ (p ∪ q) := by
  let row : Row {s | SmallDomain M γ s} := ⟨M,r.model,γ,Ordinal.omega0_pos.trans r.infinite,
    r.row,short_choice r.model r.row r.dc,r.regular,r.rectangles,fun _ => Iff.rfl⟩
  have two : (2 : Ord) < γ := by simpa using (Ordinal.natCast_lt_omega0 2).trans r.infinite
  have hm := r.model.un h.1 k.1
  have hs : SmallDomain M γ (p ∪ q : Z) :=
    row.two_domains two h.1 k.1 (h.small r.toGround) (k.small r.toGround)
      (fun _ hx => mem_union.mp hx)
  refine ⟨hm,?_,domain_small r.model r.row hm hs,?_⟩
  · intro x y z hy hz
    rcases mem_union.mp hy with a|a <;> rcases mem_union.mp hz with b|b
    · exact h.2.1 a b
    · exact agree _ _ _ a b
    · exact (agree _ _ _ b a).symm
    · exact k.2.1 a b
  · intro t ht
    exact (mem_union.mp ht).elim (h.2.2.2 _) (k.2.2.2 _)

theorem Ready.projection (r : Ready M γ θ) (s : Ground M γ δ) (lt : δ < θ) :
    Projection (order M γ θ) (reverse (order M γ θ)) (order M γ δ) (reverse (order M γ δ)) := by
  have sub : order M γ δ ⊆ order M γ θ :=
    fun _ h => r.mem.mpr ((s.mem.mp h).enlarge lt)
  refine ⟨sub,fun _ hp _ hq k => reverse_mem.mpr ⟨sub hp,sub hq,(reverse_mem.mp k).2.2⟩,?_⟩
  intro p hp
  have h := r.mem.mp hp
  have hres := s.mem.mpr (h.restrict s)
  refine ⟨_,hres,reverse_mem.mpr ⟨hp,sub hres,fun _ he => (mem_inter.mp he).1⟩,?_,?_⟩
  · intro q hq k
    exact reverse_mem.mpr ⟨hres,hq,fun _ e =>
      mem_inter.mpr ⟨(reverse_mem.mp k).2.2 e,(s.mem.mp hq).sub e⟩⟩
  · intro q hq k
    have u := s.mem.mp hq
    have hh := r.mem.mpr (r.union h (u.enlarge lt) (fun _ _ _ e d =>
      u.2.1 ((reverse_mem.mp k).2.2 (h.overlap u e d)) d))
    exact ⟨_,hh,reverse_mem.mpr ⟨hh,hp,fun _ e => mem_union.mpr (.inl e)⟩,
      reverse_mem.mpr ⟨hh,sub hq,fun _ e => mem_union.mpr (.inr e)⟩⟩

end
end UniversalDet.Columns
