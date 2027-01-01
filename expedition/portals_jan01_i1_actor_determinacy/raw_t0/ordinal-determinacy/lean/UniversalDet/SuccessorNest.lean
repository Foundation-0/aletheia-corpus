import UniversalDet.SuccessorReflect

/-!
# Nested set orders from the structural presentation

The two cuts use the same formulas. They therefore restrict the
carrier and order literally. Any compatible meet in the full order
yields a compatible meet in the larger set order by projection.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {s : Presentation} {U D G P R A S B T t w x y : Z} {a b : Ord}

theorem order_iff (u : UnionOrder s D P R) (h : CutOrder s D P R a A S t)
    (hx : x ∈ rankIn D a) (hy : y ∈ rankIn D a) :
    relates S x y ↔ relates R x y := by
  have v : InModel (rankIn D a) (bindVar x (bindVar y (Empty.elim : Empty → Z))) :=
    ((show InModel (rankIn D a) (Empty.elim : Empty → Z) from fun i => i.elim).cons hy).cons hx
  exact (h.union.order _ hx _ hy).symm.trans
    ((Limit.cut_holds h.elem s.order _ v).trans
      (u.order _ (rankIn_iff.mp hx).1 _ (rankIn_iff.mp hy).1))

theorem carrier_iff (u : UnionOrder s D P R) (laws : Limit.Laws P R) (h : CutOrder s D P R a A S t) :
    x ∈ A ↔ x ∈ P ∧ x.rank < a := by
  refine ⟨fun k => ⟨h.proj.sub k,(rankIn_iff.mp (h.union.small k)).2⟩,?_⟩
  rintro ⟨k,l⟩
  have hx := rankIn_iff.mpr ⟨u.small k,l⟩
  exact (pair_mem_prod.mp (h.base.domain ((order_iff u h hx hx).mpr (laws.2.1 _ k)))).1

theorem nested (u : UnionOrder s D P R) (laws : Limit.Laws P R) (h : CutOrder s D P R a A S t)
    (k : CutOrder s D P R b B T w) (le : a ≤ b) : A ⊆ B := by
  intro p hp
  obtain ⟨l,r⟩ := (carrier_iff u laws h).mp hp
  exact (carrier_iff u laws k).mpr ⟨l,r.trans_le le⟩

theorem projection (u : UnionOrder s D P R) (laws : Limit.Laws P R) (h : CutOrder s D P R a A S t)
    (k : CutOrder s D P R b B T w) (le : a ≤ b) : Projection B T A S := by
  have sub := nested u laws h k le
  have rel {x y} (hx : x ∈ B) (hy : y ∈ B) :=
    order_iff u k (k.union.small hx) (k.union.small hy)
  refine ⟨sub,fun _ hx _ hy j => (rel (sub hx) (sub hy)).mpr
    (h.proj.incl _ hx _ hy j),?_⟩
  intro p hp
  obtain ⟨q,hq,l,adm,lift⟩ := h.proj.proj _ (k.proj.sub hp)
  refine ⟨q,hq,(rel hp (sub hq)).mpr l,fun _ hx r => adm _ hx ((rel hp (sub hx)).mp r),?_⟩
  intro z hz zq
  obtain ⟨v,hv,vp,vz⟩ := lift _ hz zq
  obtain ⟨r,hr,_,lower,_⟩ := k.proj.proj _ hv
  exact ⟨r,hr,lower _ hp vp,lower _ (sub hz) vz⟩

theorem paste_project (u : UnionOrder s D P R) (laws : Limit.Laws P R) (h : CutOrder s D P R a A S t)
    (k : CutOrder s D P R b B T w) (le : a ≤ b)
    (paste : Paste P R A S) : Paste B T A S := by
  have sub := nested u laws h k le
  have rel {x y} (hx : x ∈ B) (hy : y ∈ B) :=
    order_iff u k (k.union.small hx) (k.union.small hy)
  intro p hp q hq adm
  obtain ⟨v,hv,vp,vq,great⟩ := paste _ (k.proj.sub hp) _ hq
    (fun _ hx r => adm _ hx ((rel hp (sub hx)).mpr r))
  obtain ⟨z,hz,vz,lower,_⟩ := k.proj.proj _ hv
  refine ⟨z,hz,lower _ hp vp,lower _ (sub hq) vq,?_⟩
  intro r hr rp rq
  have rv := great _ (k.proj.sub hr) ((rel hr hp).mp rp) ((rel hr (sub hq)).mp rq)
  exact (rel hr hz).mpr (laws.2.2 _ _ _ rv vz)

theorem paste_union (u : UnionOrder s D P R) (laws : Limit.Laws P R) (h : CutOrder s D P R a A S t)
    (cuts : ∀ α : Ord, α.toZFSet ∈ D → ∃ b > α, ∃ B T w,
      CutOrder s D P R b B T w ∧ Paste B T A S) : Paste P R A S := by
  intro p hp q hq fit
  have high : (max a p.rank).toZFSet ∈ D := by
    rcases le_total a p.rank with l|l
    · rw [max_eq_right l]
      exact u.model.rankOrdinal (u.small hp)
    rw [max_eq_left l]
    exact h.high
  obtain ⟨b,lt,B,T,w,k,paste⟩ := cuts _ high
  obtain ⟨lt₁,lt₂⟩ := max_lt_iff.mp lt
  have bp := (carrier_iff u laws k).mpr ⟨hp,lt₂⟩
  have bq := nested u laws h k lt₁.le hq
  obtain ⟨r,hr,rp,rq,great⟩ := paste _ bp _ hq
    (fun _ hx l => fit _ hx (k.proj.incl _ bp _ (nested u laws h k lt₁.le hx) l))
  refine ⟨r,k.proj.sub hr,k.proj.incl _ hr _ bp rp,k.proj.incl _ hr _ bq rq,?_⟩
  intro v hv vp vq
  obtain ⟨z,hz,vz,lower,_⟩ := k.proj.proj _ hv
  exact laws.2.2 _ _ _ vz (k.proj.incl _ hz _ hr
    (great _ hz (lower _ bp vp) (lower _ bq vq)))

theorem top_tail (π : Projection B T A S) (gen : Generic D B T G)
    (top : IsTop B T w) : IsTop (tail B T A S (G ∩ A))
      (induced T (tail B T A S (G ∩ A))) w := by
  have k := in_tail π gen rfl (top.member gen)
  exact ⟨k,fun _ hx => imposed.mpr ⟨top.2 _ (sep_subset hx),hx,k⟩⟩

end
end UniversalDet.Successor
