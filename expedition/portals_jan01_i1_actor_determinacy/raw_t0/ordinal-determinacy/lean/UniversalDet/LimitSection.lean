import UniversalDet.LimitCommon

/-!
# Obtaining the uniform rank presentation by reflection

Only the full class order is required to satisfy the uniform
presentation. If a named stage is the literal restriction to a
reflecting rank and its order reflects extension of conditions, the
same presentation works over the smaller ground. All projection
witnesses can be taken in the restricted carrier.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing Search.Code
variable {P R A S X Y M D t : Z} {s : Presentation} {i : Ord}

theorem project_through (u : Projection P R A S) (v : Projection P R X Y)
    (sub : X ⊆ A)
    (reflects : ∀ p ∈ A, ∀ q ∈ A, relates R p q → relates S p q) :
    Projection A S X Y := by
  refine ⟨sub,fun p hp q hq pq => reflects p (sub hp) q (sub hq) (v.incl p hp q hq pq),?_⟩
  intro p hp
  obtain ⟨x,hx,px,min,lift⟩ := v.proj _ (u.sub hp)
  refine ⟨x,hx,reflects p hp x (sub hx) px,fun b hb pb => min b hb
    (u.incl p hp b (sub hb) pb),?_⟩
  intro b hb bx
  obtain ⟨r,hr,rp,rb⟩ := lift b hb bx
  obtain ⟨a,ha,_,low,_⟩ := u.proj r hr
  exact ⟨a,ha,low p hp rp,low b (sub hb) rb⟩

theorem restrict_union (u : UnionOrder s D P R) (laws : Laws P R)
    (m : ModelsZF M) (e : Elementary (fun _ => False) M D id)
    (stage : s.stage D A S) (ha : A ∈ D) (hs : S ∈ D)
    (small : A ⊆ M) (all : ∀ p ∈ M, p ∈ P → p ∈ A)
    (reflects : ∀ p ∈ A, ∀ q ∈ A, relates R p q → relates S p q) :
    UnionOrder s M A S := by
  obtain ⟨o,pr⟩ := u.initial _ ha _ hs stage
  have test (p : Z) (hp : p ∈ M) (q : Z) (hq : q ∈ M) : s.le M p q ↔ relates S p q := by
    have a : s.le M p q ↔ relates R p q :=
      (binary_down e m.trans u.model.trans s.order hp hq).trans
        (u.order _ (e.maps hp) _ (e.maps hq))
    apply a.trans
    constructor
    · intro h
      obtain ⟨pa,qa⟩ := pair_mem_prod.mp (laws.1 h)
      exact reflects _ (all _ hp pa) _ (all _ hq qa) h
    · intro h
      obtain ⟨pa,qa⟩ := pair_mem_prod.mp (o.domain h)
      exact pr.incl _ pa _ qa h
  refine ⟨m,small,test,?_,?_⟩
  · intro B hb
    obtain ⟨X,hx,Y,hy,k,co⟩ := u.cover _ (e.maps hb)
    have h : ∃ X ∈ M, ∃ Y ∈ M, s.block M X Y B := by
      apply ((cover_code s).transfer e m.trans u.model.trans (fun _ => B) (fun _ => hb)).mpr
      refine ⟨_,hx,_,hy,k,?_⟩
      intro x h q
      have hm := u.model.trans _ (e.maps hb) h
      exact co _ h (pair_mem_prod.mp (laws.1 ((u.order _ hm _ hm).mp q))).1
    obtain ⟨V,hv,W,hw,b,c⟩ := h
    exact ⟨V,hv,W,hw,b,fun x hx h => c x hx ((test _ (small h) _ (small h)).mpr (o.refl _ h))⟩
  · intro V hv W hw b
    have st := (binary_down e m.trans u.model.trans s.stages hv hw).mp b
    obtain ⟨base,p⟩ := u.initial _ (e.maps hv) _ (e.maps hw) st
    exact ⟨⟨hv,hw,base.domain,base.refl,base.trans⟩,
      project_through pr p (fun _ h => all _ (m.trans _ hv h) (p.sub h)) reflects⟩

theorem Reflected.model (h : Reflected D i) (m : ModelsZF D) : ModelsZF (rankIn D i) :=
  Down.model h.elem (rankIn_trans m.trans _) m
    (rankIn_iff.mpr ⟨m.omega_mem,(Ordinal.rank_toZFSet _).trans_lt (h.big m)⟩)

theorem Reflected.order (h : Reflected D i) (u : UnionOrder s D P R) (l : Laws P R)
    (stage : s.stage D A S) (ha : A ∈ D) (hs : S ∈ D)
    (low : ∀ p ∈ A, p.rank < i) (all : ∀ p ∈ P, p.rank < i → p ∈ A)
    (reflects : ∀ p ∈ A, ∀ q ∈ A, relates R p q → relates S p q)
    (top : IsTop A S t) (hom : Iteration.RelativeHomogeneous D A S {t})
    (closed : LiteralClosed D A S) : CutOrder s D P R i A S t := by
  obtain ⟨base,pr⟩ := u.initial _ ha _ hs stage
  exact ⟨h.mem,h.limit,h.elem,base,pr,restrict_union u l (h.model u.model) h.elem stage ha hs
    (fun p hp => rankIn_iff.mpr ⟨u.model.trans _ ha hp,low _ hp⟩)
    (fun _ hp hP => all _ hP (rankIn_iff.mp hp).2) reflects,top,hom,closed⟩

end
end UniversalDet.Limit
