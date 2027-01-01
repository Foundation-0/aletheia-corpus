import Foundations.SmallEmbedding

/-! The two consequences of supercompactness used for absorption.
No tower, generic filter, or game is used in either proof. -/
namespace UniversalDet.Foundations.Magidor
noncomputable section
open ZFSet Order Limit Limit.Hierarchy Search.Code Search.Code.Bounds
variable {M X Q D F : Z} {ξ δ : Ord}

theorem dense (m : ModelsZF M) (h : SupercompactIn M δ)
    (hx : X ∈ M) (small : X.rank < δ) (hq : Q ∈ M) (bound : Q.rank ≤ δ)
    (hd : D ∈ M) (k : ∀ x ∈ X, ∀ p ∈ Q, ∃ q ∈ Q, p ⊆ q ∧ pair x q ∈ D) :
    ∃ α < δ, Ordinal.omega0 < α ∧ IsSuccLimit α ∧ DenseRows X Q D (rankIn M α) := by
  obtain ⟨α,ad,xa,ωa,lim,η,_,ae,ζ,_,j,e,_,level,fix,b,hb,eq⟩ :=
    reflect m h small (m.ordered hq hd)
  have src := rankIn_trans m.trans η
  have dst := rankIn_trans m.trans ζ
  obtain ⟨⟨P,hp,rfl⟩,T,ht,rfl⟩ := unpack e src dst hb eq
  have ax : α.toZFSet ∈ rankIn M η := rankIn_iff.mpr
    ⟨m.trans _ h.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr ad),(Ordinal.rank_toZFSet _).trans_lt ae⟩
  refine ⟨α,ad,ωa,lim,?_⟩
  intro x xX p low pq
  obtain ⟨pm,pr⟩ := rankIn_iff.mp low
  have xm := m.trans _ hx xX
  have xr := (rank_lt_of_mem xX).trans xa
  have xs := rankIn_iff.mpr ⟨xm,xr.trans ae⟩
  have ps := rankIn_iff.mpr ⟨pm,pr.trans ae⟩
  have c : Expressible (fun _ (v : Fin 4 → Z) =>
      ∃ q ∈ v 0, (∀ z ∈ v 1, z ∈ q) ∧ pair (v 2) q ∈ v 3) := by firstOrder
  have hv : InModel (rankIn M η) ![P,p,x,T] := by
    intro i; fin_cases i; exact hp; exact ps; exact xs; exact ht
  have sc : ∃ q ∈ P, (∀ z ∈ p, z ∈ q) ∧ pair x q ∈ T := by
    apply (c.transfer e src dst _ hv).mpr
    change ∃ q ∈ j P, (∀ z ∈ j p, z ∈ q) ∧ pair (j x) q ∈ j T
    rw [fix _ pm pr,fix _ xm xr]
    obtain ⟨q,hq',sub,d⟩ := k _ xX _ pq
    exact ⟨q,hq',fun _ t => sub t,d⟩
  obtain ⟨q,qp,sub,d⟩ := sc
  have qs := src _ hp qp
  have qm := (rankIn_iff.mp qs).1
  have image := (e.mem qs hp).mp qp
  have qlow : (j q).rank < δ := (rank_lt_of_mem image).trans_le bound
  have qr : q.rank < α := by
    have va : rankIn M α ∈ rankIn M η :=
      rankIn_iff.mpr ⟨m.rank_mem (rankIn_iff.mp ax).1,(rankIn_le _ _).trans_lt ae⟩
    have t : j q ∈ j (rankIn M α) := by
      rw [level]
      exact rankIn_iff.mpr ⟨m.trans _ hq image,qlow⟩
    exact (rankIn_iff.mp ((e.mem qs va).mpr t)).2
  have kd := e.entry src dst ht d
  rw [fix _ qm qr] at image kd
  rw [fix _ xm xr] at kd
  exact ⟨q,rankIn_iff.mpr ⟨qm,qr⟩,image,sub,kd⟩

theorem bounded (m : ModelsZF M) (h : SupercompactIn M δ) (lt : ξ < δ)
    (hd : D ∈ M) (o : D.IsOrdinal) (hf : F ∈ M) (u : UniqueValues F)
    (inj : Injects D (rankIn M ξ) F) : D.rank < δ := by
  by_contra! bad
  obtain ⟨α,ad,lo,_,_,η,_,ae,ζ,_,j,e,mov,_,fix,b,hb,eq⟩ :=
    reflect m h lt (m.ordered hd hf)
  have src := rankIn_trans m.trans η
  have dst := rankIn_trans m.trans ζ
  obtain ⟨⟨I,hi,rfl⟩,G,hg,rfl⟩ := unpack e src dst hb eq
  have ax : α.toZFSet ∈ rankIn M η := rankIn_iff.mpr
    ⟨m.trans _ h.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr ad),(Ordinal.rank_toZFSet _).trans_lt ae⟩
  have gap : α.toZFSet ∈ j I := by
    rw [← o.toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ad.trans_le bad)
  obtain ⟨x,hx,k⟩ := inj.1 _ gap
  obtain ⟨xm,xr⟩ := rankIn_iff.mp hx
  have xs := rankIn_iff.mpr ⟨xm,xr.trans (lo.trans ae)⟩
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
      ∃ i ∈ v 0, pair i (v 1) ∈ v 2) := by firstOrder
  have hv : InModel (rankIn M η) ![I,x,G] := by
    intro i; fin_cases i; exact hi; exact xs; exact hg
  have ex : ∃ i ∈ I, pair i x ∈ G := by
    apply (c.transfer e src dst _ hv).mpr
    change ∃ i ∈ j I, pair i (j x) ∈ j G
    rw [fix _ xm (xr.trans lo)]
    exact ⟨_,gap,k⟩
  obtain ⟨i,it,edge⟩ := ex
  have is := src _ hi it
  have hit := e.entry src dst hg edge
  have image := (e.mem is hi).mp it
  have equal : j i = α.toZFSet := by
    obtain ⟨y,hy,z⟩ := inj.1 _ image
    have fixed := fix _ xm (xr.trans lo)
    have d : y = x := (u z hit).trans fixed
    subst y
    exact inj.2 _ image _ gap _ hy z k
  have below := (e.mem is ax).mpr (by
    rw [equal,mov]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ad)
  have old := fix _ (rankIn_iff.mp is).1 ((rank_lt_of_mem below).trans_eq (Ordinal.rank_toZFSet _))
  rw [old] at equal
  exact ZFSet.mem_irrefl i (by rwa [← equal] at below)

theorem small_rank (m : ModelsZFC M) (h : SupercompactIn M δ) (lt : ξ < δ) :
    ∃ β < δ, ∃ f ∈ M, Onto β.toZFSet (rankIn M ξ) f := by
  have hv := m.1.rank_mem (m.1.trans _ h.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
  obtain ⟨D,hd,o,e,he⟩ := Listing.wellorder m.1 m.2 hv
  obtain ⟨onto,inj⟩ := bijection e
  have b := bounded m.1 h lt hd o he (isFunc_iff.mp onto.1).2.1 inj
  exact ⟨D.rank,b,_,he,by rwa [o.toZFSet_rank_eq]⟩

end
end UniversalDet.Foundations.Magidor
