import UniversalDet.RowBound

namespace UniversalDet.Row
noncomputable section
open ZFSet Search.Code Iteration Forcing Limit.Hierarchy
variable {M P R t g U y : Z} {δ : Ord}

theorem unique (b : Base M P R) (ht : IsTop P R t) (cnt : (M : Set Z).Countable)
    (hd : δ.toZFSet ∈ M) : ∃! U, U ∈ M ∧ Reservoir M P R t δ.toZFSet U := by
  obtain ⟨B,⟨hb,d⟩,min⟩ :=
    ZFSet.mem_wf.has_min {B | B ∈ M ∧ Bound M P R t δ.toZFSet B} (bound_exists b ht cnt hd)
  have m := b.model
  have ord := Listing.ordinal_iff.mp d.1
  have h : B.rank.toZFSet ∈ M := m.rankOrdinal hb
  obtain ⟨u,k⟩ := built m h
  rw [ord.toZFSet_rank_eq] at k
  refine ⟨_,⟨u,B,hb,⟨d,fun C hc w => min C ⟨m.trans _ hb hc,w⟩ hc⟩,k⟩,?_⟩
  rintro V ⟨hv,C,hc,⟨z,r⟩,l⟩
  rcases (Listing.ordinal_iff.mp z.1).mem_trichotomous ord with e|e|e
  · exact (min C ⟨hc,z⟩ e).elim
  · rw [e,← ord.toZFSet_rank_eq] at l
    exact value_eq m.trans hv l
  · exact (r _ e d).elim

theorem Reservoir.covers (a : Reservoir M P R t δ.toZFSet U)
    (b : Base M P R) (ht : IsTop P R t) (gen : Generic M P R g)
    (hd : δ.toZFSet ∈ M) (hu : U ∈ M) (hy : y ∈ rankIn (extension M g) δ) :
    ∃ z ∈ U, val g z = y := by
  obtain ⟨B,_,⟨⟨o,V,hv,j,d⟩,_⟩,l⟩ := a
  have m := b.model
  have e := (Listing.ordinal_iff.mp o).toZFSet_rank_eq
  rw [← e] at j l
  have eq := value_eq m.trans hu l
  rw [(value_eq m.trans hv j).trans eq.symm] at d
  let A := P.sep (fun q => ∃ w ∈ U, Names M P R t δ.toZFSet q w)
  have ha : A ∈ M := by
    let v := ![P,R,t,δ.toZFSet,U]
    have h : InModel M v := by
      intro i; fin_cases i
      · exact b.order.conditions
      · exact b.order.order
      · exact b.point ht.1
      · exact hd
      · exact hu
    have k : Expressible (fun W (u : Option (Fin 5) → Z) =>
        ∃ z ∈ u (some 4), Names W (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3))
          (u none) z) := by
      apply Expressible.bounded
      apply names_code
    exact k.sep m b.order.conditions v h
  obtain ⟨q,hq,a⟩ := b.meet gen ha (by
    intro p hp
    obtain ⟨w,hw,q,hq,r,k⟩ := d _ (gen.cond _ hp)
    exact ⟨q,mem_sep.mpr ⟨hq,w,hw,k⟩,r⟩)
  obtain ⟨_,w,hw,k⟩ := mem_sep.mp a
  have h := m.trans _ hu hw
  rw [← (truth b ht gen hd h).mpr ⟨q,hq,k⟩] at hy
  obtain ⟨z,hz,p,_,h',f⟩ := (mem_val_ground m.trans h).mp hy
  rw [eq] at hw ⊢
  exact ⟨z,rankIn_iff.mpr ⟨hz,(first_lower h').trans (rankIn_iff.mp hw).2⟩,f⟩

end
end UniversalDet.Row
