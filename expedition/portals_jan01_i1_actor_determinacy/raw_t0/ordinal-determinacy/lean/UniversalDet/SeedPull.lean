import UniversalDet.SeedLink
import UniversalDet.LimitPullMap

/-! Pull a named pair of elementary cuts and the full restriction
graph down the same collapse. No continuity of the uncollapse on
the critical point or on the jump is used. -/
namespace UniversalDet.Seed
noncomputable section
open ZFSet Iteration Limit
variable {D E M N G : Z} {δ θ : Ord} {π q : Z → Z}

theorem cut_down (e : Map D E π) (hm : M ∈ D)
    (h : Elementary (fun _ => False) (π M) E id) :
    Elementary (fun _ => False) M D id := by
  have r := restriction e.elem e.left e.right hm
  refine ⟨fun _ hx => e.left _ hm hx,?_⟩
  intro n φ v hv
  exact (r.2 n φ v hv).trans ((h.2 n φ _ (fun i => r.maps (hv i))).trans
    (e.elem.2 n φ v (fun i => e.left _ hm (hv i))).symm)

theorem pull (e : Map D E π) (hm : M ∈ D) (hn : N ∈ D)
    (hd : δ.toZFSet ∈ D) (ht : θ.toZFSet ∈ D) (hg : G ∈ D)
    (eq : π G = graphOn (π M) q) (a : Link E (π M) (π N) (up π δ) (up π θ) q) :
    ∃ j, Link D M N δ θ j := by
  obtain ⟨j,rfl,comm⟩ := e.pull_graph hm hg eq
  have m := e.zf hm a.critical.source
  have n := e.zf hn a.critical.target
  have d := Down.model e.elem e.left a.outer e.omega
  have high : δ.toZFSet ∈ M := (e.elem.mem hd hm).mpr (by rw [e.ord hd]; exact a.critical.high)
  have left := restriction e.elem e.left e.right hm
  have right := restriction e.elem e.left e.right hn
  have maps (x : Z) (hx : x ∈ M) : j x ∈ N := by
    obtain ⟨k,h⟩ := comm _ hx
    exact (e.elem.mem k hn).mpr (h.symm ▸ a.critical.elem.maps (left.maps hx))
  have el : Elementary (fun _ => False) M N j := by
    refine ⟨maps,?_⟩
    intro k p v hv
    have eq : π ∘ (j ∘ v) = q ∘ (π ∘ v) := funext fun i => (comm _ (hv i)).2
    rw [left.2 _ p _ hv,right.2 _ p (j ∘ v) (fun i => maps _ (hv i)),eq]
    exact a.critical.elem.2 _ p _ (fun i => left.maps (hv i))
  have height : j δ.toZFSet = θ.toZFSet := by
    obtain ⟨k,h⟩ := comm _ high
    apply e.inj k ht
    rw [h,e.ord hd,e.ord ht,a.height]
  refine ⟨j,d,hm,hn,cut_down e hm a.leftCut,cut_down e hn a.rightCut,
    ⟨m,n,el,high,?_,?_⟩,height,?_,hg⟩
  · intro β lt
    have hi := m.trans _ high (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    obtain ⟨k,h⟩ := comm _ hi
    have hβ := d.trans _ hm hi
    apply e.inj k hβ
    rw [h,e.ord hβ,a.critical.fixed _ ((e.lt hβ hd).mp lt)]
  · obtain ⟨k,h⟩ := comm _ high
    apply (e.elem.mem hd k).mpr
    rw [h,e.ord hd]
    exact a.critical.moved
  · intro x hx
    have hx' := d.trans _ hm hx
    have i := d.rankOrdinal hx'
    apply (e.lt i ht).mpr
    have k : up π x.rank = (π x).rank := by
      unfold up
      rw [map_rank e.elem d a.outer hx',Ordinal.rank_toZFSet]
    rw [k]
    exact a.small _ (left.maps hx)

theorem pull_ordinal (e : Map D E π) {z : Z} (hz : z ∈ D)
    {i : Ord} (eq : π z = i.toZFSet) :
    ∃ a : Ord, a.toZFSet = z ∧ up π a = i := by
  have o := (e.ordinal hz).mpr (eq.symm ▸ isOrdinal_toZFSet i)
  exact ⟨_,o.toZFSet_rank_eq,by unfold up; rw [o.toZFSet_rank_eq,eq,Ordinal.rank_toZFSet]⟩

end
end UniversalDet.Seed
