import UniversalDet.LimitSmall
import UniversalDet.LimitReflected

/-!
# Picking common critical points closed under small subcuts

First choose the smaller structural cuts using the original controls.
Then add their heights and ranks to the controls for the critical
points. The new controls are fixed before choosing the lift witnesses.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord}
    {K Θ : Ord} {P R : Z} {Ω : Cardinal.{0}} {φ : Rule}
    {A : ℕ → Ord → Z} {F J : Ord → Ord}

theorem Good.relax {δ : Ord} (h : Good Ω E K A J δ)
    (bound : ∀ i < Ω.ord, F i ≤ J i) : Good Ω E K A F δ :=
  {h with closed := fun i hi => (bound i (hi.trans h.upper)).trans_lt (h.closed i hi)}

theorem PresentedFrame.reflected {c : PresentedFrame s E g Ω.ord K P R} {δ : Ord}
    (hd : δ < c.θ) (h : Good Ω E K A F (up c.π δ)) : Reflected (c.D c.κ) δ := by
  have n := c.collapse.tower.zf (c.point.symm.trans_lt (c.collapse.below c.frame.bound))
  have m := c.presented.union.model
  have hi := (c.point_iff δ).mp hd
  exact ⟨(Iteration.direct_map c.inner.elem m n hi).mpr (h.direct K le_rfl),
    cut_elementary c.inner.elem m n.trans hi (h.reflect K le_rfl)⟩

theorem present_reflected (v : Vopenka Ω) (r : Ready Ω E K) (build : Build E φ K)
    (start : E 0 = vonNeumann Ω.ord)
    (pre : Prefix Ω A (Reflected (E K))) (Q : Z → Prop)
    (ranks : ∀ t < Ω.ord, A 2 t = rankIn (E K) t)
    (small : ∀ t < Ω.ord, F t < Ω.ord)
    (f : Frame Ω.ord E g K) (l : Laws P R) (u : UnionOrder s (E K) P R)
    (ord : ∀ i, Good Ω E K A F i → ∃ t, CutOrder s (E K) P R i (A 0 i) (A 1 i) t)
    {p : Z} (hp : p ∈ P) {a : Set Z} (ha : a.Countable) (V : ℕ → Z → Prop) :
    ∃ (c : PresentedFrame s E g Ω.ord K P R) (B : Ord → Prop),
      (∃ r ∈ c.G, c.π r = p) ∧ (∀ i, B i → Good Ω E K A F (up c.π i)) ∧
        c.HasLinks B ∧ c.Small B ∧
        (∀ x ∈ a, Named c.M c.π x) ∧ ∀ i, Expanded c.M c.N c.π (V i) := by
  have cuts : ExteriorCuts s (E K) P R Ω.ord (fun _ _ _ _ => True) := by
    intro i hi
    obtain ⟨b,lt,w⟩ := reflected_choice v r f.bound pre Q small hi
    obtain ⟨t,h⟩ := ord b w.1
    exact ⟨b,lt,_,_,t,h,trivial⟩
  obtain ⟨L,high⟩ := cuts.choose f.tower.lim.pos
  let J (i : Ord) := max (F i)
    (max (L i).index (max (L i).carrier.rank (L i).relation.rank))
  have stage := r.stage K le_rfl
  have short (i) (hi : i < Ω.ord) : J i < Ω.ord := by
    have e := (L i).order
    exact max_lt (small i hi) (max_lt ((stage.same _).mpr e.high)
      (max_lt (mem_vonNeumann.mp (stage.small e.base.conditions))
        (mem_vonNeumann.mp (stage.small e.base.order))))
  have relax (i : Ord) (h : Good Ω E K A J i) : Good Ω E K A F i :=
    h.relax (fun _ _ => le_max_left _ _)
  have on : OuterOrders s (E K) P R Ω.ord (Good Ω E K A J) := by
    intro i _ h
    obtain ⟨t,o⟩ := ord _ (relax i h)
    exact ⟨_,_,t,o,h.regularOrder⟩
  have supply := reflected_links v r f.bound build start pre Q ranks short
  obtain ⟨c,pres,links,named,exp⟩ := present_links f l u supply on hp
    ((cutNames_countable (Θ := Ω.ord) L).union ha) V
  refine ⟨c,Good Ω E K A J ∘ up c.π,pres,fun i h => relax _ h,links,?_,
    fun x hx => named x (Or.inr hx),exp⟩
  apply c.small_from_tables L high (fun x hx => named x (Or.inl hx))
  intro δ h i hi
  exact max_lt_iff.mp (max_lt_iff.mp (h.closed _ hi)).2

theorem present_common (v : Vopenka Ω) (r : Ready Ω E K) (build : Build E φ K)
    (start : E 0 = vonNeumann Ω.ord)
    (pre : Prefix Ω A (Iteration.Direct (E K))) (Q : Z → Prop)
    (ranks : ∀ t < Ω.ord, A 2 t = rankIn (E K) t)
    (small : ∀ t < Ω.ord, F t < Ω.ord)
    (f : Frame Ω.ord E g K) (l : Laws P R) (u : UnionOrder s (E K) P R)
    (ord : ∀ i, Good Ω E K A F i → ∃ t, CutOrder s (E K) P R i (A 0 i) (A 1 i) t)
    {p : Z} (hp : p ∈ P) {a : Set Z} (ha : a.Countable) (V : ℕ → Z → Prop) :
    ∃ (c : PresentedFrame s E g Ω.ord K P R) (B : Ord → Prop),
      (∃ r ∈ c.G, c.π r = p) ∧ (∀ i, B i → Good Ω E K A F (up c.π i)) ∧
        c.HasLinks B ∧ c.Small B ∧
        (∀ x ∈ a, Named c.M c.π x) ∧ ∀ i, Expanded c.M c.N c.π (V i) := by
  have t : Prefix Ω A (Reflected (E K)) :=
    ⟨pre.carrier,pre.order,fun i hi d => pre.low _ hi d.toDirect,pre.refl,
      fun i hi d => pre.project _ hi d.toDirect⟩
  exact present_reflected v r build start t Q ranks small f l u ord hp ha V

end
end UniversalDet.Limit
