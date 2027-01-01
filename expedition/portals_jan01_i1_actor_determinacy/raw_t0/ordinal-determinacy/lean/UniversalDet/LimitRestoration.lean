import UniversalDet.LimitRun

/-!
# A single restoration using the iteration theorem on countable grounds

The tower E has been verified only up to K. The auxiliary hull frame
is allowed to be on another sequence X with the very same ground at J.
We use X=E for the final diagonal and the constant padding for a
successor. All chosen links, their graphs and the cut properties come
from the already verified segment of E.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing
variable {r : Recurrence.Rule} {Ω : Cardinal.{0}} {φ : Rule} {K J : Ord}
    {E X : Ord → Z} {g : Ord → Ord} {S : Stages.Series}

theorem System.orders (w : System r (E K) S) {F : Ord → Ord} :
    OuterOrders (presentation w.code) (E K) (carrier (E K) S) (relation (E K) S)
      Ω.ord (Good Ω E K (labels (E K) S) F) := by
  intro i _ h
  exact ⟨_,_,_,w.cut_order h.reflected,h.regularOrder⟩

theorem System.cuts (w : System r (E K) S)
    (v : Vopenka Ω) (ready : Ready Ω E K) (hk : K < Ω.ord) :
    ExteriorCuts (presentation w.code) (E K) (carrier (E K) S) (relation (E K) S)
      Ω.ord (fun _ _ _ _ => True) := by
  intro i hi
  obtain ⟨b,lt,h⟩ := reflected_choice v ready hk (w.prefix_data (ready.stage K le_rfl))
    (fun _ => False) (F := id) (fun _ x => x) hi
  exact ⟨b,lt,_,_,_,w.cut_order h.1.reflected,trivial⟩

theorem Complete.present (l : Complete r) (w : System r (E K) S)
    (v : Vopenka Ω) (ready : Ready Ω E K) (hk : K < Ω.ord)
    (build : Build E φ K) (start : E 0 = vonNeumann Ω.ord)
    (f : Frame Ω.ord X g J) (same : X J = E K)
    {p : Z} (hp : p ∈ carrier (E K) S) {a : Set Z} (ha : a.Countable)
    (V : ℕ → Z → Prop) :
    ∃ (c : PresentedFrame (presentation w.code) X g Ω.ord J
        (carrier (E K) S) (relation (E K) S)) (B : Ord → Prop),
      (∃ x ∈ c.G, c.π x = p) ∧ c.Supported B ∧
        (∀ x ∈ a, Named c.M c.π x) ∧ ∀ i, Expanded c.M c.N c.π (V i) := by
  have b := ready.basis v hk build start
  obtain ⟨Zs,ct,data⟩ := b.tables
  have old : ExteriorCuts (presentation w.code) (X J) (carrier (E K) S) (relation (E K) S)
      Ω.ord (fun _ _ _ _ => True) := by
    rw [same]
    exact w.cuts v ready hk
  obtain ⟨L,high⟩ := old.choose f.tower.lim.pos
  let F (i : Ord) := max (L i).index (max (L i).carrier.rank (L i).relation.rank)
  have stage := ready.stage K le_rfl
  have stage' : Limit.Stage Ω (X J) := same.symm ▸ stage
  have small (i : Ord) (_ : i < Ω.ord) : F i < Ω.ord :=
    max_lt ((stage'.same _).mpr (L i).order.high) (max_lt
      (mem_vonNeumann.mp (stage'.small (L i).order.base.conditions))
      (mem_vonNeumann.mp (stage'.small (L i).order.base.order)))
  let B := Good Ω E K (labels (E K) S) F
  have links : RankLinks Ω.ord (X J) B := by
    rw [same]
    exact reflected_links v ready hk build start (w.prefix_data stage)
      (fun _ => False) (fun _ _ => rfl) small
  have order : OuterOrders (presentation w.code) (X J) (carrier (E K) S) (relation (E K) S)
      Ω.ord B := by rw [same]; exact w.orders
  have u : UnionOrder (presentation w.code) (X J) (carrier (E K) S) (relation (E K) S) := by
    rw [same]
    exact w.union
  obtain ⟨c,gen,h,named,exp⟩ := present_links f w.laws u links order hp
    ((cutNames_countable (Θ := Ω.ord) L).union (ct.union ha)) V
  have eq := c.stage.trans same
  have base := data c.collapse.toMap c.presented.ground eq
    (fun x hx => named x (Or.inr (Or.inl hx)))
  have reflect (i : Ord) (hi : i < c.θ) (k : B (up c.π i)) : Reflected (c.D c.κ) i := by
    have e := c.inner
    rw [same] at e
    have low := (c.point_iff _).mp hi
    exact ⟨(Iteration.direct_map e.elem base.model b.model low).mpr (k.direct K le_rfl),
      cut_elementary e.elem base.model b.model.trans low (k.reflect K le_rfl)⟩
  have structured := c.structured_of (B := B ∘ up c.π)
    (l.formed w.code _ base c.inner.count) reflect
  have smalls : c.Small (B ∘ up c.π) := by
    have read : ∀ x ∈ cutNames Ω.ord L, Named c.M c.π x := fun _ hx => named _ (Or.inl hx)
    have closed (δ : Ord) (hδ : B δ) (i : Ord) (hi : i < δ) :
        (L i).index < δ ∧ max (L i).carrier.rank (L i).relation.rank < δ :=
      max_lt_iff.mp (hδ.closed i hi)
    exact c.small_from_tables L high read closed
  exact ⟨c,_,gen,⟨base,h,structured,smalls⟩,fun _ hx => named _ (Or.inr (Or.inr hx)),exp⟩

end
end UniversalDet.Limit.Family
