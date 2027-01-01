import UniversalDet.LimitUnion
import UniversalDet.ForcingRegular

/-!
# A single countable diagonal and its exterior generic

The hypotheses on the uncollapsed order concern the set-coded relation
and its uniform presentation, with no generic, forcing theorem or choice
of a sequence of extensions in the premises.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Search.Code Forcing

variable {M N P R A S U T : Z} {π : Z → Z} {s : Presentation}
    {θ Θ κ K : Ord} {D E : Ord → Z} {d g : Ord → Ord}

theorem high_separating {a : Set Z} (hc : a.Countable) (V : ℕ → Z → Prop) :
    ∃ (M N : Z) (π : Z → Z), Map M N π ∧ Separates M ∧ (∀ x ∈ a, Named M π x) ∧
      ∀ i, Expanded M N π (V i) := by
  let b := insert omegaZ a
  have : Countable b := hc.insert _
  let η := ⨆ x : b, x.val.rank + 1
  have hi (x : Z) (hx : x ∈ b) : x ∈ vonNeumann η :=
    mem_vonNeumann.mpr (Ordinal.lt_iSup_add_one (fun x : b => x.val.rank) ⟨x,hx⟩)
  obtain ⟨M,π,e,r,u⟩ := map_in (a := a) (isTransitive_vonNeumann η) (hi _ (Or.inl rfl))
    (fun x hx => hi x (Or.inr hx)) hc V
  have h : Separates (vonNeumann η) :=
    fun _ _ _ _ _ hx => mem_vonNeumann_of_subset sep_subset hx
  exact ⟨M,_,π,e,e.sep h,r,u⟩

theorem separating_frame (f : Frame Θ E g K) {a : Set Z} (ha : a.Countable)
    (V : ℕ → Z → Prop) :
    ∃ (M N : Z) (π : Z → Z) (θ : Ord) (D : Ord → Z) (d : Ord → Ord) (T : Z) (κ : Ord),
      Collapse M N π θ Θ D E d g T ∧ up π κ = K ∧ Frame θ D d κ ∧
      Separates M ∧ (∀ x ∈ a, Named M π x) ∧ ∀ i, Expanded M N π (V i) := by
  obtain ⟨F,high⟩ := f.family
  let c := table Θ (fun i => (g i).toZFSet)
  have hc : (insert Θ.toZFSet (insert (table Θ E) (insert c (parameters F ∪ a)))).Countable :=
    ((((parameters_countable F).union ha).insert _).insert _).insert _
  obtain ⟨M,N,π,e,sep,named,exp⟩ := high_separating hc V
  obtain ⟨θ,h⟩ := height_of_named e (named _ (Or.inl rfl))
  obtain ⟨D,T,r⟩ := tables_exist h (named _ (Or.inr (Or.inl rfl)))
  obtain ⟨d,q⟩ := collapse_bounds r f.tower (named _ (Or.inr (Or.inr (Or.inl rfl))))
  have names (x : Z) (hx : x ∈ parameters F ∪ a) : Named M π x :=
    named x (Or.inr (Or.inr (Or.inr hx)))
  obtain ⟨k,_,eq,fr⟩ := q.frame f F high (fun x hx => names x (Or.inl hx))
  exact ⟨M,N,π,θ,D,d,T,k,q,eq,fr,sep,fun x hx => names x (Or.inr hx),exp⟩

/-- A record with an actual set-valued filter G, plus the names of
the full carrier and relation. M is the countable outer universe.
The inner ground is D κ. -/
structure PresentedFrame (s : Presentation) (E : Ord → Z) (g : Ord → Ord)
    (Θ K : Ord) (P R : Z) where
  M : Z
  N : Z
  π : Z → Z
  θ : Ord
  D : Ord → Z
  d : Ord → Ord
  T : Z
  κ : Ord
  carrier : Z
  relation : Z
  G : Z
  collapse : Collapse M N π θ Θ D E d g T
  point : up π κ = K
  frame : Frame θ D d κ
  carrier_eq : π carrier = P
  relation_eq : π relation = R
  presented : Presented s M (D κ) G carrier relation

theorem present (f : Frame Θ E g K)
    (l : Laws P R) (u : UnionOrder s (E K) P R) {p : Z} (hp : p ∈ P)
    {a : Set Z} (ha : a.Countable) (V : ℕ → Z → Prop) :
    ∃ c : PresentedFrame s E g Θ K P R,
      (∃ r ∈ c.G, c.π r = p) ∧ (∀ x ∈ a, Named c.M c.π x) ∧
        ∀ i, Expanded c.M c.N c.π (V i) := by
  have hc : (insert P (insert R (insert p a))).Countable := ((ha.insert _).insert _).insert _
  obtain ⟨M,N,π,θ,D,d,T,k,c,eq,fr,sep,named,exp⟩ := separating_frame f hc V
  obtain ⟨A,hA,ea⟩ := named _ (Or.inl rfl)
  obtain ⟨S,hS,es⟩ := named _ (Or.inr (Or.inl rfl))
  obtain ⟨r,hr,er⟩ := named _ (Or.inr (Or.inr (Or.inl rfl)))
  have h : r ∈ A := by rw [c.elem.mem hr hA,er,ea]; exact hp
  have o : Laws (π A) (π S) := by rwa [ea,es]
  have v : UnionOrder s (π (D k)) (π A) (π S) := by rwa [c.stage _ fr.bound,eq,ea,es]
  obtain ⟨G,pg,hg⟩ := c.toMap.through sep (c.inside _ fr.bound) hA hS o v h
  exact ⟨⟨M,N,π,θ,D,d,T,k,A,S,G,c,eq,fr,ea,es,pg⟩,⟨r,hg,er⟩,
    fun x hx => named _ (Or.inr (Or.inr (Or.inr hx))),exp⟩

namespace PresentedFrame
variable (c : PresentedFrame s E g Θ K P R)

theorem stage : c.π (c.D c.κ) = E K :=
  (c.collapse.stage _ c.frame.bound).trans (congrArg _ c.point)

theorem truth : Iteration.Interprets s.code.uniform (c.D c.κ)
    (Forcing.extension (c.D c.κ) c.G) c.G :=
  c.presented.truth (eval_extension _ _)

theorem project {U A S : Z} (hu : U ∈ c.M) (ha : A ∈ c.M) (hs : S ∈ c.M)
    (l : Laws (c.π A) (c.π S)) (u : UnionOrder s (c.π U) (c.π A) (c.π S))
    (p : Projection P R (c.π A) (c.π S)) :
    Presented s c.M U (c.G ∩ A) A S := by
  have h := c.presented
  have h' : Projection (c.π c.carrier) (c.π c.relation) (c.π A) (c.π S) := by
    rwa [c.carrier_eq,c.relation_eq]
  exact projected h hu ha hs (c.collapse.laws_down ha hs l)
    (c.collapse.union hu ha hs l u)
    (c.collapse.project h.order.conditions h.order.order ha hs h')

end PresentedFrame
end
end UniversalDet.Limit
