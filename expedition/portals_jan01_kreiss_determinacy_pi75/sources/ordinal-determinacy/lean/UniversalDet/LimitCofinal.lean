import UniversalDet.LimitCutOrder

/-!
# Cofinal cuts in one countable presentation

Choose the exterior witnesses before taking the hull and name their
four tables. The auxiliary predicate H keeps track of further data in
the *uncollapsed* universe, for example the chain condition there.
It is not asserted to be absolute. Additional tables can share the hull.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

abbrev CutData := Ord → Z → Z → Z → Prop

variable {P R : Z} {s : Presentation} {E : Ord → Z} {g : Ord → Ord}
    {Θ K : Ord} {H : CutData}

def ExteriorCuts (s : Presentation) (D P R : Z) (Θ : Ord) (H : CutData) :=
  ∀ i < Θ, ∃ b > i, ∃ A S t, CutOrder s D P R b A S t ∧ H b A S t

structure Selection (s : Presentation) (D P R : Z) (H : CutData) where
  index : Ord
  carrier : Z
  relation : Z
  top : Z
  order : CutOrder s D P R index carrier relation top
  extra : H index carrier relation top

theorem ExteriorCuts.choose {D : Z} (cuts : ExteriorCuts s D P R Θ H) (pos : 0 < Θ) :
    ∃ F : Ord → Selection s D P R H, ∀ i < Θ, i < (F i).index := by
  have h (i : Ord) (hi : i < Θ) : ∃ u : Selection s D P R H, i < u.index := by
    obtain ⟨b,lt,A,S,t,o,d⟩ := cuts i hi
    exact ⟨⟨b,A,S,t,o,d⟩,lt⟩
  classical
  let F (i : Ord) := if hi : i < Θ then (h i hi).choose else (h 0 pos).choose
  refine ⟨F,?_⟩
  intro i hi
  unfold F
  rw [dite_eq_left hi]
  exact (h i hi).choose_spec

def cutNames (Θ : Ord) {D : Z} (F : Ord → Selection s D P R H) : Set Z :=
  {table Θ (fun i => (F i).index.toZFSet),table Θ (fun i => (F i).carrier),
    table Θ (fun i => (F i).relation),table Θ (fun i => (F i).top)}

theorem cutNames_countable {D : Z} (F : Ord → Selection s D P R H) :
    (cutNames Θ F).Countable :=
  (((Set.countable_singleton _).insert _).insert _).insert _

namespace PresentedFrame
variable (c : PresentedFrame s E g Θ K P R)

/-- Structural witnesses in the same countable universe, with their
images explicitly retained. -/
def Cuts (H : CutData) : Prop :=
  ∀ i < c.θ, ∃ b > i, b < c.θ ∧ ∃ A ∈ c.M, ∃ S ∈ c.M, ∃ t ∈ c.M,
    CutOrder s (c.D c.κ) c.carrier c.relation b A S t ∧
      H (up c.π b) (c.π A) (c.π S) (c.π t)

theorem named_cuts (F : Ord → Selection s (E K) P R H)
    (high : ∀ i < Θ, i < (F i).index)
    (names : ∀ x ∈ cutNames Θ F, Named c.M c.π x) : c.Cuts H := by
  intro i hi
  let b := up c.π i
  let w := F b
  have named : Named c.M c.π w.index.toZFSet :=
    c.collapse.read_table (E := fun i => (F i).index.toZFSet) (names _ (Or.inl rfl)) hi
  obtain ⟨a,ha,ea⟩ := c.collapse.pull_ord named ((c.outer_iff _).mpr w.order.high)
  have lt := (c.collapse.lt (c.collapse.mem hi) (c.collapse.mem ha)).mpr
    ((high _ (c.collapse.below hi)).trans_eq ea.symm)
  obtain ⟨A,hA,eA⟩ := c.collapse.read_table (E := fun i => (F i).carrier)
    (names _ (Or.inr (Or.inl rfl))) hi
  obtain ⟨S,hS,eS⟩ := c.collapse.read_table (E := fun i => (F i).relation)
    (names _ (Or.inr (Or.inr (Or.inl rfl)))) hi
  obtain ⟨t,ht,et⟩ := c.collapse.read_table (E := fun i => (F i).top)
    (names _ (Or.inr (Or.inr (Or.inr rfl)))) hi
  refine ⟨a,lt,ha,A,hA,S,hS,t,ht,c.cut ha hA hS ht ?_,?_⟩
  · rw [ea,eA,eS,et]
    exact w.order
  · rw [ea,eA,eS,et]
    exact w.extra

/-- Bookkeeping only. The two local estimates still require a separate
argument for the actual common generic. -/
theorem cofinal (cuts : c.Cuts H)
    (est : ∀ b < c.θ, ∀ A ∈ c.M, ∀ S ∈ c.M, ∀ t ∈ c.M,
      CutOrder s (c.D c.κ) c.carrier c.relation b A S t →
      H (up c.π b) (c.π A) (c.π S) (c.π t) → Estimates (c.D c.κ) c.G A b) :
    CofinalCuts s (c.D c.κ) c.G c.carrier c.relation := by
  intro a ha
  obtain ⟨b,lt,hb,A,hA,S,hS,t,ht,o,d⟩ := cuts a ((c.point_iff _).mpr ha)
  exact ⟨b,lt,A,S,t,o,est b hb A hA S hS t ht o d⟩

end PresentedFrame

theorem present_cuts (f : Frame Θ E g K) (l : Laws P R) (u : UnionOrder s (E K) P R)
    (cuts : ExteriorCuts s (E K) P R Θ H) {p : Z} (hp : p ∈ P)
    {a : Set Z} (ha : a.Countable) (V : ℕ → Z → Prop) :
    ∃ c : PresentedFrame s E g Θ K P R,
      (∃ r ∈ c.G, c.π r = p) ∧ c.Cuts H ∧ (∀ x ∈ a, Named c.M c.π x) ∧
        ∀ i, Expanded c.M c.N c.π (V i) := by
  obtain ⟨F,high⟩ := cuts.choose f.tower.lim.pos
  obtain ⟨c,r,named,exp⟩ := present f l u hp ((cutNames_countable (Θ := Θ) F).union ha) V
  exact ⟨c,r,c.named_cuts F high (fun x hx => named x (Or.inl hx)),
    fun x hx => named x (Or.inr hx),exp⟩

end
end UniversalDet.Limit
