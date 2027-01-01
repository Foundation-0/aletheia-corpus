import UniversalDet.LimitPullLinks

/-!
# One presentation carrying all links and their good cuts

The same ordinal-indexed carrier, order and top tables are read
at the critical point, the source, the jump and the target. The
generic and the named outer universe are chosen only once.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord}
    {Θ K : Ord} {P R D : Z} {B : Ord → Prop}

def OuterOrders (s : Presentation) (D P R : Z) (Θ : Ord) (B : Ord → Prop) :=
  ∀ i < Θ, B i → ∃ A S t, CutOrder s D P R i A S t ∧ RegularOrder i A S

structure LinkedCut (s : Presentation) (D P R : Z) (π : Z → Z)
    (i : Ord) (A S t : Z) : Prop extends CutOrder s D P R i A S t where
  regular : RegularOrder (up π i) (π A) (π S)

namespace PresentedFrame
variable (c : PresentedFrame s E g Θ K P R)

def Cut (i : Ord) (A S t : Z) : Prop :=
  LinkedCut s (c.D c.κ) c.carrier c.relation c.π i A S t

def Orders (B : Ord → Prop) : Prop :=
  ∀ i < c.θ, B i → ∃ A S t, c.Cut i A S t

def HasLinks (B : Ord → Prop) : Prop := RankLinks c.θ (c.D c.κ) B ∧ c.Orders B

theorem read_orders (A S t : Ord → Z)
    (a : Named c.M c.π (table Θ A)) (r : Named c.M c.π (table Θ S))
    (u : Named c.M c.π (table Θ t))
    (ok : ∀ i < Θ, B i → CutOrder s (E K) P R i (A i) (S i) (t i) ∧
        RegularOrder i (A i) (S i)) : c.Orders (B ∘ up c.π) := by
  intro b hb h
  obtain ⟨X,hx,ex⟩ := c.collapse.read_table a hb
  obtain ⟨Y,hy,ey⟩ := c.collapse.read_table r hb
  obtain ⟨z,hz,ez⟩ := c.collapse.read_table u hb
  obtain ⟨k,l⟩ := ok _ (c.collapse.below hb) h
  refine ⟨X,Y,z,c.cut hb hx hy hz ?_,?_⟩
  · rwa [ex,ey,ez]
  · rwa [ex,ey]

theorem cofinal_orders (h : c.HasLinks B) :
    ∀ i < c.θ, ∃ b > i, b < c.θ ∧ B b ∧ ∃ A S t, c.Cut b A S t := by
  intro i hi
  obtain ⟨b,lt,hb,q,_⟩ := h.1 i hi
  exact ⟨b,lt,hb,q,h.2 _ hb q⟩

end PresentedFrame

theorem present_links (f : Frame Θ E g K) (l : Laws P R) (u : UnionOrder s (E K) P R)
    (links : RankLinks Θ (E K) B) (ord : OuterOrders s (E K) P R Θ B)
    {p : Z} (hp : p ∈ P) {a : Set Z} (ha : a.Countable) (V : ℕ → Z → Prop) :
    ∃ c : PresentedFrame s E g Θ K P R,
      (∃ r ∈ c.G, c.π r = p) ∧ c.HasLinks (B ∘ up c.π) ∧ (∀ x ∈ a, Named c.M c.π x) ∧
        ∀ i, Expanded c.M c.N c.π (V i) := by
  obtain ⟨L,high⟩ := links.ladders f.tower.lim.pos
  unfold OuterOrders at ord
  choose! A S t ok using ord
  have cnt := ((((ladderNames_countable L).union ha).insert (table Θ t)).insert
    (table Θ S)).insert (table Θ A)
  obtain ⟨c,w,named,exp⟩ := present f l u hp cnt V
  have names (x : Z) (hx : x ∈ ladderNames L ∪ a) := named x
    (Or.inr (Or.inr (Or.inr hx)))
  exact ⟨c,w,⟨c.pull_ladders L high (fun x h => names x (.inl h)),c.read_orders A S t
    (named _ (.inl rfl)) (named _ (.inr (.inl rfl))) (named _ (.inr (.inr (.inl rfl)))) ok⟩,
    fun x h => names x (.inr h),exp⟩

theorem present_good {Ω : Cardinal.{0}} {φ : Rule} {A : ℕ → Ord → Z} {F : Ord → Ord}
    (v : Vopenka Ω) (r : Ready Ω E K) (build : Build E φ K)
    (start : E 0 = vonNeumann Ω.ord)
    (pre : Prefix Ω A (Iteration.Direct (E K))) (Q : Z → Prop)
    (ranks : ∀ t < Ω.ord, A 2 t = rankIn (E K) t)
    (small : ∀ t < Ω.ord, F t < Ω.ord)
    (f : Frame Ω.ord E g K) (l : Laws P R) (u : UnionOrder s (E K) P R)
    (ord : ∀ i, Good Ω E K A F i → ∃ t, CutOrder s (E K) P R i (A 0 i) (A 1 i) t)
    {p : Z} (hp : p ∈ P) {a : Set Z} (ha : a.Countable) (V : ℕ → Z → Prop) :
    ∃ c : PresentedFrame s E g Ω.ord K P R,
      (∃ r ∈ c.G, c.π r = p) ∧ c.HasLinks (Good Ω E K A F ∘ up c.π) ∧
        (∀ x ∈ a, Named c.M c.π x) ∧ ∀ i, Expanded c.M c.N c.π (V i) := by
  apply present_links f l u (rank_links v r f.bound build start pre Q ranks small) _ hp ha V
  intro i _ h
  obtain ⟨t,cut⟩ := ord i h
  exact ⟨_,_,t,cut,h.regularOrder⟩

end
end UniversalDet.Limit
