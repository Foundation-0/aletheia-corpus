import UniversalDet.LimitUnbounded

/-!
# Common critical points admitting cofinal small cuts

All restrictions and ranks in the statement below are taken before
choosing either generic. The estimates at a critical point are given
for every generic over the same exterior carrier.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

def SmallCuts (s : Presentation) (D P R : Z) (δ : Ord) :=
  ∀ η < δ, ∃ b > η, b < δ ∧
    ∃ A S t, max A.rank S.rank < δ ∧ CutOrder s D P R b A S t

def CommonCuts (s : Presentation) (U D P R : Z) :=
  ∀ i : Ord, i.toZFSet ∈ D → ∃ δ > i, SmallCuts s D P R δ ∧
    ∃ A S t, CutOrder s D P R δ A S t ∧
      ∀ H, Generic U P R H → ExtendibleIn (extension D H) δ ∧ Estimates D H A δ

variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord}
    {Θ K : Ord} {P R : Z} {B : Ord → Prop} {H : CutData}

namespace PresentedFrame
variable (c : PresentedFrame s E g Θ K P R)

def Small (B : Ord → Prop) : Prop :=
  ∀ δ < c.θ, B δ → SmallCuts s (c.D c.κ) c.carrier c.relation δ

theorem common_cuts (links : c.HasLinks B) (w : c.Structured B) (sm : c.Small B) :
    CommonCuts s c.M (c.D c.κ) c.carrier c.relation := by
  intro i hi
  obtain ⟨δ,lt,hd,k,A,S,t,h,e⟩ := c.common links w hi
  exact ⟨δ,lt,sm _ ((c.point_iff _).mpr hd) k,A,S,t,h.toCutOrder,e⟩

theorem rank_down {δ : Ord} (hd : δ < c.θ) {x : Z} (hx : x ∈ c.D c.κ)
    (k : (c.π x).rank < up c.π δ) : x.rank < δ := by
  have h := c.inner.elem.mem hx (c.presented.union.model.rank_mem ((c.point_iff δ).mp hd))
  rw [c.inner_rank hd] at h
  exact (rankIn_iff.mp (h.mpr (rankIn_iff.mpr ⟨c.inner.elem.maps hx,k⟩))).2

theorem small_from_tables (F : Ord → Selection s (E K) P R H)
    (high : ∀ i < Θ, i < (F i).index)
    (names : ∀ x ∈ cutNames Θ F, Named c.M c.π x)
    (closed : ∀ δ, B δ → ∀ i < δ, (F i).index < δ ∧
      max (F i).carrier.rank (F i).relation.rank < δ) : c.Small (B ∘ up c.π) := by
  intro δ hd k i hi
  have ht := hi.trans hd
  let w := F (up c.π i)
  have high' := high _ (c.collapse.below ht)
  obtain ⟨sl,small⟩ := closed _ k _ ((c.collapse.lt (c.collapse.mem ht)
    (c.collapse.mem hd)).mp hi)
  have named : Named c.M c.π w.index.toZFSet :=
    c.collapse.read_table (E := fun i => (F i).index.toZFSet) (names _ (Or.inl rfl)) ht
  obtain ⟨b,hb,eb⟩ := c.collapse.pull_ord named ((c.outer_iff _).mpr w.order.high)
  have lt := (c.collapse.lt (c.collapse.mem ht) (c.collapse.mem hb)).mpr (high'.trans_eq eb.symm)
  have bd := (c.collapse.lt (c.collapse.mem hb) (c.collapse.mem hd)).mpr (eb.trans_lt sl)
  obtain ⟨A,hA,eA⟩ := c.collapse.read_table (E := fun i => (F i).carrier)
    (names _ (Or.inr (Or.inl rfl))) ht
  obtain ⟨S,hS,eS⟩ := c.collapse.read_table (E := fun i => (F i).relation)
    (names _ (Or.inr (Or.inr (Or.inl rfl)))) ht
  obtain ⟨t,hz,ez⟩ := c.collapse.read_table (E := fun i => (F i).top)
    (names _ (Or.inr (Or.inr (Or.inr rfl)))) ht
  have h : CutOrder s (c.D c.κ) c.carrier c.relation b A S t := by
    apply c.cut hb hA hS hz
    rw [eb,eA,eS,ez]
    exact w.order
  obtain ⟨x,y⟩ := max_lt_iff.mp small
  exact ⟨b,lt,bd,A,S,t,max_lt (c.rank_down hd h.base.conditions (by rwa [eA]))
    (c.rank_down hd h.base.order (by rwa [eS])),h⟩

end PresentedFrame
end
end UniversalDet.Limit
