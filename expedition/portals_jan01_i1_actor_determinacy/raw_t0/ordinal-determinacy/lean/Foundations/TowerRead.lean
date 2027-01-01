import Foundations.TowerNames

/-! Uniformly recovering pairs (x,j(x)) from a bounded membership
relation. Any representative with constant value x on the old samples
computes the same answer. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

def Diagram (W D g S R : Z) :=
  (∀ z ∈ R, ∃ p ∈ S, ∃ q ∈ S, z = pair p q) ∧
    ∀ p ∈ S, ∀ q ∈ S, pair p q ∈ R ↔ Arrow W D g p q

theorem diagram_code (d l s r : ι) :
    Expressible (fun W v => Diagram W (v d) (v l) (v s) (v r)) := by
  unfold Diagram
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  exact arrow_code _ _ _ _

theorem edges_sub {W : Z} : edges W D g S ⊆ prod S S := by
  unfold edges filterPairs
  exact sep_subset

theorem diagram_iff {W R : Z} : Diagram W D g S R ↔ R = edges W D g S := by
  constructor
  · rintro ⟨h,k⟩
    ext z
    constructor
    · intro t
      obtain ⟨p,hp,q,hq,rfl⟩ := h _ t
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hp,hq⟩,(k _ hp _ hq).mp t⟩
    intro t
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (edges_sub t)
    exact (k _ hp _ hq).mpr (pair_filterPairs.mp t).2
  rintro rfl
  exact ⟨fun _ t => mem_prod.mp (edges_sub t),
    fun _ hp _ hq => pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨hp,hq⟩))⟩

def Describe (W D g S x z : Z) :=
  ∃ y ∈ W, z = pair x y ∧ ∃ f ∈ S, (∀ a ∈ D, Reads W f a x) ∧
    ∃ R ∈ W, Diagram W D g S R ∧ Foundation.Label W S R f y

def Mapping : Forcing.Binary (Fin 3) := fun W v => Describe W (v 0) (v 1) (v 2)

theorem mapping_code : Definable Mapping := by
  intro β v x z
  unfold Mapping Describe
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.boundedAll
    exact reads_code _ _ _
  apply Expressible.bound
  apply Expressible.conj (diagram_code _ _ _ _)
  unfold Foundation.Label Foundation.Labels
  firstOrder

theorem Founded.describe (w : Founded M κ g) (hb : B ∈ M) (t : B.IsTransitive)
    (hx : x ∈ B) (z : Z) :
    Describe (extension M g) (Samples M κ) g (roster M κ B) x z ↔ z = pair x (w.map x) := by
  have m := w.model.1
  have b := w.forcing
  have v := b.zf w.gen
  have s := b.ground w.gen
  have n : B.Nonempty := ⟨_,hx⟩
  have xm := m.trans _ hb hx
  constructor
  · rintro ⟨y,hy,rfl,p,hp,k,R,_,d,l⟩
    obtain rfl := diagram_iff.mp d
    obtain ⟨f,rfl,q⟩ := roster_rep m hp
    have e : w.value f = w.map x := by
      rw [w.map_eq xm,w.eq_value]
      exact w.toRun.always (fun _ h => ((read_up m s f h).mp (k _ h)).trans
        (Rep.get_const _ _ _ h).symm)
    obtain ⟨a,r⟩ := w.label hb t n q
    exact pair_inj.mpr ⟨rfl,(Foundation.Label.unique v hp hy a l r).trans e⟩
  rintro rfl
  rw [w.map_eq xm]
  have q := Rep.constant_into m w.card xm hx
  obtain ⟨a,r⟩ := w.label hb t n q
  exact ⟨_,a,rfl,_,q.mem m w.card,fun _ h => (read_up m s _ h).mpr (Rep.get_const _ _ _ h),
    _,w.toRun.diagram_mem hb,diagram_iff.mpr rfl,r⟩

end
end UniversalDet.Foundations.Tower
