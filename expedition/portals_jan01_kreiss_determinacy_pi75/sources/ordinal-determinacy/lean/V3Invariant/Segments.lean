import V3Invariant.Step
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet

theorem type_eq (t : Cutoffs.OrderType D (imageSupport j X) Y)
    (o : X.IsOrdinal) (e : ∀ a ∈ X, ∀ b ∈ X, a ∈ b ↔ j a ∈ j b) : Y = X := by
  obtain ⟨_,p,F,_,h,d,k⟩ := t
  have pts (y : Z) (i : y ∈ Y) : ∃ x ∈ X, j x = ev F y := by
    obtain ⟨⟨x,a⟩,g⟩ := mem_range.mp (value h i)
    exact ⟨_,a,g⟩
  have hit (x : Z) (i : x ∈ X) : ∃ y ∈ Y, ev F y = j x :=
    d _ (mem_range.mpr ⟨⟨_,i⟩,rfl⟩)
  have eq (y : Z) (i : y ∈ Y) (x : Z) (a : x ∈ X) (g : j x = ev F y) : y = x := by
    induction y using ZFSet.inductionOn generalizing x with
    | _ y ih =>
      ext z
      constructor
      · intro q
        have r := p.mem_trans q i
        obtain ⟨l,t,b⟩ := pts z r
        have s := (k _ r _ i).mp q
        rw [← g,← b] at s
        rwa [ih z q r l t b,e _ t _ a]
      intro q
      have r := o.mem_trans q a
      obtain ⟨l,t,b⟩ := hit z r
      have s := (e _ r _ a).mp q
      rw [g,← b,← k _ t _ i] at s
      rwa [← ih l s t z r b.symm]
  ext z
  constructor
  · intro a
    obtain ⟨x,r,w⟩ := pts z a
    rwa [eq z a x r w]
  intro a
  obtain ⟨y,r,w⟩ := hit z a
  rwa [← eq y r z a w.symm]

def Segment (D b x u : Z) :=
  Listing.OrdinalTest u ∧ ∃ a ∈ D, (∀ z ∈ D, z ∈ a ↔ z ∈ b ∧ z ∈ x) ∧
    ∃ F ∈ D, IsFunc u a F ∧ (∀ y ∈ a, ∃ i ∈ u, pair i y ∈ F) ∧
      ∀ i ∈ u, ∀ l ∈ u, ∀ y ∈ a, ∀ z ∈ a, pair i y ∈ F → pair l z ∈ F → (i ∈ l ↔ y ∈ z)

theorem segment_code (b x u : ι) :
    Expressible (fun M v=> Segment M (v b) (v x) (v u)) := by
  unfold Segment Listing.OrdinalTest
  firstOrder

theorem segment_iff (m : ModelsZF D) (h : b ∈ D) (r₀ : x ∈ D) (p : u ∈ D) :
    Segment D b x u ↔ Cutoffs.OrderType D (b ∩ x) u := by
  constructor
  · rintro ⟨o,a,i,k,F,f,t,c,e⟩
    have r : a = b ∩ x := by
      ext y
      rw [mem_inter]
      exact ⟨fun z=>(k _ (m.trans _ i z)).mp z,fun z=>(k _ (m.trans _ h z.1)).mpr z⟩
    rw [← r]
    refine ⟨p,Listing.ordinal_iff.mp o,F,f,t,?_,?_⟩
    · intro y j
      obtain ⟨i,l,s⟩ := c y j
      exact ⟨i,l,ev_eq (isFunc_iff.mp t).2.1 s⟩
    exact fun _ i _ l=>e _ i _ l _ (value t i) _ (value t l) (entry t i) (entry t l)
  rintro ⟨_,o,F,f,t,c,e⟩
  refine ⟨Listing.ordinal_iff.mpr o,_,m.intersection h r₀,fun _ _=>mem_inter,F,f,t,?_,?_⟩
  · intro y j
    obtain ⟨i,l,rfl⟩ := c y j
    exact ⟨i,l,entry t l⟩
  intro i s l a y _ z _ d b
  rw [← ev_eq (isFunc_iff.mp t).2.1 d,← ev_eq (isFunc_iff.mp t).2.1 b]
  exact e _ s _ a

variable (r : Step M V A B L κ j)
include r

theorem Step.inter (h : b ∈ J M) (o : b.IsOrdinal) (p : x ∈ b) :
    imageSupport j b ∩ j x = imageSupport j x := by
  have q := r.d.inner.zf
  have l := q.trans _ h p
  ext z
  rw [mem_inter]
  constructor
  · rintro ⟨a,c⟩
    obtain ⟨⟨i,e⟩,rfl⟩ := mem_range.mp a
    exact mem_range.mpr ⟨⟨_,(r.jJ.mem (q.trans _ h e) l).mpr c⟩,rfl⟩
  intro a
  obtain ⟨⟨i,e⟩,rfl⟩ := mem_range.mp a
  exact ⟨mem_range.mpr ⟨⟨_,o.mem_trans e p⟩,rfl⟩,(r.jJ.mem (q.trans _ l e) l).mp e⟩

theorem Step.seed_mem (h : b ∈ J M) (w : b.rank < κ) :
    imageSupport j b ∈ J V :=
  r.v.inner.zf.trans _ (r.jJ.maps (countable_in r.d.inner.zf h)) (r.domain _ h w)

theorem Step.segment (h : b ∈ J M) (o : b.IsOrdinal) (w : b.rank < κ) (p : x ∈ b) (l : u ∈ J V) :
    Segment (J V) (imageSupport j b) (j x) u ↔ u = x := by
  have m := r.d.inner.zf
  have v := r.v.inner.zf
  have i := m.trans _ h p
  have y := o.mem p
  have z := r.jJ.maps i
  have q := r.seed_mem h w
  rw [segment_iff v q z l,r.inter h o p]
  have g (a b : Z) (s : a ∈ x) (t : b ∈ x) : a ∈ b ↔ j a ∈ j b :=
    r.jJ.mem (m.trans _ i s) (m.trans _ i t)
  have k {a : Z} (t : Cutoffs.OrderType (J V) (imageSupport j x) a) : a = x :=
    type_eq t y (fun _ s _ t=>g _ _ s t)
  refine ⟨k,?_⟩
  intro a
  have sub : imageSupport j x ⊆ j x := by
    intro t b
    obtain ⟨⟨z,c⟩,rfl⟩ := mem_range.mp b
    exact (r.jJ.mem (m.trans _ i c) i).mp c
  have b : imageSupport j x ∈ J V := by rw [← r.inter h o p]; exact v.intersection q z
  have code : Expressible (fun _ (t : Fin 1 → Z)=> Listing.OrdinalTest (t 0)) := by
    unfold Listing.OrdinalTest
    firstOrder
  have ord : (j x).IsOrdinal := Listing.ordinal_iff.mp
    ((code.transfer r.jJ m.trans v.trans (fun _=>x) (fun _=>i)).mp (Listing.ordinal_iff.mpr y))
  obtain ⟨_,t,_⟩ := Cutoffs.enumeration v z ord b sub
  exact (k t).trans a.symm ▸ t

end
end V3Invariant
