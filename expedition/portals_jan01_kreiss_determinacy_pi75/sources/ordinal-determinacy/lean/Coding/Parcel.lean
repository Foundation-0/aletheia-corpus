import Coding.ParcelRead

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open Foundations.Construct
variable {T : Z}

theorem read_subset (m : ModelsZF H) (k : K ∈ H) (s : X ⊆ K)
    {p : Z → Prop} (l : Pred H p) (e : ∀ z ∈ K, p z ↔ z ∈ X) : X ∈ H := by
  have eq : X = K.sep p := by
    ext z
    exact ⟨fun b => mem_sep.mpr ⟨s b,(e _ (s b)).mpr b⟩,
      fun a => (e _ (mem_sep.mp a).1).mp (mem_sep.mp a).2⟩
  rw [eq]
  exact Rel.sep m k l

theorem recover (m : ModelsZF D) (t : Theta D K) (f : pairOp D K K K K F)
    (d : PackedSet D K F X P R T A) (s : X ⊆ K) (p : P ⊆ K)
    (r : R ⊆ prod K K) (u : T ⊆ prod (prod K K) K)
    (h : ModelsZF H) (k : K ∈ H) (a : A ∈ H) (b : F ∈ H) :
    X ∈ H ∧ P ∈ H ∧ R ∈ H ∧ T ∈ H := by
  have e := natZ_mem h 0
  have i := natZ_mem h 1
  have j := natZ_mem h 2
  have l := natZ_mem h 3
  have v := h.product k k
  refine ⟨read_subset h k s ?_ (fun _ z => tag_zero m t f d z),
    read_subset h k p ?_ (fun _ z => tag_one m t f d z),
    read_subset h v r ?_ (fun _ z => tag_two m t f d z),
    read_subset h (h.product v k) u ?_ (fun _ z => tag_three m t f d z)⟩
  · model
  · model
  · model
  · unfold left right
    model

/-- Package a parameter, conditions, the binary order and the ternary
bit relation as one subset of Θ. An arbitrary ZF submodel containing
that subset and Θ recovers all four sets by separation. -/
theorem package (m : ModelsZF D) (t : Theta D K)
    (hx : X ∈ D) (hp : P ∈ D) (hr : R ∈ D) (ht : T ∈ D)
    (sx : X ⊆ K) (sp : P ⊆ K) (sr : R ⊆ prod K K) (st : T ⊆ prod (prod K K) K) :
    ∃ A ∈ D, A ⊆ K ∧ OrdinalDefinition.only packOp D K (pair X P) R T A ∧
      ∀ H, ModelsZF H → H ⊆ D → K ∈ H → A ∈ H → X ∈ H ∧ P ∈ H ∧ R ∈ H ∧ T ∈ H := by
  obtain ⟨F,b,⟨f,_⟩,_,_,q⟩ := pairing m t
  obtain ⟨A,a,d⟩ := packed_set m t.1 b hx hp hr ht
  refine ⟨_,a,d.1,⟨(pack_iff m t f b hx hp).mpr d,?_⟩,?_⟩
  · intro B _ v
    have e := (pack_iff m t f b hx hp).mp v
    ext z
    exact ⟨fun p => (d.2 _ (e.1 p)).mpr ((e.2 _ (e.1 p)).mp p),
      fun p => (e.2 _ (d.1 p)).mpr ((d.2 _ (d.1 p)).mp p)⟩
  intro H h s k z
  exact recover m t f d sx sp sr st h k z (q H h s k).1

theorem parcel (m : ModelsZF D) (t : Theta D K)
    (hx : X ∈ D) (hp : P ∈ D) (hr : R ∈ D) (ht : T ∈ D)
    (sx : X ⊆ K) (sp : P ⊆ K) (sr : R ⊆ prod K K) (st : T ⊆ prod (prod K K) K) :
    ∃ A ∈ D, A ⊆ K ∧ OrdinalDefinition.only packOp D K (pair X P) R T A ∧
      X ∈ sectionL D ∅ A ∧ P ∈ sectionL D ∅ A ∧ R ∈ sectionL D ∅ A ∧ T ∈ sectionL D ∅ A := by
  obtain ⟨A,a,r,g,q⟩ := package m t hx hp hr ht sx sp sr st
  obtain ⟨s,h,o,u,_⟩ := inner m a t.1 t.2.1 r
  exact ⟨_,a,r,g,q _ h s ((o K t.2.1).mpr t.1) u⟩

end
end VerificationMaster.Coding
