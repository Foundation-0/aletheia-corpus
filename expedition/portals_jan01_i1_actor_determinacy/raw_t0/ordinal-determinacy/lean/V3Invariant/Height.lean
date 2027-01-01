import V3Invariant.Hod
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

def First (M K : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ Listing.OrdinalTest K ∧ ¬ TA.SmallSet M w K K ∧
    ∀ x ∈ K, TA.SmallSet M w K x

theorem first_code (k : ι) : Expressible (fun M v=> First M (v k)) := by
  unfold First Listing.OrdinalTest TA.SmallSet
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  firstOrder

theorem first_iff (m : ModelsZF M) (l : L ∈ M) : First M L ↔ OmegaOne M L := by
  constructor
  · rintro ⟨_,_,e,o,n,p⟩
    obtain rfl := Seed.omega_iff.mp e
    exact ⟨l,Listing.ordinal_iff.mp o,fun t=>n (TA.small_iff.mp t).2,
      fun _ h=>TA.small_iff.mpr ⟨m.trans _ l h,p _ h⟩⟩
  intro h
  exact ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,Listing.ordinal_iff.mpr h.ord,
    fun a=>h.large (TA.small_iff.mpr ⟨l,a⟩),fun _ i=>(TA.small_iff.mp (h.small _ i)).2⟩

theorem Situation.same (d : Situation M) (h : X ∈ J M) :
    CountableIn M X = CountableIn (J M) X :=
  same_countable d.inner.zf (Berkeley.sub M) (inner_old d.inner.toInner) h

theorem Situation.first (d : Situation M) : OmegaOne M L ↔ OmegaOne (J M) L := by
  constructor
  · intro h
    have k := d.inner.ordinals _ h.old h.ord
    exact ⟨k,h.ord,by rw [← d.same k]; exact h.large,
      fun _ i=>by rw [← d.same k]; exact h.small _ i⟩
  intro h
  exact ⟨Berkeley.sub _ h.old,h.ord,by rw [d.same h.old]; exact h.large,
    fun _ i=>by rw [d.same h.old]; exact h.small _ i⟩

theorem first_image (m : ModelsZF M) (v : ModelsZF V) (e : Elem M V j) (l : OmegaOne M L) :
    OmegaOne V (j L) :=
  (first_iff v (e.maps l.old)).mp
    (((first_code (0 : Fin 1)).transfer e m.trans v.trans (fun _=>L) (fun _=>l.old)).mp
    ((first_iff m l.old).mpr l))

theorem fix_below (m : ModelsZF M) (i : Image M) (l : OmegaOne M L) :
    ∀ x ∈ L, i.map x = x := by
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro h
    rw [countable_image m i (l.small _ h)]
    ext y
    constructor
    · intro a
      obtain ⟨⟨z,k⟩,rfl⟩ := mem_range.mp a
      change i.map z ∈ x
      rwa [ih z k (l.ord.mem_trans k h)]
    exact fun a=>mem_range.mpr ⟨⟨_,a⟩,ih _ a (l.ord.mem_trans a h)⟩

theorem Situation.built (d : Situation M) (k : SupercompactIn M κ) :
    PaperAt (Tower.build d.m d.cnt d.u k) N language := by
  have c : Sealing.Core (Tower.build d.m d.cnt d.u k) :=
    ⟨Concrete.hereditary _ d.m d.cnt d.u _ k,Concrete.ordinals _ d.m d.cnt d.u _ k⟩
  have r := Concrete.structural.cores
  exact at_tower d.m d.cnt d.u Concrete.tower_theorem k
    ⟨c.1,c.2,Sealing.sealing r d.m d.cnt d.u k c (Poveda.projects_built d.m d.cnt d.u k),
      Sealing.via_collapse r d.m d.cnt d.u k (Concrete.comparison _ d.m d.cnt d.u _ k)⟩

theorem Situation.common (d : Situation M) (k : SupercompactIn M κ) :
    ∃ V, FullCollapse M κ V ∧ OmegaOne V κ.toZFSet ∧
      ∃ s : OrdinaryTower M κ, PaperAt s N language ∧
        ∃ i, N (extension M (s.filters i)) = N V := by
  let s := Tower.build d.m d.cnt d.u k
  have t := d.built k
  obtain ⟨_,g,_⟩ := s.base.through d.cnt s.top.1
  obtain ⟨i,_⟩ := s.all _ g
  obtain ⟨V,f,_,h⟩ := t.common i
  refine ⟨V,f,?_,s,t,i,h⟩
  have v := d.up (collapse_ground d.m k.2.1.1 f)
  apply v.first.mpr
  unfold J
  rw [← h]
  let w := d.up (show Geology.Ground M (extension M (s.filters i)) from
    ⟨d.m,_,_,_,s.base,s.gen i,rfl⟩)
  apply w.first.mp
  have q := Subtower.first_uncountable d.m d.cnt d.u k (g:=s.filters i) (s.gen i)
  refine ⟨s.base.ground (s.gen i) k.2.1.1,isOrdinal_toZFSet _,fun a=>(lt_irrefl κ) ((q _).mp a),?_⟩
  intro y u
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp u
  obtain ⟨j,b⟩ := TA.small_iff.mp ((q _).mpr l)
  exact TA.small_iff.mpr ⟨j,fun _ a=>(isOrdinal_toZFSet _).mem_trans a u,b.2⟩

theorem Situation.collapse_first (d : Situation M) (k : SupercompactIn M κ)
    (f : FullCollapse M κ V) : OmegaOne V κ.toZFSet := by
  obtain ⟨Y,q,t,_⟩ := d.common k
  have i := k.2.1.1
  exact (first_iff (full_collapse_zf d.m.1 i f) (f.1 i)).mp
    ((collapse_transfer d.m.1 i q f (first_code (0 : Fin 1))
      (fun _=>κ.toZFSet) (fun _=>i)).mp
    ((first_iff (full_collapse_zf d.m.1 i q) (q.1 i)).mpr t))

theorem Situation.abundant (d : Situation M) : Abundant M := by
  intro α h
  obtain ⟨κ,l,k⟩ := d.u α h
  exact ⟨_,l,k.2.1.limit d.m.1 k.1.le,⟨Tower.build d.m d.cnt d.u k⟩⟩

theorem Situation.quasi (d : Situation M) (w : Weak.Universal (J M))
    (k : X ∈ J M) (h : B ∈ TA.powers (J M) (CountableIn (J M) X)) :
    B ∈ TA.quasi (J M) X ↔ OnClub M X B :=
  TA.Exterior.same_filter d.inner.zf (dc d.m d.cnt d.u) w d.m d.cnt d.abundant
    (Berkeley.sub M) (inner_old d.inner.toInner) k h

end
end V3Invariant
