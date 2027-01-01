import Foundations.OrdinalAgreement

/-! A first-order chart for the individual representatives and the
whole image bound at one tower height. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}

def Stands (D w Y B R E z a : Z) :=
  Least D w Y B R E z ∧ Arena.Minimal D B R E E z a

theorem stands_code (w y b r e z a : ι) :
    Expressible (fun D v => Stands D (v w) (v y) (v b) (v r) (v e) (v z) (v a)) :=
  (least_code w y b r e z).conj (min_code b r e z a)

def Chart (D w K Y B R E X : Z) :=
  Space D w K Y B ∧ Edges D w Y B R ∧
  ∀ a ∈ D, a ∈ X ↔ ∃ z ∈ B, Stands D w Y B R E z a

theorem chart_code (w k y b r e x : ι) :
    Expressible (fun D v => Chart D (v w) (v k) (v y) (v b) (v r) (v e) (v x)) := by
  unfold Chart
  apply Expressible.conj (space_code _ _ _ _)
  apply Expressible.conj (edges_code _ _ _ _)
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.bounded
  apply stands_code

variable (b : Board D Y κ D) (hk : κ.toZFSet ∈ D) (r : RepresentsAll b.tower)
  (hb : B ∈ D) (sp : Space D omegaZ (rankIn D κ) Y B)
  (hr : R ∈ D) (ed : Edges D omegaZ Y B R)
include b hk r hb sp hr ed

theorem stands_iff (hz : z ∈ B) (ha : a ∈ D) :
    Stands D omegaZ Y B R ∅ z a ↔
    ∃ f : Probe D Y κ, f.Visible D ∧ z = label f ∧ Represents b.tower f.support f.graph a := by
  constructor
  · rintro ⟨l,t⟩
    have o := t.1.ordinal hz ha
    obtain ⟨f,hf,rfl⟩ := (sp.mem b.ground hb).mp hz
    rw [← o.toZFSet_rank_eq] at ha t ⊢
    obtain ⟨γ,g⟩ := (least_iff b hb sp hr ed hk r hf).mp l
    obtain ⟨⟨j,u⟩,_⟩ := (minimal_iff b hb sp hr ed hk r hf ha).mp t
    exact ⟨_,hf,rfl,(b.rep_iff hf).mp (fun k => (g k).trans ((g j).symm.trans u))⟩
  rintro ⟨f,hf,rfl,c⟩
  obtain ⟨j⟩ := b.some_index
  have e := isFunc_unique (b.lifted hf j) (c j) (b.score_entry hf j)
  rw [e] at c ha ⊢
  have g := (b.rep_iff hf).mpr c
  exact ⟨(least_iff b hb sp hr ed hk r hf).mpr ⟨_,g⟩,
    (minimal_iff b hb sp hr ed hk r hf ha).mpr ⟨⟨j,g j⟩,fun k => (g k).ge⟩⟩

theorem chart_iff (hx : X ∈ D) (fix : Fixed b.tower Y) :
    Chart D omegaZ (rankIn D κ) Y B R ∅ X ↔ ∀ j, (b.tower.images j).map Y = X := by
  have eq (j : b.tower.Index) (a : Z) (ha : a ∈ D) :
      a ∈ (b.tower.images j).map Y ↔ ∃ z ∈ B, Stands D omegaZ Y B R ∅ z a := by
    constructor
    · intro u
      have o := (maps_ordinal (b.tower.images j).elem b.ground.trans
        (b.tower.images j).trans b.bound b.ordinal).mem u
      rw [← o.toZFSet_rank_eq] at ha u ⊢
      obtain ⟨f,hf,t⟩ := represent b hk r ha (fun k => by rwa [fix k j])
      have z := visible b.ground hb sp hf
      exact ⟨_,z,(stands_iff b hk r hb sp hr ed z ha).mpr ⟨_,hf,rfl,(b.rep_iff hf).mp t⟩⟩
    · rintro ⟨z,hz,s⟩
      obtain ⟨f,hf,_,l⟩ := (stands_iff b hk r hb sp hr ed hz ha).mp s
      exact (pair_mem_prod.mp ((b.lifted hf j).1 (l j))).2
  constructor
  · intro c j
    ext a
    have p := fun ha => (eq j a ha).trans (c.2.2 _ ha).symm
    exact ⟨fun u => (p (image_member_old b.tower ⟨b.bound,fun _ w => b.ordinal.mem w⟩ j u)).mp u,
      fun u => (p (b.ground.trans _ hx u)).mpr u⟩
  intro k
  obtain ⟨j⟩ := b.some_index
  exact ⟨sp,ed,fun a ha => by rw [← k j]; exact eq j a ha⟩

end
end UniversalDet.Foundations.Extender
