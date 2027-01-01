import Foundations.TowerPresaturation

/-! Inside the target, the seed for a transitive support detects
generic membership below it and evaluates all representatives whose
supports it covers. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
namespace Founded
variable (w : Founded M κ g)

theorem model_target : ModelsZFC w.target := target_model w.model w.image

theorem pair_map (hx : x ∈ M) (hy : y ∈ M) :
    w.map (pair x y) = pair (w.map x) (w.map y) :=
  w.elem.ordered w.model.1.trans w.trans hx hy (w.model.1.ordered hx hy)

theorem seed_mem (hx : X ∈ rankIn M κ) : imageSupport w.map X ∈ w.target :=
  w.trans _ (w.elem.maps (countable_in w.model.1 (low hx))) (w.domain hx)

theorem captured (hx : X ∈ rankIn M κ) (t : X.IsTransitive) (hp : p ∈ space M κ)
    (k : p ∈ X) : Captures w.target (imageSupport w.map X) (w.map p) ↔ p ∈ g := by
  obtain ⟨Y,hy,A,rfl,h⟩ := unpack w.model.1 hp
  have e : Restricts (w.map Y) (imageSupport w.map X) (imageSupport w.map Y) :=
    restrict_seed w.model.1 w.image (low hy) (low hx) (t _ (fst_in t k))
  rw [← w.test hy h.member h.domain]
  have z : w.map (pair Y A) ∈ imageSupport w.map X := mem_range.mpr ⟨⟨_,k⟩,rfl⟩
  rw [w.pair_map (low hy) h.member] at z ⊢
  constructor
  · rintro ⟨_,_,_,_,_,q,b,hb,r⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    rwa [e.unique r]
  exact fun a => ⟨z,_,w.elem.maps (low hy),_,w.elem.maps h.member,rfl,_,a,e⟩

theorem express [Fintype ι] {P : Z → (ι → Z) → Prop} (c : Expressible P) (v : ι → Rep M κ) :
    P w.target (w.value ∘ v) ↔ Event M κ g (fun a => P M (interpret v a)) := by
  obtain ⟨φ,k⟩ := c
  have h : InModel w.target (w.value ∘ v) := fun i => w.target_iff.mpr ⟨_,rfl⟩
  have r (a) (ha : a ∈ Samples M κ) :
      Holds M φ (interpret v a) ↔ P M (interpret v a) :=
    k M w.model.1.trans _ _ (fun i => (v i).get_mem w.model.1 ha)
  apply (k _ w.trans (fun _ => False) _ h).symm.trans
  apply (w.los φ v).trans
  exact ⟨fun l => Event.mono l (fun _ a => (r _ a).mp),
    fun l => Event.mono l (fun _ a => (r _ a).mpr)⟩

theorem evaluate (f : Rep M κ) : pair (imageSupport w.map f.X) (w.value f) ∈ w.map f.F := by
  have c : Expressible (fun _ (v : Fin 3 → Z) => pair (v 0) (v 1) ∈ v 2) := by firstOrder
  have m := w.model.1
  rw [← w.seed f.small,w.map_eq f.member]
  apply (w.express c ![Rep.seed m f.small,f,Rep.constant m w.card f.member]).mpr
  apply w.toRun.always
  intro a ha
  change pair ((Rep.seed m f.small).get a) (f.get a) ∈ (Rep.constant m w.card f.member).get a
  rw [Rep.get_seed _ _ ha,Rep.get_const _ _ _ ha]
  exact f.entry m ha

theorem reading (hx : X ∈ rankIn M κ) (f : Rep M κ) (hb : B ∈ M) (hf : f.Into B) (s : f.X ⊆ X) :
    Reads w.target (w.map f.code) (imageSupport w.map X) y ↔ w.value f = y := by
  have l : Restricts (w.map f.X) (imageSupport w.map X) (imageSupport w.map f.X) :=
    restrict_seed w.model.1 w.image (low f.small) (low hx) s
  rw [Rep.code,w.pair_map (low f.small) f.member]
  constructor
  · rintro ⟨_,_,_,_,e,b,_,r,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [r.unique l] at t
    have c : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
    have h : IsFunc (w.map (CountableIn M f.X)) (w.map B) (w.map f.F) :=
      (c.transfer w.elem w.model.1.trans w.trans ![CountableIn M f.X,B,f.F] (by
        intro i; fin_cases i; exact countable_in w.model.1 (low f.small); exact hb; exact f.member)).mp hf
    exact isFunc_unique h (w.evaluate f) t
  rintro rfl
  exact ⟨_,w.elem.maps (low f.small),_,w.elem.maps f.member,rfl,_,w.seed_mem f.small,l,
    w.evaluate f⟩

end Founded
end
end UniversalDet.Foundations.Tower
