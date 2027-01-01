import Foundations.PovedaInverse

/-! Read the original tower filter from the restricted graph in an
intermediate model. Ground names in the domain can then be evaluated
by that model. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
variable (w : Founded M κ g)

theorem captured_iff (hu : U ∈ M) (s : rankIn M κ ⊆ U) (d : ModelsZF W)
    (h : imageSupport w.map U ∈ W) (hp : p ∈ space M κ) :
    Captures W (imageSupport w.map U) (w.map p) ↔ p ∈ g := by
  have m := w.model.1
  have z : w.map p ∈ imageSupport w.map U := mem_range.mpr ⟨⟨_,s (mem_sep.mp hp).1⟩,rfl⟩
  obtain ⟨Y,hy,A,rfl,k⟩ := unpack m hp
  have e : Restricts (w.map Y) (imageSupport w.map U) (imageSupport w.map Y) :=
    restrict_seed m w.image (low hy) hu (fun _ r => s (inside m w.card hy r))
  rw [← w.test hy k.member k.domain,w.pair_map (low hy) k.member]
  rw [w.pair_map (low hy) k.member] at z
  constructor
  · rintro ⟨_,_,_,_,_,q,b,hb,l⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    rwa [e.unique l]
  have a := d.trans _ h z
  exact fun t => ⟨z,_,fst_in d.trans a,_,snd_in d.trans a,rfl,_,t,e⟩

theorem recover (hu : U ∈ M) (t : U.IsTransitive) (s : rankIn M κ ⊆ U)
    (p : space M κ ∈ U) (d : ModelsZF W) (h : imageSupport w.map U ∈ W) :
    U ∈ W ∧ graphOn U w.map ∈ W ∧ g ∈ W := by
  have m := w.model.1
  obtain ⟨u,r⟩ := inverse w.image m hu t d h
  have v : graphOn U w.map ∈ W := r
  refine ⟨u,v,?_⟩
  let G := (space M κ).sep fun q => ∃ x ∈ W, pair q x ∈ graphOn U w.map ∧
    Captures W (imageSupport w.map U) x
  have l : G ∈ W := by
    have c : Expressible (fun V (a : Option (Fin 2) → Z) =>
        ∃ x ∈ V, pair (a none) x ∈ a (some 0) ∧ Captures V (a (some 1)) x) := by
      unfold Captures Restricts
      firstOrder
    exact c.sep d (d.trans _ u p) ![graphOn U w.map,imageSupport w.map U]
      (by intro i; fin_cases i; exact v; exact h)
  have eq : g = G := by
    ext q
    constructor
    · intro k
      have a := w.gen.cond _ k
      have y := (captured_iff w hu s d h a).mpr k
      exact mem_sep.mpr ⟨a,_,d.trans _ h y.1,pair_graphOn.mpr ⟨t _ p a,rfl⟩,y⟩
    intro k
    obtain ⟨a,x,_,e,b⟩ := mem_sep.mp k
    rw [(pair_graphOn.mp e).2] at b
    exact (captured_iff w hu s d h a).mp b
  rwa [eq]

theorem interpret (hu : U ∈ M) (t : U.IsTransitive) (s : rankIn M κ ⊆ U)
    (p : space M κ ∈ U) (d : ModelsZF W) (h : imageSupport w.map U ∈ W) (hx : x ∈ U) :
    val g x ∈ W := by
  obtain ⟨u,_,k⟩ := recover w hu t s p d h
  exact val_mem d k (d.trans _ u hx)

end
end UniversalDet.Foundations.Poveda
