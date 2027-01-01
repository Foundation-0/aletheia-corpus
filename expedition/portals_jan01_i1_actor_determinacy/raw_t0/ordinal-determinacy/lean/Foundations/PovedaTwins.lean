import Foundations.PovedaFixed

/-! Choose linked generics. The first recovers the small ground set
and the tower generic. The second captures every name of rank below
the higher supercompact and comes from closed forcing over the first. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Sealing
variable (w : Founded M κ g)

theorem Lifts.image (hk : K ∈ M) (hu : U ∈ M) (hp : P ∈ M) (hq : Q ∈ M)
    (l : Lifts K U P Q) : Lifts (w.map K) (w.map U) (w.map P) (w.map Q) := by
  have e : Expressible (fun _ (v : Fin 4 → Z) => Lifts (v 0) (v 1) (v 2) (v 3)) := by
    unfold Lifts Restricts EndExtends
    firstOrder
  exact (e.transfer w.elem w.model.1.trans w.trans ![K,U,P,Q] (by
    intro i; fin_cases i; exact hk; exact hu; exact hp; exact hq)).mp l

include w in
theorem name_below (lt : κ < δ) (sc : SupercompactIn M δ)
    (hx : x ∈ rankIn (extension M g) δ) : ∃ y ∈ rankIn M δ, val g y = x := by
  obtain ⟨hp,hr⟩ := small_order w lt sc
  rw [← ext_cut w.forcing w.gen (Magidor.cut w.model.1 sc) hp hr] at hx
  exact (eval_extension _ _ _).mp hx

theorem captures_cut (lt : κ < δ) (sc : SupercompactIn M δ)
    (hv : V ∈ M) (t : V.IsTransitive) (s : rankIn M δ ⊆ V)
    (a : ModelsZF W) (sub : W ⊆ extension M g) (h : imageSupport w.map V ∈ W) :
    rankIn W δ = rankIn (extension M g) δ := by
  have u : rankIn M κ ⊆ V :=
    fun _ i => s (rankIn_iff.mpr ⟨low i,(rankIn_iff.mp i).2.trans lt⟩)
  have p := s (small_order w lt sc).1
  ext x
  constructor
  · exact fun k => rankIn_iff.mpr ⟨sub (low k),(rankIn_iff.mp k).2⟩
  intro k
  obtain ⟨y,hy,e⟩ := name_below w lt sc k
  exact rankIn_iff.mpr ⟨e ▸ interpret w hv t u p a h (s hy),(rankIn_iff.mp k).2⟩

theorem twins (unb : UnboundedSupercompacts M) (lt : κ < δ) (sc : SupercompactIn M δ)
    (s : Site M κ U Q) (hu : U ∈ rankIn M δ) :
    ∃ H ∈ extension M g, Generic w.target (w.map Q) (relation w Q) H ∧
      ⋃₀ H = imageSupport w.map U ∧
      ∃ W, ClosedExtension (extension w.target H) W ∧ rankIn W δ = rankIn (extension M g) δ := by
  have m := w.model
  obtain ⟨η,l,sm⟩ := unb _ sc.2.1.1
  have d := rankIn_iff.mpr ⟨m.1.rank_mem sc.2.1.1,(rankIn_le _ _).trans_lt l⟩
  obtain ⟨V,hv,t,h,large,_⟩ := site_above m w.card (lt.trans l) sm d
  have v : rankIn M δ ⊆ V := fun _ k => t _ h k
  have uv : U ⊆ V := fun _ k => v (inside m.1 sc hu k)
  obtain ⟨P,r,k⟩ := projection m unb w.card s large.levels uv
  have hk := m.1.rank_mem w.card.2.1.1
  have f := k.image w hk (low hu) r.club.member s.club.member
  have b := r.base w
  have gen := r.generic w unb
  have z := r.inside w
  have a := b.zf gen
  have i := evaluations_subset (eval_extension _ _) (w.forcing.zf w.gen) w.internal z
  obtain ⟨pre,u,c⟩ := factor w.model_target (w.elem.maps hk) (w.elem.maps (low hu))
    (r.image_club w) (s.image_club w) f gen
  have y := projected_mem a (b.ground gen (w.elem.maps hk)) (b.ground gen (w.elem.maps (low hu)))
    (b.ground gen (w.elem.maps s.club.member)) (b.generic_mem gen)
  have e := r.union w unb
  have x : imageSupport w.map V ∈ extension w.target (canonical w V P) :=
    e ▸ a.union _ (b.generic_mem gen)
  refine ⟨_,i y,pre,?_,_,c,captures_cut w lt sc (low hv) t v a i x⟩
  rw [u,e]
  exact trace.unique (restrict_seed m.1 w.image (low hu) (low hv) uv)

end
end UniversalDet.Foundations.Poveda
