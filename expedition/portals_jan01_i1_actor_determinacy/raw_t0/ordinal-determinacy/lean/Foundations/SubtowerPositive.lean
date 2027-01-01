import Foundations.SubtowerSeed

/-! Stationarity of samples that are generic for their own dense
sets. We prove this using closed comparison generics, without a
separate game characterization of precipitousness. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def accepts (M U p L : Z) :=
  (CountableIn M U).sep fun a => Captures M a p ∧ Meets M L a

theorem accepts_mem (m : ModelsZF M) (hu : U ∈ M) (hp : p ∈ M) (hl : L ∈ M) :
    accepts M U p L ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 2) → Z) =>
      Captures W (v none) (v (some 0)) ∧ Meets W (v (some 1)) (v none)) := by
    unfold Meets Captures Restricts
    firstOrder
  exact c.sep m (countable_in m hu) ![p,L] (by intro i; fin_cases i; exact hp; exact hl)

theorem sample (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (s : Site M κ U P) (hp : p ∈ g) :
    ∃ a ∈ w.map P, Captures w.target a (w.map p) ∧ Meets w.target (w.map (opens M κ)) a := by
  have m := w.model.1
  have v := w.forcing.zfc w.gen w.model.2
  have gen := s.generic w unb
  have z := filter_club w.model_target v w.internal (Poveda.old w cnt unb)
    (w.elem.maps (m.rank_mem w.card.2.1.1)) (w.elem.maps s.levels.member) (s.image_club w)
    gen (s.inside w)
  rw [s.union w unb] at z
  have h := v.1.union _ (s.inside w)
  rw [s.union w unb] at h
  have l := w.elem.maps (opens_mem m w.card.2.1.1)
  obtain ⟨b,hb,f⟩ := protect w s unb hp
  obtain ⟨a,ha,t,k⟩ := guarded v h z (w.internal l) (z.domain hb) (by
    intro D hd i
    obtain ⟨c,hc,r⟩ := guard_exists w s unb hd i
    exact ⟨_,z.domain hc,r⟩)
  refine ⟨_,gen.cond _ ha,capture_down w.model_target.1
    (w.elem.maps (w.forcing.point (w.gen.cond _ hp))) (f _ ha t),?_⟩
  intro D hd e
  obtain ⟨q,hq,y⟩ := k _ hd e
  exact ⟨_,hq,capture_down w.model_target.1 (w.trans _ (w.trans _ l e) hq) y⟩

theorem self_generic (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) (hp : p ∈ space M κ)
    (u : Levels M U) (k : rankIn M κ ⊆ U) :
    Positive M U (accepts M U p (opens M κ)) := by
  have b := base m.1 sk.2.1.1
  have l := opens_mem m.1 sk.2.1.1
  refine ⟨accepts_mem m.1 u.member (b.point hp) l,sep_subset,?_⟩
  intro C c
  obtain ⟨P,r,s,t⟩ := club_both m u.member c (samples_club m u)
  have a : Site M κ U P := ⟨u,k,r,fun _ h => (mem_sep.mp (t h)).2⟩
  obtain ⟨g,gen,e⟩ := b.through cnt hp
  let w : Founded M κ g := ⟨⟨m,sk,gen⟩,precipitous m cnt unb sk _ gen⟩
  have z : Expressible (fun W (v : Fin 3 → Z) =>
      ∃ x ∈ v 0, Captures W x (v 1) ∧ Meets W (v 2) x) := by
    unfold Meets Captures Restricts
    firstOrder
  obtain ⟨x,hx,y⟩ := (z.transfer w.elem m.1.trans w.trans ![P,p,opens M κ] (by
    intro i; fin_cases i; exact r.member; exact b.point hp; exact l)).mpr (sample w cnt unb a e)
  exact ⟨_,s hx,mem_sep.mpr ⟨r.domain hx,y⟩⟩

end
end UniversalDet.Foundations.Subtower
