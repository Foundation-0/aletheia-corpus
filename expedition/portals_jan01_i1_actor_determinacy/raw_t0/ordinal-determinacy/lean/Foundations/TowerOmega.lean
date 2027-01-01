import Foundations.TowerSequenceCodes

/-! Closure of the generic ultrapower under countable sequences of
its members in the forcing extension. The sequence may have arbitrary
rank and need not have a ground-model bound on the supports a priori. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Persist

theorem Founded.sequence (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) {v : ℕ → Z} (hv : seqZ v ∈ extension M g)
    (k : ∀ i, v i ∈ w.target) : seqZ v ∈ w.target := by
  obtain ⟨B,hb,t,n,l⟩ := w.bounds_sequence hv k
  obtain ⟨F,hf,fn,e⟩ := w.pick_codes hv hb t n l
  obtain ⟨r,hr,rfl⟩ := (eval_extension _ _ _).mp hf
  have m := w.model.1
  have b := w.forcing
  have hs := roster_mem m w.card hb
  obtain ⟨T,ht,z⟩ := table_exists b (top m w.card) hr (m.product m.omega_mem hs)
  obtain ⟨X,hx,u,d⟩ := w.toRun.scheduled cnt unb hb hr ht z fn
  have j := outputs_mem w.model_target.1 (w.seed_mem hx) (w.elem.maps b.order.conditions)
    (w.elem.maps hs) (w.elem.maps ht) (w.elem.maps hb)
  refine Eq.mp (congrArg (· ∈ w.target) (show outputs _ _ _ _ _ _ = seqZ v from ?_)) j
  have eq (i : ℕ) (y : Z) :
      Output w.target (imageSupport w.map X) (w.map (space M κ))
        (w.map (roster M κ B)) (w.map T) (natZ i) y ↔ v i = y := by
    obtain ⟨f,h,a,r⟩ := e i
    rw [w.reconstruct hb hr ht z fn hx u i f h a (d _ (natZ_in_omega i)),r]
  ext p
  constructor
  · intro hp
    unfold outputs filterPairs at hp
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (show p ∈ prod omegaZ (w.map B) from (mem_sep.mp hp).1)
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    exact (seqZ_apply v i y).mpr ((eq i y).mp (pair_filterPairs.mp hp).2)
  intro hp
  obtain ⟨i,rfl⟩ := mem_range.mp hp
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega i,l i⟩,(eq i _).mpr rfl⟩

theorem closure (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) :
    ∃ s : OrdinaryTower M κ, s.P = space M κ ∧ s.R = order M κ ∧
      ∀ i, ∀ v : ℕ → Z, seqZ v ∈ extension M (s.filters i) →
        (∀ n, v n ∈ (s.images i).target) → seqZ v ∈ (s.images i).target := by
  refine ⟨build m cnt unb sk,rfl,rfl,?_⟩
  intro i v hv k
  let w : Founded M κ i.val := ⟨⟨m,sk,i.property⟩,precipitous m cnt unb sk _ i.property⟩
  exact w.sequence cnt unb hv k

end
end UniversalDet.Foundations.Tower
