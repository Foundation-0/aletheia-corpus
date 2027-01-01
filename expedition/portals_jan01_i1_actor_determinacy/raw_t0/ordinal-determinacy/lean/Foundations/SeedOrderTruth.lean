import Foundations.SeedOrderGraph

/-! Use the truth lemma for a bounded universal formula to capture
all strict lower bounds with one condition. -/
namespace UniversalDet.Foundations.SeedOrder
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation
open OrderTest

theorem all_code : Expressible (fun W (v : Fin 3 → Z) =>
    ∀ a ∈ v 1, OrderTest.Event W (v 0) a (v 2)) := by
  apply Expressible.boundedAll
  unfold OrderTest.Event Foundation.Label Foundation.Labels
  firstOrder

theorem truth_all (b : Base M P R) (h : Generic M P R H) (l : Y ∈ M) (x : X ∈ M)
    (e : ∀ a ∈ Y, OrderTest.Event (extension M H) H a X) : ∃ p ∈ H, ∀ a ∈ Y, Guard M P R p a X := by
  obtain ⟨φ,d⟩ := all_code
  obtain ⟨t,i⟩ := h.nonempty
  have w := names_in b (h.cond _ i) l x
  have eq (G : Z) (f : Generic M P R G) (j : t ∈ G) :
      UniversalDet.Holds (extension M G) φ (val G ∘ names P t Y X) ↔
        ∀ a ∈ Y, OrderTest.Event (extension M G) G a X := by
    have k := d _ (b.transitive G) (fun _ => False)
      (val G ∘ names P t Y X) (fun u => (eval_extension M G _).mpr ⟨_,w u,rfl⟩)
    change _ ↔ ∀ a ∈ val G (check t Y), OrderTest.Event _ (val G (filterName P)) a (val G (check t X)) at k
    rwa [val_filterName (fun _ r => f.cond _ r : G ⊆ P),val_check j,val_check j] at k
  obtain ⟨_,j,g⟩ := (b.truth h φ _ w).mp ((eq _ h i).mpr e)
  obtain ⟨p,k,u,v⟩ := h.directed _ i _ j
  refine ⟨_,k,?_⟩
  intro a r G f z
  have y := f.upward _ z _ (h.cond _ i) u
  exact (eq G f y).mp (b.sound f (f.upward _ z _ (h.cond _ j) v) _ _ w g) _ r

variable (w : Founded M κ g)

theorem realize (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (s : Site M κ U P) (x : X ∈ M) (o : X.IsOrdinal) (l : X ⊆ U) :
    ∃ S, Poveda.Point w U P S ∧
      score w.target (w.map P) (relation w P) (w.map X) (imageSupport w.map S) = X := by
  have b := s.base w
  have h := s.generic w unb
  have m := w.model.1
  have i := w.elem.maps x
  have j : X ∈ w.target := by
    have d := Sealing.same_ordinals m w.image (m.rankOrdinal x)
    rwa [o.toZFSet_rank_eq] at d
  have e {a} (r : a ∈ w.target) :=
    event_image m w.image (b.zf h) s.levels.member x l o.isTransitive (b.ground h i)
      (b.generic_mem h) (s.union w unb) (b.ground h r)
  obtain ⟨p,y,t⟩ := truth_all b h j i (fun _ r => (e (w.trans _ j r)).mpr r)
  obtain ⟨S,v,z⟩ := (mem_sep.mp y).2
  refine ⟨S,v,?_⟩
  ext a
  constructor
  · intro u
    obtain ⟨r,f⟩ := mem_sep.mp u
    exact (e (w.trans _ i r)).mp (f _ h (v.mem w))
  intro r
  have f := (t _ r).stronger (h.cond _ y) z
  have d : (w.target : Set Z).Countable := (extension_countable cnt g).mono (fun _ k => w.internal k)
  exact mem_sep.mpr ⟨f.lt b d v.cond i (maps_ordinal w.elem m.trans w.trans x o) (w.trans _ j r),f⟩

end
end UniversalDet.Foundations.SeedOrder
