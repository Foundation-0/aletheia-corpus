import Foundations.OrderBounds
import Foundations.OrderMonotone

/-! An ordinal score attached to each condition. It measures
the part of the order type forced by this condition. -/
namespace UniversalDet.Foundations.OrderTest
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

def score (M P R X p : Z) := X.sep fun a => Guard M P R p a X

def Scores (M P R N X p u : Z) :=
  (∀ a ∈ u, a ∈ X) ∧ ∀ a ∈ X, a ∈ u ↔ States M P R N p a X

theorem scores_code (p r n x q u : ι) :
    Expressible (fun W v => Scores W (v p) (v r) (v n) (v x) (v q) (v u)) := by
  unfold Scores
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  apply states_code

theorem scores_iff (b : Base M P R) (cnt : (M : Set Z).Countable)
    (x : X ∈ M) (i : p ∈ P) :
    Scores M P R (filterName P) X p u ↔ u = score M P R X p := by
  have e (a) (h : a ∈ X) := states_iff b cnt i (b.model.trans _ x h) x
  constructor
  · rintro ⟨s,k⟩
    ext a
    exact ⟨fun h => mem_sep.mpr ⟨s _ h,(e _ (s _ h)).mp ((k _ (s _ h)).mp h)⟩,
      fun h => (k _ (mem_sep.mp h).1).mpr ((e _ (mem_sep.mp h).1).mpr (mem_sep.mp h).2)⟩
  rintro rfl
  exact ⟨fun _ h => (mem_sep.mp h).1,fun _ h => mem_sep.trans ((and_iff_right h).trans (e _ h).symm)⟩

theorem score_mem (b : Base M P R) (cnt : (M : Set Z).Countable)
    (x : X ∈ M) (i : p ∈ P) : score M P R X p ∈ M := by
  have q : score M P R X p = X.sep (fun a => States M P R (filterName P) p a X) := by
    ext a
    rw [score,mem_sep,mem_sep]
    exact and_congr_right (fun h => (states_iff b cnt i (b.model.trans _ x h) x).symm)
  have c : Expressible (fun W (v : Option (Fin 5) → Z) =>
      States W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none) (v (some 4))) :=
    states_code _ _ _ _ _ _
  rw [q]
  exact c.sep b.model x ![P,R,filterName P,p,X] (by
    intro z; fin_cases z; exact b.order.conditions; exact b.order.order
    exact filterName_mem b.model b.order.conditions; exact b.point i; exact x)

theorem score_ord (b : Base M P R) (x : X ∈ M) (o : X.IsOrdinal) :
    (score M P R X p).IsOrdinal := by
  refine isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨?_,fun _ h => o.mem (mem_sep.mp h).1⟩
  intro a h y j
  obtain ⟨i,g⟩ := mem_sep.mp h
  exact mem_sep.mpr ⟨o.mem_trans j i,g.down b x o (b.model.trans _ x i) j⟩

theorem cutoff (b : Base M P R) (cnt : (M : Set Z).Countable) (x : X ∈ M) (o : X.IsOrdinal)
    (i : p ∈ P) : ∃ q ∈ P, relates R q p ∧ Stops M P R q (score M P R X p) X := by
  apply stops_of_failure b cnt x (score_mem b cnt x i)
  intro h
  exact mem_irrefl _ (show score M P R X p ∈ score M P R X p from
    mem_sep.mpr ⟨h.lt b cnt i x o (score_mem b cnt x i),h⟩)

theorem stop_via_bridge (m : ModelsZF M) (cnt : (M : Set Z).Countable)
    (k : K ∈ M) (i : P ∈ M) (u : Amalgamates K P)
    (x : X ∈ M) (o : X.IsOrdinal) (l : a ∈ M)
    (y : Y ∈ P) (j : Bridges K P Y A) (f : Stops M P (endSteps K P) Y a X) :
    Stops M P (endSteps K P) A a X := by
  intro q h r e
  obtain ⟨_,t,w,g⟩ := j _ h (end_step.mp r).2.2
  exact f _ t (end_step.mpr ⟨t,y,w⟩) (lemma222 m cnt k i u x o l h (fun _ v => g _ v) e)

end
end UniversalDet.Foundations.OrderTest
