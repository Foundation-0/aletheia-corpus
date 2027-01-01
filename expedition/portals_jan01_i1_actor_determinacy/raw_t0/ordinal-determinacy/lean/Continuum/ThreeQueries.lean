import Continuum.SeparationStep
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q : Z}
variable {α β : Type} {T : Z → Prop} {Q : Env α → Prop}

def expandClass (x : Z) (w : Env (Fin 10)) (t : Z) :=
  ReadClass (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) x t
def forgetClass (x : Z) (w : Env (Fin 3)) (t : Z) :=
  Coarse (w 0) (w 1) (w 2) x t
def selectBits (x : Z) (w : Env (Fin 7)) (t : Z) :=
  ReadYes (w 0) (w 1) (w 2) x (w 3) (w 4) (w 5) (w 6) t

set_option maxHeartbeats 800000 in
theorem expand_bounded : Bounded expandClass := by
  unfold Bounded expandClass ReadClass Early Matches IsBranch Fits NoBit relates
  firstOrder
theorem forget_bounded : Bounded forgetClass := by
  unfold Bounded forgetClass Coarse Early Matches
  firstOrder
theorem select_bounded : Bounded selectBits := by
  unfold Bounded selectBits ReadYes Early IsBranch
  firstOrder

/-- Only ground parameters and two intermediate sets in the final model are used.
The tests do not require the parameters to be valid forcing data. -/
def Three (M V x y : Z) :=
  ∃ u ∈ V, ∃ v ∈ V, Direct M expandClass y u ∧ Direct M forgetClass u v ∧ Direct M selectBits v x

theorem Three.below (h : Three M V x y) : Below M V x y := by
  obtain ⟨_,_,_,_,a,b,c⟩ := h
  exact (((a.generates expand_bounded).trans (b.generates forget_bounded)).trans
    (c.generates select_bounded)).below _

theorem three_def (m : ModelsZF V) (f : Class V T M) (u : M ⊆ V) (i j : α) :
    Pred V T (fun v : Env α => Three M V (v i) (v j)) :=
  ((expand_bounded.test m f u (some (some j)) (some none)).conj
    ((forget_bounded.test m f u (some none) none).conj
      (select_bounded.test m f u none (some (some i))))).bind.bind
end
end CanonicalContinuum.Definition
