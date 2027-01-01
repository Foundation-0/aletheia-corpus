import SmallRange.Ground

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Construct

theorem transfer {β : Type} [Fintype β] {P : Z → (β → Z) → Prop}
    (e : Expressible P) {j : Z → Z} (h : Elementary (fun _ => False) M N j)
    (m : M.IsTransitive) (n : N.IsTransitive) (v : β → Z) (a : InModel M v) :
    P M v ↔ P N (j ∘ v) := by
  obtain ⟨φ,t⟩ := e
  let f := Fintype.equivFin β
  have r := h.2 _ (Search.Code.rename f φ) (v ∘ f.symm) (fun _ => a _)
  rw [sat_rename,sat_rename] at r
  have q : v ∘ f.symm ∘ f = v := funext fun i => congrArg v (f.symm_apply_apply i)
  rw [Function.comp_assoc,Function.comp_assoc,Function.comp_assoc,q] at r
  exact (t M m _ v a).symm.trans (r.trans (t N n _ _ fun _ => h.maps (a _)))

theorem sat_code {β : Type} (p : Form ι) (x a : β) (g : ι → β) :
    Expressible (fun _ v => p.sat (v x) (· ∈ v a) (v ∘ g)) := by
  induction p generalizing β with
  | eq i j => exact Expressible.eq _ _
  | mem i j => exact Expressible.member _ _
  | pred i => exact Expressible.member _ _
  | neg p ih => exact (ih x a g).neg
  | conj p q l r => exact (l x a g).conj (r x a g)
  | ex p ih =>
    apply Expressible.bounded
    refine Block.change (ih (some x) (some a) (Option.map g)) ?_
    intro W v
    rw [show v ∘ Option.map g = bindVar (v none) (v ∘ some ∘ g)
      from funext fun i => by cases i <;> rfl]
    rfl

def Defined (X A y : Z) (p : Form (Option ι)) (v : ι → Z) :=
  (∀ z ∈ y, z ∈ X) ∧ ∀ z ∈ X, z ∈ y ↔ p.sat X (· ∈ A) (bindVar z v)

theorem defined_code {β : Type} (p : Form (Option ι)) (x a y : β) (g : ι → β) :
    Expressible (fun _ v => Defined (v x) (v a) (v y) p (v ∘ g)) := by
  unfold Defined
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff (Expressible.member _ _)
  refine Block.change (sat_code p (some x) (some a) (Option.map g)) ?_
  intro W v
  rw [show v ∘ Option.map g = bindVar (v none) (v ∘ some ∘ g)
    from funext fun i => by cases i <;> rfl]

  rfl

theorem Defined.unique {p : Form (Option ι)} {v : ι → Z}
    (h : Defined X A x p v) (l : Defined X A y p v) : x = y := by
  ext z
  exact ⟨fun t => (l.2 _ (h.1 _ t)).mpr ((h.2 _ (h.1 _ t)).mp t),
    fun t => (h.2 _ (l.1 _ t)).mpr ((l.2 _ (l.1 _ t)).mp t)⟩

namespace Frame
variable (w : Frame M I K U)
include w

theorem take_def [Fintype ι] (x : X ∈ M) (a : A ∈ M) (h : y ∈ M)
    {p : Form (Option ι)} {v : ι → Z} (l : InModel M v) (d : Defined X A y p v) :
    Defined (w.up X) (w.up A) (w.up y) p (w.up ∘ v) :=
  (transfer (defined_code p none (some none) (some (some none))
    (fun i => some (some (some i)))) w.elem w.model.trans w.trans
      (bindVar X (bindVar A (bindVar y v))) (((l.cons h).cons a).cons x)).mp d

theorem take_layer (a : A ∈ M) (l : α.toZFSet ∈ M) :
    w.up (stage ∅ A α) = stage ∅ (w.up A) (w.up α.toZFSet).rank := by
  have u := w.elem.maps l
  have s := (stage_value w.model w.model.empty a l).1
  have e : Layer w.target (w.up ∅) (w.up A) (w.up α.toZFSet) (w.up (stage ∅ A α)) :=
    ((layer_code (0 : Fin 4) 1 2 3).transfer w.elem w.model.trans w.trans
      ![∅,A,α.toZFSet,stage ∅ A α] (by
        intro j; fin_cases j; exact w.model.empty; exact a; exact l; exact s)).mp
      ((layer_iff w.model w.model.empty a l s).mpr rfl)
  rw [w.empty,← (w.ordinal l (isOrdinal_toZFSet _)).toZFSet_rank_eq] at e
  exact (layer_iff w.world.1 w.world.1.empty (w.elem.maps a)
    (w.world.1.rankOrdinal u) (w.elem.maps s)).mp e
end Frame

end
end VerificationMaster.SmallRange
