import Literature.Hit
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {α : Type} {j' : Z → Z}

namespace Hit
variable (h : Hit D N I U P G j' x)
include h

/-- Truth at a point meeting the images of G. The proof transfers the
ground truth set, with every parameter realized by a graph. -/
theorem eval_iff [Fintype α] (φ : Form α) (v : α → Unary D) :
    (AE G fun y => Holds D φ (fun i => v i y)) ↔ Holds N φ (fun i => image j' x (v i)) := by
  have m := h.zf
  let B := (Cantor D).sep fun y => Holds D φ (fun i => v i y)
  have b : B ∈ D := Rel.sep m (cantor_mem m) (formula φ _ fun i => (v i).code)
  have be : (AE G fun y => Holds D φ (fun i => v i y)) ↔ B ∈ G := by
    refine ⟨?_,AE.of_sep⟩
    rintro ⟨A,a,q⟩
    exact h.toSource.up a (mem_powers.mpr ⟨b,sep_subset⟩)
      fun _ i => mem_sep.mpr ⟨(h.toSource.parts a).2 i,q _ i⟩
  rw [be,h.hit_iff (mem_powers.mpr ⟨b,sep_subset⟩)]
  let env : Option (Option α) → Z := bindVar B (bindVar (Cantor D) (graph ∘ v))
  have mem : InModel D env := by
    rintro (_|(_|i))
    · exact b
    · exact cantor_mem m
    exact old m _
  let prop := fun (W : Z) (r : Option (Option α) → Z) =>
    ∀ y ∈ r (some none), y ∈ r none ↔
      Holds W φ (fun i => checkApp (r (some (some i))) y)
  have code : Expressible prop := by
    unfold prop
    apply Expressible.boundedAll
    apply Expressible.iff
    · exact Expressible.member _ _
    exact read_formula φ (fun i => .inr (some (some (some i)),none))
  have ground : prop D env := by
    intro y a
    have e (i) : checkApp (graph (v i)) y = v i y := by
      rw [checked (by exact ⟨_,pair_graphOn.mpr ⟨a,rfl⟩,fun _ t => (pair_graphOn.mp t).2⟩)]
      exact ev_graph a
    change y ∈ B ↔ Holds D φ (fun i => checkApp (graph (v i)) y)
    rw [funext e]
    exact mem_sep.trans (and_iff_right a)
  have eq := (transfer code h.elem m.trans h.trans env mem).mp ground _ h.point
  change x ∈ j' B ↔ Holds N φ (fun i => checkApp (j' (graph (v i))) x) at eq
  simpa only [h.check] using eq

theorem factor [Fintype α] (u : Uniform D U P) (c : Collect D U P)
    (φ : Form α) (v : α → Unary D) :
    Truth D G φ v ↔ Holds N φ (fun i => image j' x (v i)) :=
  (los h.toSource u c φ v).trans (h.eval_iff φ v)

end Hit

end Pullback

end
end UniversalDet.Literature
