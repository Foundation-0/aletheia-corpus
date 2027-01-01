import Boundary.Square
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {p : Z → Z} {Q : Z}

def Same (U : Z) (a b : Unary D) := AE U fun i => a i = b i
def Belongs (U : Z) (a b : Unary D) := AE U fun i => a i ∈ b i

def pre (a : Unary D) (hp : Fn D p) : Unary D :=
  ⟨fun j => a (p j),a.code.use hp⟩

theorem factor (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (hp : Fn D p) (h : Projects D I J U V p) :
    (∀ a b : Unary D, (Same U a b ↔ Same V (pre a hp) (pre b hp)) ∧
      (Belongs U a b ↔ Belongs V (pre a hp) (pre b hp))) ∧
    ∀ x (hx : x ∈ D), Same V (pre (Unary.ground hx) hp) (Unary.ground hx) := by
  refine ⟨fun a b => ?_,fun _ _ => .of_all v fun _ _ => rfl⟩
  have t {q : Z → Prop} (k : Pred D q) : AE U q ↔ AE V (fun j => q (p j)) :=
    h.2.2 ▸ push_event m v (dom u) hp (.of_all v h.2.1) k
  exact ⟨t (q := fun x => a x = b x) (Tm.eq a.code b.code),
    t (q := fun x => a x ∈ b x) (Tm.mem a.code b.code)⟩

theorem Pt.onGraph (a : Pt D) (hp : Fn D p) : Fn D (fun j => a (p j) j) := by
  refine ⟨fun v hv => a.code.closed _ ((InModel.cons
    (v := fun _ => p (v ())) (fun _ => hp.val (hv ())) (hv ()))),?_⟩
  apply (Tm.lift hp some).subst (P := fun v : Option Unit → Z => fun s =>
    v none = a s (v (some ())))
  exact a.code.graph.lift (Option.elim · (some none) (Option.elim · (some (some ())) (fun _ => none)))

def restrict (a : Pt D) (hp : Fn D p) : Unary D :=
  ⟨_,a.onGraph hp⟩

/-- Isomorphism of the sum ultrapower with V's ultrapower, taking
the canonical upper arrow to the ordinary projection factor. -/
theorem internal_factor (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (hp : Fn D p) (h : Split D I J U V Q p) :
    let S := rect m u (dom v) h.1
    (∀ a b : Pt D, (S.eq a b ↔ Same V (restrict a hp) (restrict b hp)) ∧
      (S.mem a b ↔ Belongs V (restrict a hp) (restrict b hp))) ∧
    (∀ b : Unary D, ∃ a : Pt D, Same V (restrict a hp) b) ∧
    ∀ b : Unary D, Same V (restrict b.lift hp) (pre b hp) := by
  refine ⟨fun a b => ?_,?_,fun _ => .of_all v fun _ _ => rfl⟩
  · exact ⟨graph_law m u v hp h (E := fun i j => a i j = b i j)
      (Tm.eq (a.onGraph hp) (b.onGraph hp)),
      graph_law m u v hp h (E := fun i j => a i j ∈ b i j)
      (Tm.mem (a.onGraph hp) (b.onGraph hp))⟩
  · exact fun b => ⟨b.lift.swap,.of_all v fun _ _ => rfl⟩

theorem square_disintegrates (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D) (le : X ⊆ Y)
    (u : FineMeasure D X U) (v : FineMeasure D Y V) :
    Square D (CountableIn D X) (CountableIn D Y) U V ↔
    Disintegrates D (CountableIn D X) (CountableIn D Y) U V (fun t => t ∩ X) :=
  (square_iff m u.measure v.measure).trans
    ((internal_iff m u.measure v.measure).symm.trans (disintegration_iff m hx hy le u v))


end
end UniversalDet.Boundary

