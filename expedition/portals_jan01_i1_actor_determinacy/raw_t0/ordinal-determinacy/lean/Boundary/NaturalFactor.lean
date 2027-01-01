import Boundary.ClubGames
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {p : Z → Z} {Q : Z}

/-- The V-side map is an isomorphism, and the commuting triangle
is required on every first-stage element, including nonconstants. -/
def InternalFactor (I J U V : Z) (hp : Fn D p) :=
  ∃ (N : Type 1) (R : N → N → Prop) (r : Raw D I U) (s : Raw D J V)
    (a : Upper R r) (b : Upper R s), Function.Surjective b.arrow ∧
    ∀ f : Unary D, a.arrow f = b.arrow (pre f hp)

theorem InternalFactor.square {hp : Fn D p} (h : InternalFactor I J U V hp) :
    Square D I J U V := by
  obtain ⟨N,R,r,s,a,b,_,k⟩ := h
  exact ⟨N,R,r,s,a,b,fun x h => k (Unary.ground h)⟩

def identityStep (m : ModelsZF D) (v : IsMeasure D J V) : Step D J V :=
  rect m v (dom v) (family_graph (f := point D J) m (dom v)
    (by have a := dom v; unfold point; uniform) (fun _ h => point_measure m (dom v) h))

theorem identity_onto (m : ModelsZF D) (v : IsMeasure D J V) :
    Function.Surjective (identityStep m v).upper.arrow := by
  let S := identityStep m v
  intro z
  obtain ⟨a,rfl⟩ := S.upper.onto z
  let f : Unary D := ⟨fun j => a j j,a.use () ()⟩
  refine ⟨f,(S.upper.eq f.lift a).mpr ?_⟩
  apply AE.of_all v
  intro i h
  change AE (ev (graphOn J (point D J)) i) (fun x => a i i = a i x)
  rw [ev_graph h,point_event m (dom v) h]

theorem split_internal_factor (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (hp : Fn D p) (k : Split D I J U V Q p) : InternalFactor I J U V hp := by
  let T := identityStep m v
  let S := rect m u (dom v) k.1
  obtain ⟨e,h,t⟩ := internal_factor m u v hp k
  let a : Upper T.rel S.raw := {
    toTarget := fun x => T.upper.arrow (restrict x hp)
    onto := by
      intro z
      obtain ⟨b,rfl⟩ := identity_onto m v z
      obtain ⟨x,r⟩ := h b
      exact ⟨x,((T.upper.reflect _ _).1.mpr r)⟩
    eq := fun x y => (T.upper.reflect _ _).1.trans (e x y).1.symm
    mem := fun x y => (T.upper.reflect _ _).2.trans (e x y).2.symm }
  exact ⟨_,T.rel,S.raw,T.raw,a,T.upper,identity_onto m v,
    fun f => (T.upper.reflect _ _).1.mpr (t f)⟩

theorem factor_criterion (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D) (le : X ⊆ Y)
    (u : FineMeasure D X U) (v : FineMeasure D Y V) :
    let I := CountableIn D X
    let J := CountableIn D Y
    let p := fun t => t ∩ X
    let hp : Fn D p := by unfold p; model
    (Square D I J U V ↔ ProductTest D I J U V) ∧
    (ProductTest D I J U V ↔ Disintegrates D I J U V p) ∧
    (Disintegrates D I J U V p ↔ InternalFactor I J U V hp) := by
  have e := square_iff m u.measure v.measure
  have h := square_disintegrates m hx hy le u v
  exact ⟨e,e.symm.trans h,fun ⟨_,q⟩ => split_internal_factor m u.measure v.measure _ q,
    fun k => h.mp k.square⟩


end
end UniversalDet.Boundary

