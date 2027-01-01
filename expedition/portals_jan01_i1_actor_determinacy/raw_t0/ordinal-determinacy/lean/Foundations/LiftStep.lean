import Foundations.LiftClosure

/-! A full elementary shift from one transitive source. The host
provides only a map between two internal power sets. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

structure Step (M Q R I J D : Z) (k : Z → Z) : Prop where
  target : D ∈ M
  model : ModelsZFC D
  closed : Lift.Closed M D
  elem : Elementary (fun _ => False) Q D k
  graph : graphOn Q k ∈ M
  fixes : ∀ x ∈ I, k x = x
  support : k I = J
  capture : ambient D J ⊆ ambient R J

theorem change_support (m : ModelsZFC M) (q : ModelsZFC Q) (r : ModelsZF R) (u : Q ∈ M)
    (v : R ∈ M) (i : I ∈ Q) (t : J ∈ R) (a' : A ∈ R) (b' : B ∈ R)
    (l : Level omegaZ I) (h : Level omegaZ J) (p : ambient Q I = ambient R I)
    (x : Stretch.Maps R omegaZ I A J B) (c : Lift.Closed M Q) (s : Lift.Closed M J) :
    ∃ D k, Step M Q R I J D k ∧ k A = B := by
  obtain ⟨j,g,e,f,w,y⟩ := Stretch.full r (r.trans _ t x.1) a' t b' l.trans h.trans x
  rw [← p] at g e
  have d : Scale Q I R J j := ⟨q,r,i,t,l,h,e,w,f⟩
  obtain ⟨D,z,bld⟩ := build m d u (m.1.trans _ v t) (m.1.trans _ v g) c s
  have a : A ∈ ambient Q I := by rw [p]; exact small_mem a' (fun _ k => x.2.1 _ k)
  let b := bld.values
  exact ⟨_,_,⟨bld.target,b.model,bld.closed c s,b.elementary,bld.shift_mem,
    fun _ z => b.fixed_low z,b.support,b.trace_power⟩,(b.agree a).trans y⟩

end
end UniversalDet.Foundations.Lift
