import SupportBase.ForceCode
import SupportBase.TraceStep

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000


open Names SmallRange.Prefix

theorem real_parameters (lr : IsLR W D) (u : U ∈ D) :
    Local D (Cantor D) U := by
  have m := lr.1.1
  exact on_section m ord_in (Names.reals m) (Names.zero m) (fun _ h => .inr h)
    (show U ∈ sectionL D (Cantor D) ∅ from (internal_section lr) ▸ u)

theorem defines_member {n : ℕ} {v : Fin n → Z} (φ : Form (Option (Fin n)))
    (u : U ∈ D) (uniq : ∀ x ∈ D, Holds D φ (bindVar x v) ↔ x = U) :
    ∃ ψ : Form (Option (Fin n)), ∀ y : Z, y ∈ U ↔ Holds D ψ (bindVar y v) := by
  let f : Option (Fin n) → Option (Option (Fin n)) := Option.map some
  refine ⟨.ex (.conj (.mem (some none) none) (rename f φ)),?_⟩
  intro y
  have read (x) : Holds D (rename f φ) (bindVar x (bindVar y v)) ↔
      Holds D φ (bindVar x v) := by
    have e : (bindVar x (bindVar y v)) ∘ f = bindVar x v := by
      funext i; cases i <;> rfl
    unfold Holds
    rw [sat_rename,e]
  constructor
  · exact fun k => ⟨_,u,k,(read U).mpr ((uniq U u).mpr rfl)⟩
  rintro ⟨x,h,k,b⟩
  obtain rfl := (uniq _ h).mp ((read x).mp b)
  exact k

theorem trace (lr : IsLR W D) (ad : AD D) (t : Theta D K) (o : I.IsOrdinal)
    (u : IsMeasure D I U) :
    ∃ A ∈ D, A ⊆ K ∧ U ∩ sectionL D ∅ A ∈ sectionL D ∅ A := by
  have m := lr.1.1
  obtain ⟨h,n,φ,v,hv,r,k⟩ := real_parameters lr u.internal
  obtain ⟨b,l,s,q⟩ := Coding.parameter_pack m t hv r
  obtain ⟨A,a,g,c,P,R,T,B,p,j,e,f,i,w⟩ := Pool.packed m ad t l s
  obtain ⟨sub,z,o',_,_⟩ := Coding.inner m a t.1 t.2.1 g
  obtain ⟨ψ,d⟩ := defines_member φ h k
  have params := q _ z sub ((o' K t.2.1).mpr t.1) c (fun _ h => (o' _ h).mpr)
  exact ⟨_,a,g,recover_trace m a (internal_section lr) j e f i w u
    ((o' I o).mpr (dom u)) ψ v params (fun y _ => d y)⟩

/-- The real-image support conclusion. There is no separate choice or
regularity hypothesis, and only the minimal-inner-model predicate is used on W. -/
theorem carried (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (o : I.IsOrdinal) (u : IsMeasure D I U) : Reduction.Carried D U := by
  obtain ⟨A,a,s,h⟩ := trace lr ad t o u
  exact support_of_trace lr t a s o u h

theorem small (lr : IsLR W D) (ad : AD D) (o : I.IsOrdinal) (u : IsMeasure D I U) :
    ∃ X ∈ U, ImageOf D (Cantor D) X := by
  obtain ⟨_,t,_⟩ := theta_exists lr.1.1
  exact carried lr ad t o u

theorem support (lr : IsLR W D) (ad : AD D) (t : Theta D K)
    (o : I.IsOrdinal) (u : IsMeasure D I U) :
    ∃ b ∈ K, Reduction.Fits D I U b :=
  (Reduction.carried_iff lr.1.1 t o u).mp (small lr ad o u)

end
end VerificationMaster.Support
