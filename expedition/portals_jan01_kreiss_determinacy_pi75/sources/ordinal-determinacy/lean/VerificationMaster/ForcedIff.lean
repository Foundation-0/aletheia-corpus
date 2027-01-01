import VerificationMaster.All

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Limit Iteration

theorem iff_forced (m : ModelsZF M) (hd : D ∈ M) (o : D.IsOrdinal) (hx : X ∈ M)
    (hy : Y ∈ M) (hz : Z' ∈ M) (ht : T ∈ M) (hh : H ∈ M) :
    All M D X Y Z' T H ↔ Forced M D X Y Z' T H := by
  refine ⟨?_,fun f _ _ => partition m hd hx hy hz ht hh f⟩
  intro a
  have sub : ({X,Y,Z',T,H,D} : Set Z) ⊆ (M : Set Z) := by
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact hx
    · exact hy
    · exact hz
    · exact ht
    · exact hh
    · exact hd
  obtain ⟨W,π,e,f,_⟩ := map_in m.trans m.omega_mem sub
    (by exact ((((((Set.countable_singleton D).insert H).insert T).insert Z').insert Y).insert X))
    (fun _ _ => False)
  obtain ⟨x,xw,rfl⟩ := f X (by simp)
  obtain ⟨y,yw,rfl⟩ := f Y (by simp)
  obtain ⟨z,zw,rfl⟩ := f Z' (by simp)
  obtain ⟨t,tw,rfl⟩ := f T (by simp)
  obtain ⟨h,hw,rfl⟩ := f H (by simp)
  obtain ⟨d,dw,rfl⟩ := f D (by simp)
  have w := Down.model e.elem e.left m e.omega
  have k' := (e.ordinal dw).mpr o
  have vals : InModel W ![omegaZ,d,x,y,z,t,h] := by
    intro i; fin_cases i
    · exact e.omega
    · exact dw
    · exact xw
    · exact yw
    · exact zw
    · exact tw
    · exact hw
  have k : Test W omegaZ d x y z t h ↔
      Test M (π omegaZ) (π d) (π x) (π y) (π z) (π t) (π h) :=
    test_code.transfer e.elem e.left e.right _ vals
  rw [e.fix,test_iff w dw k',test_iff m hd o] at k
  exact (transport_forced w m e dw xw yw zw tw hw).mp
    (countable_forced w e.count dw k' xw yw zw tw hw (k.mpr a))

end
end VerificationMaster.Nice
