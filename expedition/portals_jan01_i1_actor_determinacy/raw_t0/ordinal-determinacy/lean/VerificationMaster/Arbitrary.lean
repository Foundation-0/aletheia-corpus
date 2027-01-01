import VerificationMaster.Countable
import TransportLarge

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Limit Iteration

/-- Pull the entire test, including this particular order, into one
countable hull. The partition tests are transported as formulas. -/
theorem arbitrary_split (m : ModelsZF M) (hd : D ∈ M) (hx : X ∈ M)
    (hy : Y ∈ M) (hz : Z' ∈ M) (ht : T ∈ M) (hh : H ∈ M)
    (force : Forced M D X Y Z' T H) (o : GroundOrder M P R) (c : ∃ f ∈ M, Onto D P f) :
    Split M omegaZ P R X Y Z' T H := by
  have sub : ({P,R,X,Y,Z',T,H,D} : Set Z) ⊆ (M : Set Z) := by
    rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact o.conditions
    · exact o.order
    · exact hx
    · exact hy
    · exact hz
    · exact ht
    · exact hh
    · exact hd
  obtain ⟨W,π,e,f,_⟩ := map_in m.trans m.omega_mem sub
    (by exact ((((((((Set.countable_singleton D).insert H).insert T).insert Z').insert Y).insert X).insert R).insert P))
    (fun _ _ => False)
  obtain ⟨p,pw,rfl⟩ := f P (by simp)
  obtain ⟨r,rw',rfl⟩ := f R (by simp)
  obtain ⟨x,xw,rfl⟩ := f X (by simp)
  obtain ⟨y,yw,rfl⟩ := f Y (by simp)
  obtain ⟨z,zw,rfl⟩ := f Z' (by simp)
  obtain ⟨t,tw,rfl⟩ := f T (by simp)
  obtain ⟨h,hw,rfl⟩ := f H (by simp)
  obtain ⟨d,dw,rfl⟩ := f D (by simp)
  have w := Down.model e.elem e.left m e.omega
  have sm : Expressible (fun W (v : Fin 3 → Z) => ExteriorHigh.Small W (v 0) (v 1) (v 2)) := by
    unfold ExteriorHigh.Small Bound.Lottery.valid Onto
    firstOrder
  obtain ⟨b,k⟩ := (small_iff pw rw').mp ((sm.transfer e.elem e.left e.right ![d,p,r]
    (by intro i; fin_cases i; exact dw; exact pw; exact rw')).mpr
      ((small_iff o.conditions o.order).mpr ⟨o,c⟩))
  have v := (transport_forced w m e dw xw yw zw tw hw).mpr force
  have vals : InModel W ![omegaZ,p,r,x,y,z,t,h] := by
    intro i; fin_cases i
    · exact e.omega
    · exact pw
    · exact rw'
    · exact xw
    · exact yw
    · exact zw
    · exact tw
    · exact hw
  have s : Split W omegaZ p r x y z t h ↔
      Split M (π omegaZ) (π p) (π r) (π x) (π y) (π z) (π t) (π h) :=
    (split_code 0 1 2 3 4 5 6 7).transfer e.elem e.left e.right _ vals
  rw [e.fix] at s
  exact s.mp (countable_split w e.count xw yw zw tw hw v b k)

theorem partition (m : ModelsZF M) (hd : D ∈ M) (hx : X ∈ M)
    (hy : Y ∈ M) (hz : Z' ∈ M) (ht : T ∈ M) (hh : H ∈ M)
    (force : Forced M D X Y Z' T H) (o : Sieve.forcing (Sieve.inside M) P R)
    (c : Sieve.embeds (Sieve.inside M) P D) :
    Sieve.partition (Sieve.inside M) P R X Y Z' T H := by
  obtain ⟨hp,n,⟨hr,d⟩,r,t,_⟩ := o
  have b : GroundOrder M P R := by
    refine ⟨hp,hr,?_,fun a h => at_iff.mp (r _ h),fun a b c u v =>
      at_iff.mp (t _ _ _ (at_iff.mpr u) (at_iff.mpr v))⟩
    intro z h
    obtain ⟨i,j,hi,hj,e⟩ := d _ h
    exact mem_prod.mpr ⟨i,hi,j,hj,pair_iff.mp e⟩
  exact (split_iff ⟨m,b⟩).mpr (arbitrary_split m hd hx hy hz ht hh force b
    (inj_onto m hp hd n c))

end
end VerificationMaster.Nice
