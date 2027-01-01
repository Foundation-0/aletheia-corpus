import UniversalDet.ForcingAnswer
/-! Truth for atomic equality and membership of arbitrary (raw) set names.
In particular we never select a maximal antichain. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration

variable {M P R g x y p : Z}

def CorrectEq (M P R g x y : Z) :=
  val g x = val g y ↔ ∃ p ∈ g, EqAt M P R x y p

theorem CorrectEq.flip (h : CorrectEq M P R g x y) : CorrectEq M P R g y x :=
  by
    unfold CorrectEq at *
    exact eq_comm.trans (h.trans (exists_congr fun _ => and_congr_right fun _ => eq_symm))

namespace Base
variable (b : Base M P R) (gen : Generic M P R g)
include b gen

theorem membership (hx : x ∈ M) (hy : y ∈ M)
    (ih : ∀ v ∈ M, ∀ t ∈ P, pair v t ∈ y → CorrectEq M P R g x v) :
    val g x ∈ val g y ↔ ∃ p ∈ g, Reply M P R x y p := by
  rw [mem_val_ground b.model.trans hy]
  constructor
  · rintro ⟨v,hv,t,ht,k,e⟩
    have ht' := gen.cond _ ht
    obtain ⟨p,hp,h⟩ := (ih v hv t ht' k).mp e.symm
    obtain ⟨r,hr,l,m⟩ := gen.directed p hp t ht
    exact ⟨r,hr,v,hv,t,ht',k,m,b.eq_mono hx hv h l⟩
  · rintro ⟨p,hp,v,hv,t,ht,k,l,h⟩
    exact ⟨v,hv,t,gen.upward p hp t ht l,k,((ih v hv t ht k).mpr ⟨p,hp,h⟩).symm⟩

theorem inclusion (hx : x ∈ M) (hy : y ∈ M)
    (ih : ∀ u ∈ M, ∀ s ∈ P, pair u s ∈ x → ∀ v ∈ M, ∀ t ∈ P, pair v t ∈ y →
      CorrectEq M P R g u v) :
    val g x ⊆ val g y ↔ ∃ p ∈ g, One M P R x y p (EqAt M P R) := by
  constructor
  · intro sub
    apply b.one_of_no_failure gen hx hy
    rintro q hq ⟨u,hu,s,hs,k,l,no⟩
    have e : val g u ∈ val g x :=
      mem_val.mpr ⟨u,s,gen.upward _ hq _ hs l,k,rfl⟩
    obtain ⟨p,hp,h⟩ := (b.membership gen hu hy (ih _ hu _ hs k)).mp (sub e)
    obtain ⟨r,hr,m,n⟩ := gen.directed _ hp _ hq
    exact no ⟨r,gen.cond _ hr,n,b.reply_mono hu h m⟩
  · rintro ⟨p,hp,h⟩ z hz
    obtain ⟨u,hu,s,hs,k,rfl⟩ := (mem_val_ground b.model.trans hx).mp hz
    exact (b.membership gen hu hy (ih _ hu _ (gen.cond _ hs) k)).mpr
      (b.witness gen hp hx hy h hs k)

theorem equality (hx : x ∈ M) (hy : y ∈ M) : CorrectEq M P R g x y := by
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) generalizing y with
  | h x ih =>
    have xy := b.inclusion gen hx hy
      (fun u hu _ _ k _ hv _ _ _ => ih u (first_lower k) hu hv)
    have yx := b.inclusion gen hy hx
      (fun _ hv _ _ _ u hu _ _ k => (ih u (first_lower k) hu hv).flip)
    constructor
    · intro e
      obtain ⟨p,hp,k⟩ := xy.mp (fun _ h => e ▸ h)
      obtain ⟨q,hq,l⟩ := yx.mp (fun _ h => e.symm ▸ h)
      obtain ⟨r,hr,m,n⟩ := gen.directed _ hp _ hq
      exact ⟨r,hr,(b.eq_iff hx hy (gen.cond _ hr)).mpr ⟨b.one_mono k m,b.one_mono l n⟩⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨k,l⟩ := (b.eq_iff hx hy (gen.cond _ hp)).mp h
      exact ZFSet.ext fun _ => ⟨fun h => xy.mpr ⟨p,hp,k⟩ h,fun h => yx.mpr ⟨p,hp,l⟩ h⟩

theorem mem_truth (hx : x ∈ M) (hy : y ∈ M) :
    val g x ∈ val g y ↔ ∃ p ∈ g, Reply M P R x y p :=
  b.membership gen hx hy (fun _ hv _ _ _ => b.equality gen hx hv)

end Base
end
end UniversalDet.Forcing
