import SupportBase.Images
import Coding.Definable

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
variable {t u v w p q r s e h k l M G : Z} {ι : Type}
variable {P Q T Y E J S N : Z}

theorem Inner.real_index (z : Inner D H A) (ad : AD D) (t : Theta D K) :
    ∃ Y, AllLocal D H (Cantor D) Y ∧ ∃ E, Local D H E ∧ IsFunc Y K E ∧ Injects Y K E := by
  obtain ⟨Y,u,b⟩ := z.all_local (reals z.m)
  obtain ⟨w,g⟩ := z.selector z.a z.out z.inside u (fun y h => ((b y).mp h).2)
  have sub : Y ⊆ powers D (Cantor D) := by
    intro y h
    obtain ⟨s,p⟩ := (b _).mp h
    exact mem_powers.mpr ⟨p.1,s⟩
  obtain ⟨E,h,e,r⟩ := Coding.definable z.m ad t u.1 sub w
  have k : Local D H K := atom t.1 (.inl t.2.1)
  exact ⟨_,⟨u,b⟩,_,inferOp z.m Coding.encode_code k u g (omega z.m) h e,r⟩

theorem Inner.indexing (z : Inner D H A) (ad : AD D) (t : Theta D K) (q : Local D H Q)
    (g : Local D H G) (f : IsFunc Q (Cantor D) G) (j : Injects Q (Cantor D) G) :
    ∃ X J, Indexing D H Q K X J := by
  have m := z.m
  obtain ⟨X,u,b⟩ := z.all_local q
  obtain ⟨Y,⟨v,d⟩,E,e,a,r⟩ := z.real_index ad t
  obtain ⟨J,h,l⟩ := separate m sends_code u g v e (m.product u.1 t.1) (by
    rintro _ _ ⟨_,p,_,_,rfl,_,_,_,w⟩
    exact pair_mem_prod.mpr ⟨p,(pair_mem_prod.mp (a.1 w)).2⟩)
  have read (x i : Z) (p : pair x i ∈ J) :
      x ∈ X ∧ ∃ y ∈ Y, Send D G x y ∧ pair y i ∈ E := by
    obtain ⟨_,s,_,_,w,o,k,c,n⟩ := (l _ (m.trans _ h.1 p)).mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w
    exact ⟨s,o,k,c,n⟩
  refine ⟨X,J,⟨u,b⟩,h,?_,?_,?_⟩
  · intro x p
    obtain ⟨s,w⟩ := (b x).mp p
    obtain ⟨y,c,o,v⟩ := send_exists m g w s f
    have y' := (d _).mpr ⟨o,c⟩
    obtain ⟨i,k,n⟩ := (isFunc_iff.mp a).2.2 _ y'
    exact ⟨_,k,(l _ (m.ordered w.1 (m.trans _ t.1 k))).mpr ⟨_,p,_,m.trans _ t.1 k,
      rfl,_,y',v,n⟩⟩
  · intro x i p
    obtain ⟨u,_,_,_,d⟩ := read x i p
    exact ⟨u,(pair_mem_prod.mp (a.1 d)).2⟩
  intro x y i p q
  obtain ⟨px,w,hw,w₁,w₂⟩ := read _ _ p
  obtain ⟨py,o,ho,o₁,o₂⟩ := read _ _ q
  have det := (isFunc_iff.mp a).2.1
  obtain rfl := r.2 _ hw _ ho ((ev_eq det w₂).trans (ev_eq det o₂).symm)
  have sx := ((b _).mp px).1
  have sy := ((b _).mp py).1
  exact ZFSet.ext fun _ => ⟨fun l => send_back m f j sx sy w₁ o₁ l,
    fun l => send_back m f j sy sx o₁ w₁ l⟩

end Names
end
end VerificationMaster.Support
