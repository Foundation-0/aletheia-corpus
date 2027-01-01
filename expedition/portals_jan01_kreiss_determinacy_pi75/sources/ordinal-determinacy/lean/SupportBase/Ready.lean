import SupportBase.Binder

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {fixed : Bool}
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {Y : Z} {r : Family D} {R : Op}

def Ready (fixed : Bool) (r : Family D) (Y : Z) (R : Op) :=
  ∀ {a b c d w}, a ∈ Y → b ∈ Y → c ∈ Y → d ∈ Y → w ∈ Y → Represents fixed r Y a →
    Represents fixed r Y b → Represents fixed r Y c → Represents fixed r Y d → R a b c d w → Represents fixed r Y w

theorem ready (m : ModelsZF D) (h : Y ∈ D) (c : Code D R)
    (p : ∀ {a b c d x y}, a ∈ Y → b ∈ Y → c ∈ Y → d ∈ Y →
      x ∈ Y → y ∈ Y → R a b c d x → R a b c d y → x = y) :
    Uses D (fun r => Ready fixed r Y R) := by
  apply (lift (fixed := fixed) m h (graph_mem' m h c) (unique_graph p)).gives
  intro r _ k _ _ _ _ _ a b d e f v w x y z
  exact k v w x y f (mem_sep.mpr ⟨pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,pair_mem_prod.mpr ⟨d,e⟩⟩,f⟩,
    _,a,_,b,_,d,_,e,_,f,rfl,z⟩)

theorem Ready.disj {S : Op} (p : Ready fixed r Y R) (q : Ready fixed r Y S) :
    Ready fixed r Y (fun a b c d w => R a b c d w ∨ S a b c d w) := by
  intro a b c d y i j k l e f g h t v
  exact v.elim (p i j k l e f g h t) (q i j k l e f g h t)

theorem only (m : ModelsZF D) (h : Y ∈ D) {R : OrdinalDefinition.Operation}
    (c : OrdinalDefinition.Code R) : Uses D (fun r => Ready fixed r Y (OrdinalDefinition.only R D)) := by
  apply ready m h
  · intro ι _ a b c' d x
    obtain ⟨p,t⟩ := OrdinalDefinition.only_code c a b c' d x
    refine ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,rename Sum.inl p,?_⟩
    intro v hv
    rw [Holds,sat_rename]
    exact t D m.trans _ v hv
  intro _ _ _ _ _ _ _ _ _ _ _ w k l
  exact (k.2 _ (m.trans _ h w) l.1).symm

end
end VerificationMaster.Support
