import Foundations.ClosurePoint
import UniversalDet.LimitRankInternal

/-! A class of ordinals in a transitive ZF model containing the limit
closure points of a definable relation. The relations can be combined
even when single-step bounds are not monotone in the right argument. -/
namespace UniversalDet.Foundations.Levy
noncomputable section
open ZFSet Order Recurrence Closing
variable {M : Z} {P Q : Ord → Prop} {α δ : Ord} {R S : Rule}

def Closed (R : Rule) (M : Z) (δ : Ord) :=
  ∀ β < δ, ∃ γ < δ, R M ∅ ∅ β.toZFSet γ.toZFSet

def Often (M : Z) (P : Ord → Prop) :=
  ∃ R : Rule, Code R ∧ Total R M ∅ ∅ ∧ Down R M ∅ ∅ ∧
    ∀ δ : Ord, δ.toZFSet ∈ M → IsSuccLimit δ → Closed R M δ → P δ

theorem Often.above (o : Often M P) (m : ModelsZF M) (ha : α.toZFSet ∈ M) :
    ∃ δ > α, δ.toZFSet ∈ M ∧ IsSuccLimit δ ∧ P δ := by
  obtain ⟨_,c,t,d,w⟩ := o
  obtain ⟨δ,l,h,k,z⟩ := point m m.empty m.empty ha c t d
  exact ⟨δ,l,h,k,w δ h k z⟩

theorem Often.imp (o : Often M P) (h : ∀ δ : Ord, δ.toZFSet ∈ M → IsSuccLimit δ →
    P δ → Q δ) : Often M Q := by
  obtain ⟨R,c,t,d,w⟩ := o
  exact ⟨R,c,t,d,fun δ k l b => h δ k l (w δ k l b)⟩

theorem often_true (m : ModelsZF M) : Often M (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => True,?_,?_,fun _ _ => trivial,fun _ _ _ _ => trivial⟩
  · intro ι x f i j
    exact Block.change (Expressible.eq i i) (fun _ _ => by simp)
  intro α ha
  exact ⟨α+1,lt_succ α,by rw [Ordinal.toZFSet_add_one]; exact m.adjoin ha ha,trivial⟩

def combine (R S : Rule) : Rule := fun M X F i j =>
  (∃ k ∈ j, R M X F i k) ∧ (∃ k ∈ j, S M X F i k)

theorem combined (r : Code R) (s : Code S) : Code (combine R S) := by
  intro ι x f i j
  unfold combine
  apply Expressible.conj
  · apply Expressible.bounded
    apply r
  apply Expressible.bounded
  apply s

theorem larger (m : ModelsZF M) {a b : Ord} (ha : a.toZFSet ∈ M) (hb : b.toZFSet ∈ M) :
    ∃ c : Ord, a < c ∧ b < c ∧ c.toZFSet ∈ M := by
  have hm : (max a b).toZFSet ∈ M := by
    rcases le_total a b with e|e
    · rwa [max_eq_right e]
    rwa [max_eq_left e]
  refine ⟨_,(le_max_left a b).trans_lt (lt_succ _),(le_max_right a b).trans_lt (lt_succ _),?_⟩
  rw [show succ (max a b) = max a b + 1 from rfl,Ordinal.toZFSet_add_one]
  exact m.adjoin hm hm

theorem Often.and (o : Often M P) (p : Often M Q) (m : ModelsZF M) :
    Often M (fun δ => P δ ∧ Q δ) := by
  obtain ⟨R,r,t,d,w⟩ := o
  obtain ⟨S,s,u,e,z⟩ := p
  refine ⟨combine R S,combined r s,?_,?_,?_⟩
  · intro α ha
    obtain ⟨a,l,ha,h⟩ := t α ha
    obtain ⟨b,_,hb,k⟩ := u α (by assumption)
    obtain ⟨c,x,y,hc⟩ := larger m ha hb
    exact ⟨c,l.trans x,hc,⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr x,h⟩,
      ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr y,k⟩⟩
  · rintro a b c l ⟨⟨i,hi,h⟩,j,hj,k⟩
    obtain ⟨β,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨γ,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    exact ⟨⟨_,hi,d l h⟩,_,hj,e l k⟩
  intro δ h l k
  constructor
  · apply w δ h l
    intro β lt
    obtain ⟨_,q,⟨i,hi,b⟩,_⟩ := k β lt
    obtain ⟨a,j,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact ⟨a,j.trans q,b⟩
  apply z δ h l
  intro β lt
  obtain ⟨_,q,_,i,hi,b⟩ := k β lt
  obtain ⟨a,j,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  exact ⟨a,j.trans q,b⟩

end
end UniversalDet.Foundations.Levy
