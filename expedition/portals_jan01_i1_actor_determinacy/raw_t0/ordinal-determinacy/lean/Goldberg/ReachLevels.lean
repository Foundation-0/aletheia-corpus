import Goldberg.LocalLevels

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

theorem Over.realize_subset (ov : Over M X I H N Y J G f) (h : Chronicle M X I H)
    (c : i ∈ I) (u : j ∈ M) (b : f j ∈ f i)
    {k : ℕ} (φ : Form (Option (Fin k))) (v : Fin k → Z) (t : InModel M v)
    (l : InModel (ev G (f j)) (f ∘ v)) (e : definedBy (ev G (f j)) B φ (f ∘ v)) :
    B ∈ ev G (f i) := by
  have a := (ov.passage.elem.mem u (h.display c)).mpr b
  have g := h.ord.mem_trans a c
  have p : InModel (ev H j) v := fun s => (ov.test g (t s)).mpr (l s)
  let U := (ev H j).sep fun x => Holds (ev H j) φ (bindVar x v)
  have y : definedBy (ev H j) U φ v :=
    ⟨sep_subset,fun _ r => mem_sep.trans (and_iff_right r)⟩
  have d := defined_iff.mpr ⟨_,φ,v,p,y⟩
  have r := (h.rule (x := U) c).mpr (.inr ⟨_,a,d⟩)
  have w := h.trans _ (h.old c) r
  have z := (ov.passage.defined (h.old g) w p φ).mp y
  rw [ov.read g] at z
  rw [←defined_unique z e]
  exact (ov.test c w).mp r

def CoveredLevels (N Y J G : Z) :=
  ∀ (α : Type) [Fintype α] (v : α → Z), InModel N v →
    ∃ M X I H f, Over M X I H N Y J G f ∧ Chronicle M X I H ∧
      ∃ w : α → Z, InModel M w ∧ f ∘ w = v

theorem CoveredLevels.pair (h : CoveredLevels N Y J G) (a : i ∈ N) (b : x ∈ N) :
    ∃ M X I H f, Over M X I H N Y J G f ∧ Chronicle M X I H ∧
      ∃ j ∈ M, ∃ y ∈ M, f j = i ∧ f y = x := by
  obtain ⟨M,X,I,H,f,u,v,w,t,l⟩ := h _ ![i,x] (by intro k; fin_cases k; exact a; exact b)
  exact ⟨_,_,_,_,_,u,v,_,t 0,_,t 1,congrFun l 0,congrFun l 1⟩

end
end VerificationMaster.Goldberg
