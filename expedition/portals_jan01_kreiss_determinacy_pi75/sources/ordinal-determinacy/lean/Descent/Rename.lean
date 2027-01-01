import Descent.Read
import Descent.Table

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

def recode (D K L C H R : Z) :=
  (prod (powers D (prod K K)) (powers D L)).sep fun z =>
    ∃ B ∈ powers D (prod K K), pair B (right z) ∈ R ∧ move D K C H B = left z

namespace Atlas
variable (h : Atlas D K M N H C)
include h

theorem recoded (l : L ∈ D) (r : R ∈ D) : recode D K L C H R ∈ D := by
  have m := h.zf
  have k := dom h.last
  have d := m.power _ (m.product k k)
  have f := move_fn m k h.compress.1 h.fibres.1
  have b := left_fn m
  have g : Fn D right := by unfold right; model
  unfold recode
  generalize move D K C H = u at f ⊢
  apply Rel.sep m (m.product d (m.power _ l))
  model

theorem into (a : A ∈ powers D L) (b : B ∈ powers D (prod K K)) (v : pair B A ∈ R) :
    pair (move D K C H B) A ∈ recode D K L C H R :=
  mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h.moved_on (mem_powers.mp b).1,a⟩,B,b,
    by rwa [right_pair],left_pair.symm⟩

omit h in
theorem source (y : pair X A ∈ recode D K L C H R) :
    ∃ B ∈ powers D (prod K K), pair B A ∈ R ∧ move D K C H B = X := by
  have u := (mem_sep.mp y).2
  rwa [left_pair,right_pair] at u

theorem descend_list (r : Table D K L M R)
    (s : A ∈ traces D L) (t : B ∈ traces D (prod K K))
    (c : ∀ Z ∈ A, ∃ X ∈ B, pair X Z ∈ recode D K L C H R) :
    ∃ E ∈ traces D (prod K K), (∀ Z ∈ A, ∃ X ∈ E, pair X Z ∈ R) ∧
      (∀ X ∈ E, move D K C H X ∈ B) := by
  have m := h.zf
  have z := (countable_parts t).1
  have k := dom h.last
  have o := m.power _ (m.product k k)
  have g := move_fn m k h.compress.1 h.fibres.1
  let Y := (powers D (prod K K)).sep (fun x => move D K C H x ∈ B)
  have y : Y ∈ D := by
    unfold Y
    generalize move D K C H = u at g ⊢
    apply Rel.sep m o
    model
  have d : ∀ Z ∈ A, ∃ X ∈ Y, pair X Z ∈ R := by
    intro Z i
    obtain ⟨X,a,e⟩ := c _ i
    obtain ⟨S,b,p,rfl⟩ := source e
    exact ⟨_,mem_sep.mpr ⟨b,a⟩,p⟩
  by_cases v : A.Nonempty
  · obtain ⟨a,u⟩ := v
    obtain ⟨_,b,_⟩ := d a u
    obtain ⟨f,w,j⟩ := TA.cover m r.dc y r.table s ⟨_,b⟩ d
    have q := range_small m y w (p := fun n => (f n).val) (fun n => (f n).property)
    refine ⟨_,small_mono q sep_subset,?_,fun _ a => (mem_sep.mp ((countable_parts q).2 a)).2⟩
    intro i r
    obtain ⟨n,l⟩ := j _ r
    exact ⟨_,mem_range.mpr ⟨n,rfl⟩,l⟩
  exact ⟨_,empty_small m,fun _ b => (v ⟨_,b⟩).elim,fun _ b => (notMem_empty _ b).elim⟩

end Atlas

end
end VerificationMaster.Descent
