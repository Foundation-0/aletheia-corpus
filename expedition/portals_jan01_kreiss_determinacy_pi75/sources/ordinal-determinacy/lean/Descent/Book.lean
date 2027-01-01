import Descent.Base
import Exclusion.CompressDef

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

def reg (D K : Z) := (names D K).sep (Regressive K)
def nil (K : Z) := graphOn K fun _ => (∅ : Z)
def key (C H i f : Z) := ev (ev C (ev H i)) f
def label (C H f i : Z) := if i ∈ ev H i then key C H i f else ∅
def liftPoint (C H f i : Z) := pair i (label C H f i)
def common (D K C H i x : Z) := (reg D K).sep fun f => i ∈ ev H i ∧ key C H i f = x
def reps (D K C H i x : Z) :=
  if ∃ f ∈ common D K C H i x, f = f then common D K C H i x else {nil K}

theorem reg_old (m : ModelsZF D) (k : K ∈ D) : reg D K ∈ D := by
  apply Rel.sep m (names_old m k)
  unfold Regressive
  have e := m.empty
  model

theorem reg_typed (a : F ∈ reg D K) : F ∈ D ∧ IsFunc K K F :=
  name_iff.mp (mem_sep.mp a).1

theorem nil_old (m : ModelsZF D) (k : K ∈ D) : nil K ∈ D :=
  graph_mem m k (Tm.const m.empty)

theorem reps_old (m : ModelsZF D) (k : K ∈ D) (c : C ∈ D) (p : H ∈ D) :
    Tm D (fun v : Option Unit → Z => reps D K C H (v (some ())) (v none)) := by
  have b := reg_old m k
  have n := nil_old m k
  unfold reps common key
  model

theorem point_fn (m : ModelsZF D) (c : C ∈ D) (p : H ∈ D) (f : F ∈ D) :
    Fn D (liftPoint C H F) := by
  have e := m.empty
  unfold liftPoint label key
  model

structure Atlas (D K M N H C : Z) : Prop extends Base D K M N H where
  compress : Compression D K C

namespace Atlas
variable (h : Atlas D K M N H C)
include h

theorem empty : (∅ : Z) ∈ K := by
  obtain ⟨a,b⟩ := h.last.domain
  by_contra q
  have w := (isOrdinal_empty.notMem_iff_subset h.ord).mp q
  exact notMem_empty _ (w b)

theorem nil_reg : nil K ∈ reg D K := by
  refine mem_sep.mpr ⟨name_iff.mpr ⟨nil_old h.zf (dom h.last),
    graph_fn (fun _ _ => h.empty)⟩,?_⟩
  exact fun _ i => .inr (ev_graph i)

theorem at_key (f : F ∈ reg D K) (i : a ∈ K) :
    liftPoint C H F a ∈ prod K K ∧ left (liftPoint C H F a) = a := by
  refine ⟨pair_mem_prod.mpr ⟨i,?_⟩,left_pair⟩
  obtain ⟨w,z⟩ := mem_sep.mp f
  unfold label
  split
  · exact (h.compress.2 _ (h.fibres.atIndex i) ⟨_,i,by assumption⟩).1 _ w z
  exact h.empty

end Atlas

end
end VerificationMaster.Descent
