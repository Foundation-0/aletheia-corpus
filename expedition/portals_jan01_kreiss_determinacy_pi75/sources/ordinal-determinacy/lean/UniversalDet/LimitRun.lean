import UniversalDet.LimitAllSplices
import UniversalDet.LimitPadding

/-!
# Supplying all the structural hypotheses of the presentation

The countable iteration theorem must identify the recursive set orders
and provide their concrete frames. No estimates for the class order,
or properties of any uncountable generic, occur in this interface.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing
variable {r : Recurrence.Rule} {D : Z} {S : Stages.Series}
    {Ω : Cardinal.{0}} {i : Ord}

def labels (D : Z) (S : Stages.Series) : ℕ → Ord → Z
  | 0, i => (S i).P
  | 1, i => (S i).R
  | _, i => rankIn D i

def Complete (r : Recurrence.Rule) :=
  ∀ D, Basis D → (D : Set Z).Countable →
    ∃ S, Legal r D S ∧
      ∀ i, Reflected D i → Realization D (S i).P (S i).R i (Reflected D)

theorem Complete.universal (h : Complete r) : Universal r := by
  intro D b c
  obtain ⟨S,s,_⟩ := h _ b c
  exact ⟨S,s⟩

namespace System
variable (w : System r D S)
include w

theorem prefix_data (d : Limit.Stage Ω D) :
    Prefix Ω (labels D S) (Reflected D) := by
  refine ⟨fun i hi => d.small (w.fields (d.ords i hi)).1,
    fun i hi => d.small (w.fields (d.ords i hi)).2.1,
    fun _ _ h _ hp => (rankIn_iff.mp (w.low _ h hp)).2,
    fun i hi => (w.basic _ (d.ords i hi)).base.refl,?_⟩
  intro i _ _ j lt hj
  exact prefix_project (w.nested _ _ lt (d.ords j hj)).proj (Limit.laws (w.basic _ (d.ords j hj)).base)

theorem cut_order (hi : Reflected D i) :
    CutOrder (presentation w.code) D (carrier D S) (relation D S) i (S i).P (S i).R ∅ := by
  obtain ⟨p,x,_⟩ := w.fields hi.mem
  have a := w.basic i hi.mem
  exact hi.order w.union w.laws ((w.stage_iff p x).mpr ⟨_,hi.mem,rfl,rfl⟩) p x
    (fun _ hp => (rankIn_iff.mp (w.low i hi hp)).2)
    (fun _ => w.below hi.mem) (fun _ hp _ hq => w.reflects hi.mem hp hq) a.top a.hom a.closed

theorem formed (frames : ∀ i, Reflected D i →
    Realization D (S i).P (S i).R i (Reflected D)) :
    Formed (presentation w.code) D := by
  intro i hi
  exact ⟨_,_,formed_at w.union (w.low i hi) (fun _ => w.below hi.mem)
    (fun _ hp _ hq => ⟨w.reflects hi.mem hp hq,w.incl hi.mem⟩) w.laws (frames i hi)⟩

theorem zero : (∅ : Z) ∈ carrier D S :=
  w.sub w.model.omega_mem (w.basic _ w.model.omega_mem).top.1

end System

namespace Complete
variable (l : Complete r)
include l

theorem formed (c : Recurrence.Code r) (E : Z) (b : Basis E) (cnt : (E : Set Z).Countable) :
    Formed (presentation c) E := by
  obtain ⟨T,t,f⟩ := l E b cnt
  exact t.system.formed f

theorem structural (c : Recurrence.Code r) (b : Basis D) {P R : Z}
    (u : UnionOrder (presentation c) D P R) (o : Laws P R) :
    LiteralClosed D P R ∧ Successor.Splices (presentation c) D P R := by
  refine ⟨?_,l.universal.splices b c u o⟩
  obtain ⟨S,w⟩ := l.universal.system b
  obtain ⟨rfl,rfl⟩ := w.same u o
  exact w.closed

end Complete
end
end UniversalDet.Limit.Family
