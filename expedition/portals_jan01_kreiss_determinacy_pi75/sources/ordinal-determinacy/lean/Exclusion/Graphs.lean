import Exclusion.Labels
import Coding.Selection

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

variable {p : Z → Z}

/-- The bounded measure and its initial support determine one ordinal
containing the codes of all its regressive graphs. -/
def tip (K H : Z) := firstIn (K.sep fun x => x ∈ H)

theorem tip_mem (o : K.IsOrdinal) (a : Bounded K H) : tip K H ∈ K ∧ tip K H ∈ H := by
  obtain ⟨j,b,c⟩ := a
  exact mem_sep.mp (Coding.minimum (A := K.sep fun x => x ∈ H) o sep_subset
    ⟨_,mem_sep.mpr ⟨b,c⟩⟩)

def roof (K H : Z) (p : Z → Z) := p (pair (tip K H) (tip K H))
def nodeCode (p : Z → Z) (f x : Z) := p (pair x (ev f x))
def law (D K : Z) (p : Z → Z) (H f : Z) :=
  push D (roof K H p) H (nodeCode p f)

theorem roof_mem (o : K.IsOrdinal) (b : BoxMap K p) (a : Bounded K H) : roof K H p ∈ K :=
  b.1 _ (pair_mem_prod.mpr ⟨(tip_mem o a).1,(tip_mem o a).1⟩)

theorem code_below (o : K.IsOrdinal) (b : BoxMap K p) (h : IsMeasure D K H)
    (a : Bounded K H) (r : Regressive K f) :
    AE H fun x => nodeCode p f x ∈ roof K H p := by
  obtain ⟨u,v⟩ := tip_mem o a
  have s : prod (tip K H) (tip K H) ⊆ prod K K := by
    intro z e
    obtain ⟨i,t,j,w,rfl⟩ := mem_prod.mp e
    exact pair_mem_prod.mpr ⟨o.mem_trans t u,o.mem_trans w u⟩
  refine (AE.of_mem v).mono h ?_
  intro x k l
  have e : ev f x ∈ tip K H := by
    rcases r x k with d|d
    · exact (o.mem u).mem_trans d l
    rw [d]
    by_contra no
    exact notMem_empty x (((isOrdinal_empty.notMem_iff_subset (o.mem u)).mp no) l)
  have t : pair x (ev f x) ∈ prod (tip K H) (tip K H) := pair_mem_prod.mpr ⟨l,e⟩
  have j := pair_mem_prod.mpr (And.intro u u)
  have not_box : pair (tip K H) (tip K H) ∉ prod (tip K H) (tip K H) :=
    fun l => mem_irrefl _ (pair_mem_prod.mp l).1
  rcases (o.mem (b.1 _ (s t))).mem_trichotomous (o.mem (b.1 _ j)) with d|d|d
  · exact d
  · exact (not_box (b.2.1 _ (s t) _ j d ▸ t)).elim
  obtain ⟨y,l,w⟩ := b.2.2 _ u _ t _ d
  exact (not_box (b.2.1 _ (s l) _ j w ▸ l)).elim

theorem law_mem (m : ModelsZF D) (o : K.IsOrdinal) (w : Fn D p)
    (b : BoxMap K p) (h : IsMeasure D K H) (a : Bounded K H)
    (s : f ∈ names D K) (r : Regressive K f) :
    law D K p H f ∈ measures D (roof K H p) := by
  have t := (name_iff.mp s).1
  apply measures_iff.mpr
  exact push_measure m h (m.trans _ (dom h) (roof_mem o b a))
    (by unfold nodeCode; model) (code_below o b h a r)

theorem law_eq (m : ModelsZF D) (o : K.IsOrdinal) (w : Fn D p)
    (b : BoxMap K p) (h : IsMeasure D K H) (a : Bounded K H)
    (s : f ∈ names D K) (r : Regressive K f) (t : g ∈ names D K) (q : Regressive K g) :
    law D K p H f = law D K p H g ↔ AE H fun i => ev f i = ev g i := by
  obtain ⟨e,d⟩ := name_iff.mp s
  obtain ⟨u,y⟩ := name_iff.mp t
  have k := dom h
  constructor
  · intro z
    have l := m.trans _ k (roof_mem o b a)
    let P (j : Z) := ∃ x ∈ K, nodeCode p f x = j
    have check : Pred D P := by unfold P nodeCode; model
    have matchF : AE (law D K p H f) P :=
      (push_event m h l (by unfold nodeCode; model) (code_below o b h a r) check).mpr
        (.of_all h fun x a => ⟨_,a,rfl⟩)
    rw [z] at matchF
    refine ((push_event m h l (by unfold nodeCode; model) (code_below o b h a q)
      check).mp matchF).mono h ?_
    rintro i c ⟨x,l,e⟩
    have eq := b.2.1 _ (pair_mem_prod.mpr ⟨l,value d l⟩) _ (pair_mem_prod.mpr ⟨c,value y c⟩) e
    obtain ⟨rfl,o⟩ := pair_inj.mp eq
    exact o
  intro z
  ext A
  simp only [law,push,mem_sep]
  apply and_congr_right
  intro _
  apply AE.by_agreement h
  exact z.mono h fun i _ e => by simp only [nodeCode,e]

end
end VerificationMaster.Exclusion
