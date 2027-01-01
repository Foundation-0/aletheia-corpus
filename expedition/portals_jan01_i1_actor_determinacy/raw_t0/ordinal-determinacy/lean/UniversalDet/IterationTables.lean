import UniversalDet.IterationRawAction

/-! Recursive tables at all cuts, including the last cut. -/
namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D O : Z}
  {C : Coding D T} {i k : Ord} {s t : P} {R : Action P}

namespace Coding
variable (C : Coding D T)

def pairs := prod C.poset C.poset
def candidates := C.pairs.powerset ∩ D
def points := insert T.endPt.toZFSet T.endPt.toZFSet
def sequence (C : Coding D T) (O : Z) := ledger D (points (T := T)) C.pairs C.candidates O
def row (O : Z) (i : Ord) := collectTest C.pairs C.candidates O (C.sequence O) i.toZFSet
def action (O : Z) : Action P := fun i p q => pair (C.code p) (C.code q) ∈ C.row O i

omit [Preorder P] in
theorem row_sub (O : Z) (i : Ord) : C.row O i ⊆ C.pairs := sep_subset

omit [Preorder P] in
theorem point (hi : i ≤ T.endPt) : i.toZFSet ∈ points (T := T) := by
  rcases hi.eq_or_lt with rfl|h
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

omit [Preorder P] in
theorem points_trans (T : Frame Ord P Z Z) : (points (T := T)).IsTransitive := by
  intro a ha b hb
  apply mem_insert_of_mem
  rcases mem_insert_iff.mp ha with rfl|ha
  · exact hb
  · exact (isOrdinal_toZFSet T.endPt).mem_trans hb ha

variable {C}
omit [Preorder P] in
theorem row_mem (d : ModelsZF D) (height : T.endPt.toZFSet ∈ D) (ho : O ∈ D)
    (hi : i ≤ T.endPt) : C.row O i ∈ D := by
  have hp := d.product C.known C.known
  have hb := d.power _ hp
  have hj := d.adjoin height height
  exact collectTest_mem d hp hb ho (ledger_mem d hj hp hb ho)
    (d.trans _ hj (point hi))

omit [Preorder P] in
theorem seq_right {Y : Z} (h : pair i.toZFSet Y ∈ C.sequence O) : Y ∈ C.candidates := by
  unfold sequence ledger at h
  have hsub := (mem_sep.mp h).1
  exact (pair_mem_prod.mp hsub).2

omit [Preorder P] in
theorem row_iff (d : ModelsZF D) (height : T.endPt.toZFSet ∈ D) (ho : O ∈ D)
    (hi : i ≤ T.endPt) {Y : Z} :
    pair i.toZFSet Y ∈ C.sequence O ↔ Y = C.row O i := by
  have h : pair i.toZFSet (C.row O i) ∈ C.sequence O :=
    ledger_row d (points_trans T) (d.adjoin height height) (d.product C.known C.known)
      ho (point hi)
  have sub : ∀ t ∈ C.candidates, t ⊆ C.pairs :=
    fun _ e => mem_powerset.mp (mem_inter.mp e).1
  have v : ValidTesting D (points (T := T)) C.pairs C.candidates O (C.sequence O) :=
    ledger_valid (points_trans T) sub
  exact ⟨fun he => ledger_unique (points_trans T) sub v v (point hi)
    (seq_right he) (seq_right h) he h,
    fun eq => eq.symm ▸ h⟩

theorem action_iff (d : ModelsZF D) (a : Alphabet C) (ho : O ∈ D)
    (hk : k ≤ T.endPt) :
    C.action O k s t ↔ ∀ i < k,
      pair (pair i.toZFSet (C.row O i)) (pair (C.code s) (C.code t)) ∈ O := by
  constructor
  · intro h i hi
    obtain ⟨u,_,he,hu⟩ := (mem_sep.mp h).2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
    rwa [← (row_iff d a.height ho (hi.le.trans hk)).mp he]
  · intro h
    refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a.contains _,a.contains _⟩,?_⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    have hh := (row_iff (C := C) d a.height ho (hi.le.trans hk)).mpr rfl
    exact ⟨_,seq_right hh,hh,h i hi⟩

end Coding

/-- No tails enter a comparison at a smaller cut. -/
theorem cut_invariant (A : T.Presentation) (hk : k ≤ T.endPt)
    {p q : P} {b : Ord} (rule : ∀ s t, R k s t ↔ T.MatchesAt R b p q k s t)
    (r : R k s t) : R k (T.proj k s) (T.proj k t) :=
  (rule _ _).mpr (((rule _ _).mp r).proj A hk)

theorem change_perm (A : T.Presentation) (a : Alphabet C)
    (hk : k < T.endPt) {p q : P} {b : Ord} (ch : T.Change R k)
    (rule : ∀ s t, R k s t ↔ T.MatchesAt R b p q k s t) {Y : Z}
    (enc : ∀ s t, pair (C.code s) (C.code t) ∈ Y ↔ R k s t) :
    Permutes (a.earlier k) a.relation ∅ (Y ∩ prod (a.earlier k) (a.earlier k)) := by
  have src : ∀ x ∈ a.earlier k, ∃ s : P, C.code s = x ∧ T.proj k s = s := by
    intro x hx
    obtain ⟨s,rfl⟩ := C.range _ (mem_sep.mp hx).1
    exact ⟨s,rfl,(a.earlier_iff hk _).mp hx⟩
  have label : ∀ x y, pair (C.code x) (C.code y) ∈ Y ∩ prod (a.earlier k) (a.earlier k) ↔
      R k x y ∧ T.proj k x = x ∧ T.proj k y = y := by
    intro x y
    rw [mem_inter,enc,pair_mem_prod,a.earlier_iff hk,a.earlier_iff hk]
  have unique : ∀ s t x y, R k s t → R k x y →
      T.proj k s = s → T.proj k t = t → T.proj k x = x → T.proj k y = y →
      (s = x ↔ t = y) := by
    intro s t x y h h' u v r w
    have eq := ch.equivalent _ _ _ _ h h'
    rwa [u,v,r,w] at eq
  constructor
  · refine ⟨fun _ h => (mem_inter.mp h).2,?_⟩
    intro x hx
    obtain ⟨s,rfl,hs⟩ := src _ hx
    obtain ⟨t,hst⟩ := ch.forward s
    have h := cut_invariant A hk.le rule hst
    rw [hs] at h
    have fixed := proj_proj A le_rfl hk.le t
    refine ⟨_,(label _ _).mpr ⟨h,hs,fixed⟩,?_⟩
    intro y hy
    obtain ⟨u,rfl,_⟩ := src _ (pair_mem_prod.mp (mem_inter.mp hy).2).2
    obtain ⟨hu,_,eq⟩ := (label _ _).mp hy
    exact congrArg C.code ((unique _ _ _ _ hu h hs eq hs fixed).mp rfl)
  · intro y hy
    obtain ⟨t,rfl,ht⟩ := src _ hy
    obtain ⟨s,hst⟩ := ch.backward t
    have h := cut_invariant A hk.le rule hst
    rw [ht] at h
    have fixed := proj_proj A le_rfl hk.le s
    exact ⟨_,(a.earlier_iff hk _).mpr fixed,(label _ _).mpr ⟨h,fixed,ht⟩⟩
  · intro x hx y hy z hz hxz hyz
    obtain ⟨s,rfl,hs⟩ := src _ hx
    obtain ⟨t,rfl,ht⟩ := src _ hy
    obtain ⟨u,rfl,hu⟩ := src _ hz
    exact congrArg C.code ((unique _ _ _ _ ((label _ _).mp hxz).1
      ((label _ _).mp hyz).1 hs hu ht hu).mpr rfl)
  · intro x hx y hy u hu v hv l r
    obtain ⟨s,rfl,hs⟩ := src _ hx
    obtain ⟨t,rfl,ht⟩ := src _ hy
    obtain ⟨s',rfl,hs'⟩ := src _ hu
    obtain ⟨t',rfl,ht'⟩ := src _ hv
    have eq := ch.order _ _ _ _ ((label _ _).mp l).1 ((label _ _).mp r).1
    rw [hs,ht,hs',ht'] at eq
    exact (a.relates_code _ _).trans (eq.trans (a.relates_code _ _).symm)
  · exact fun _ h => False.elim (notMem_empty _ h)

end
end UniversalDet.Iteration.Frame
