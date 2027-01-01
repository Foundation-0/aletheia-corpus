import Exclusion.CompressDef
import Literature.Table

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r : Z}
set_option maxHeartbeats 1900000

/-- The order type is allowed to equal K. No sequence of wellorders is an input. -/
def SmallOrders (D K : Z) :=
  ∀ i ∈ K, ∃ J ∈ D, J ⊆ K ∧ ∃ r ∈ D, TA.Index (measures D i) J r ∧
    (∀ j ∈ J, ∃ H ∈ measures D i, ev r H = j) ∧
    ∀ P Q, IsMeasure D i P → IsMeasure D i Q → (Ketonen D i P Q ↔ ev r P ∈ ev r Q)

def RealizesRank (D K i r : Z) :=
  Injects (measures D i) K r ∧
  (∀ P ∈ measures D i, ∀ j ∈ ev r P, ∃ Q ∈ measures D i, ev r Q = j) ∧
  ∀ P ∈ measures D i, ∀ Q ∈ measures D i, (Ketonen D i P Q ↔ ev r P ∈ ev r Q)

theorem SmallOrders.exists_rank (s : SmallOrders D K) (a : i ∈ K) :
    ∃ r ∈ D, RealizesRank D K i r := by
  obtain ⟨J,_,b,r,h,d,p,q⟩ := s _ a
  refine ⟨_,h,⟨fun _ e => b (value d.fn e),?_⟩,
    fun _ e _ z => p _ (d.ord.mem_trans z (value d.fn e)),
    fun _ e _ l => q _ _ (measures_iff.mp e) (measures_iff.mp l)⟩
  intro P a Q c v
  have k := entry d.fn a
  rw [v] at k
  exact d.inj k (entry d.fn c)

theorem RealizesRank.sub (o : K.IsOrdinal) (p : RealizesRank D K i r)
    (q : RealizesRank D K i f) (a : P ∈ measures D i) : ev r P ⊆ ev f P := by
  generalize eq : ev r P = y
  induction y using ZFSet.mem_wf.induction generalizing P with
  | h y ih =>
    intro j e
    obtain ⟨Q,b,c⟩ := p.2.1 _ a j (eq.symm ▸ e)
    have l := (p.2.2 _ b _ a).mpr (show ev r Q ∈ ev r P by rwa [c,eq])
    have z := (q.2.2 _ b _ a).mp l
    have w := ih j e b c
    have d := o.mem (q.1.1 _ b)
    have u := p.1.1 _ b
    rw [c] at u
    rcases ((o.mem u).subset_iff_eq_or_mem d).mp w with t|t
    · rwa [t]
    exact (o.mem (q.1.1 _ a)).mem_trans t z

theorem RealizesRank.unique (o : K.IsOrdinal) (p : RealizesRank D K i r)
    (q : RealizesRank D K i f) (a : P ∈ measures D i) : ev r P = ev f P := by
  ext x
  exact ⟨fun e => p.sub o q a e,fun e => q.sub o p a e⟩

theorem trace_fn (m : ModelsZF D) : Fn D (traces D) := by
  have w := m.omega_mem
  change Fn D (fun i => (powers D (powers D i)).sep (fun a => (¬ ∃ z ∈ a, z = z) ∨
    ∃ f ∈ D, IsFunc omegaZ a f ∧ ∀ z ∈ a, ∃ r ∈ omegaZ, pair r z ∈ f))
  zf

theorem measures_fn (m : ModelsZF D) : Fn D (measures D) := by
  let g (i : Z) := (powers D (powers D i)).sep fun V =>
    Decides i (powers D i) V ∧ Meets i (traces D i) V
  have q : Fn D g := by
    have p := trace_fn m
    unfold g Decides Meets Opposite Hits
    generalize traces D = z at p ⊢
    zf
  have eq (i : Z) (a : i ∈ D) : g i = measures D i := by
    ext V
    unfold g
    rw [mem_sep]
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨k,p⟩ := mem_powers.mp b
      exact (Pullback.measure_table m a k).mpr ⟨fun _ x => p x,h⟩
    intro t
    have k := Pullback.measure_table m a (measures_iff.mp t).internal
    exact ⟨(mem_sep.mp t).1,(k.mp t).2⟩
  refine ⟨fun v h => measures_internal m (h ()),?_⟩
  exact q.graph.iff_of fun v hv => by simp only [Function.comp_apply,eq _ (hv (some ()))]

/-- Every witness for a lower order returns the same ordinal at a point.
Separation hence provides the uniform table without any simultaneous choice. -/
def label (D K i P : Z) :=
  ⋃₀ (K.sep fun j => ∃ r ∈ D, RealizesRank D K i r ∧ ev r P = j)

theorem label_eq (o : K.IsOrdinal) (a : P ∈ measures D i) (h : r ∈ D)
    (u : RealizesRank D K i r) : label D K i P = ev r P := by
  apply singleton_union (u.1.1 _ a)
  intro j _
  exact ⟨fun ⟨_,_,q,t⟩ => t.symm.trans (q.unique o u a),by rintro rfl; exact ⟨r,h,u,rfl⟩⟩

theorem table_fn (m : ModelsZF D) (k : K ∈ D) :
    Fn D (fun i => graphOn (measures D i) (label D K i)) := by
  have p := measures_fn m
  unfold label RealizesRank Injects Ketonen TA.test TA.At TA.Slice
  generalize measures D = g at p ⊢
  zf

theorem tables (m : ModelsZF D) (h : K ∈ D) (o : K.IsOrdinal) (s : SmallOrders D K) :
    ∃ R ∈ D, ∀ i ∈ K, Injects (measures D i) K (ev R i) := by
  let op (i : Z) := graphOn (measures D i) (label D K i)
  refine ⟨graphOn K op,graph_mem m h (table_fn m h),?_⟩
  intro i a
  obtain ⟨r,b,d⟩ := s.exists_rank a
  have read (x) (t : x ∈ measures D i) :
      ev (ev (graphOn K op) i) x = ev r x := by
    unfold op
    rw [ev_graph a,ev_graph t,label_eq o t b d]
  constructor
  · intro x t
    rw [read x t]
    exact d.1.1 _ t
  intro x hx y hy q
  rw [read _ hx,read _ hy] at q
  exact d.1.2 x hx y hy q

end
end VerificationMaster.Exclusion
