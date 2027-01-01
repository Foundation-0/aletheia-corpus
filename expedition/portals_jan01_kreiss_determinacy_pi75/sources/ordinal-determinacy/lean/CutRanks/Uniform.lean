import CutRanks.Below
import Coding.Regular

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

open Exclusion

theorem Chart.labels (d : Chart D i J r) (s : J ⊆ T) :
    RealizesRank D T i r := by
  refine ⟨⟨fun _ a => s (value d.1.fn a),?_⟩,
    fun _ a _ b => d.2.1 _ (d.1.ord.mem_trans b (value d.1.fn a)),
    fun _ a _ b => d.2.2 _ _ (measures_iff.mp a) (measures_iff.mp b)⟩
  intro P a Q b e
  have w := entry d.1.fn a
  rw [e] at w
  exact d.1.inj w (entry d.1.fn b)

def heights (D T i : Z) := T.sep fun j => ∃ P ∈ measures D i, Exclusion.label D T i P = j

theorem heights_fn (m : ModelsZF D) (t : T ∈ D) : Fn D (heights D T) := by
  have p := measures_fn m
  unfold heights label RealizesRank Injects Ketonen TA.test TA.At TA.Slice
  generalize measures D = g at p ⊢
  zf

theorem heights_eq (o : T.IsOrdinal) (s : J ⊆ T)
    (h : r ∈ D) (d : Chart D i J r) : heights D T i = J := by
  ext x
  rw [heights,mem_sep]
  constructor
  · rintro ⟨_,P,a,rfl⟩
    rw [label_eq o a h (d.labels s)]
    exact value d.1.fn a
  intro a
  obtain ⟨P,b,rfl⟩ := d.2.1 x a
  exact ⟨s (value d.1.fn b),_,b,label_eq o b h (d.labels s)⟩

def LowerCharts (D K B : Z) :=
  ∀ i ∈ K, ∃ J ⊆ B, ∃ r ∈ D, Chart D i J r

/-- A single bound works below all of K, with no sequence of cut
strategies or arbitrary rank witnesses as input. -/
theorem uniform (m : ModelsZF D) (dc : DC D) (t : Theta D T) (c : Coding.Covers D)
    (k : K ∈ T) (d : Trichotomy D K) (g : Games D K) :
    ∃ B ∈ T, LowerCharts D K B := by
  have a := m.trans _ t.1 k
  have q := below m dc t a (t.2.1.mem k) d g
  let G := graphOn K (heights D T)
  have h : G ∈ D := graph_mem m a (heights_fn m t.1)
  have f : IsFunc K T G := by
    apply graph_fn
    intro i e
    obtain ⟨J,j,r,b,u⟩ := q _ e
    rwa [heights_eq t.2.1 (t.2.1.subset_of_mem j) b u]
  obtain ⟨B,l,w⟩ := Coding.bounded m t c k h f
  refine ⟨_,l,?_⟩
  intro i e
  obtain ⟨J,j,r,b,u⟩ := q _ e
  have y := w _ e
  unfold G at y
  rw [ev_graph e,heights_eq t.2.1 (t.2.1.subset_of_mem j) b u] at y
  exact ⟨_,y,_,b,u⟩

theorem uniform_lr (w : ModelsZFC W) (lr : IsLR W D) (t : Theta D T)
    (k : K ∈ T) (d : Trichotomy D K) (g : Games D K) :
    ∃ B ∈ T, LowerCharts D K B :=
  uniform lr.1.1 (ComparisonStep.dependent w lr (Support.covers lr)) t (Support.covers lr) k d g

theorem table (m : ModelsZF D) (a : K ∈ D) (b : B ∈ D) (o : B.IsOrdinal)
    (s : LowerCharts D K B) :
    ∃ R ∈ D, ∀ i ∈ K, Injects (measures D i) B (ev R i) := by
  let op (i : Z) := graphOn (measures D i) (Exclusion.label D B i)
  refine ⟨graphOn K op,graph_mem m a (table_fn m b),?_⟩
  intro i h
  obtain ⟨J,u,r,v,d⟩ := s _ h
  have read (x) (t : x ∈ measures D i) :
      ev (ev (graphOn K op) i) x = ev r x := by
    unfold op
    rw [ev_graph h,ev_graph t,label_eq o t v (d.labels u)]
  constructor
  · intro x t
    rw [read x t]
    exact u (value d.1.fn t)
  intro x hx y hy q
  rw [read _ hx,read _ hy] at q
  exact (d.labels u).1.2 x hx y hy q

end
end VerificationMaster.CutRanks
