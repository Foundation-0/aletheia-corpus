import Comparison.Diagonal
import Comparison.Reflect

/-! The least point observation and the local direction of comparison.
This is the pointwise step, before passing to the filter of traces. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

variable {G : Z}

structure IndexedContext (D I Y M G d : Z) : Prop extends Context D I Y M where
  countable : M ∈ CountableIn D Y
  idx : Index (measures D I) G d
  code : d ∈ M
  bound : G ∈ M
  box : powers D (prod I (measures D I)) ∈ M

/-- Local geometric data. The game must produce B and b for
the given M. The capture assertion is quantified separately. -/
structure Realization (D I M V X B b : Z) : Prop where
  space : CaptureSpace D I X B
  countable : B ∈ CountableIn D X
  contains : M ∩ X ⊆ B
  seed : b ∈ B
  realizes : Realizes I M V b
  control : Controlled I M B b

def Captures (D I B : Z) :=
  ∀ a ∈ I, ∃ T ∈ B, T ⊆ powers D I ∧ Realizes I B T a

namespace IndexedContext
variable (c : IndexedContext D I Y M G d)
include c

theorem step (hu : U ∈ M) (hv : V ∈ M) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (dx : d ∈ X) (r : Realization D I M V X B b) (cap : Captures D I B)
    (p : Least I U (trace D I M) a) (lt : a ∈ b) :
    Ketonen D I U V := by
  obtain ⟨T,ht,sub,q⟩ := cap a p.1
  have h := r.space
  exact c.compare hu hv u v c.idx c.code c.bound c.box (c.realizes_min u p) r.realizes lt
    h.hull (h.hull.sub h.alg) r.contains r.seed (r.contains (mem_inter.mpr ⟨c.code,dx⟩))
    r.control ht (h.measure ht sub q) q

theorem least_point (hv : V ∈ M) (v : IsMeasure D I V)
    (dx : d ∈ X) (r : Realization D I M V X B b) (cap : Captures D I B) :
    Least I V (trace D I M) b := by
  obtain ⟨a,p⟩ := least_exists c.zf c.ord v (c.count c.countable)
  rcases (c.ord.mem p.1).subset_iff_eq_or_mem (c.ord.mem r.realizes.1)
    |>.mp (p.le c.ord r.realizes.1 r.realizes.hits) with eq|lt
  · exact eq ▸ p
  exact (no_loop c.zf c.ord v (c.old c.family) (c.step hv hv v v dx r cap p lt)).elim

theorem forward (hu : U ∈ M) (hv : V ∈ M) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (dx : d ∈ X) (r : Realization D I M V X B b) (cap : Captures D I B)
    (h : earlier I U V (trace D I M)) :
    Ketonen D I U V := by
  obtain ⟨x,_,q,y,lt,p⟩ := h
  have eq := q.unique c.ord (c.least_point hv v dx r cap)
  exact c.step hu hv u v dx r cap p (eq ▸ lt)

theorem dichotomy (hu : U ∈ M) (hv : V ∈ M) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (ne : U ≠ V) (dx : d ∈ X)
    (r : Realization D I M U X A a) (cap : Captures D I A)
    (q : Realization D I M V X B b) (cap' : Captures D I B) :
    Ketonen D I U V ∨ Ketonen D I V U := by
  have p := c.least_point hu u dx r cap
  have t' := c.least_point hv v dx q cap'
  rcases (c.ord.mem p.1).mem_trichotomous (c.ord.mem t'.1) with lt|eq|lt
  · exact .inl (c.step hu hv u v dx q cap' p lt)
  · exact (c.min_different u v hu hv ne p t' eq).elim
  · exact .inr (c.step hv hu v u dx r cap t' lt)

end IndexedContext

end
end UniversalDet.TA
