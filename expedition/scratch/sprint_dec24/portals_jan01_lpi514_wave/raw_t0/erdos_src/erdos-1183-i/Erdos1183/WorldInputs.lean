import Erdos1183.WorldSupply
import Erdos1183.TreeStation
/-! At every ambient length we use the same state on the entire
padded interval. Local cutoff conditions transport by equality of
the design index and schedule origin. -/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open scoped Classical
noncomputable section

variable {H B τ C L N U i n t : ℕ} {v : Kit H} {F : Profile B} {A : Setup F}

namespace Supply
variable (s : Supply H τ C N U)

abbrev word (s : Supply H τ C N U) (a : s.z.sample) : ℕ → Bool :=
  (s.z.read a).output s.P (s.P.day s.t)

theorem original (N : ℕ) : range (N+1) ⊆ supportAt N :=
  range_mono (Nat.succ_le_succ (Nat.le_add_right ..))

theorem transfer {Q : (h : ℕ) → Kit h → ℕ → Prop} (h : Q H v τ) :
    Q s.P.H s.P.kit s.P.B := by
  have same (h' : ℕ) (w : Kit h') (hh : h' = H) : Q h' w τ := by
    subst h'
    exact h
  rw [s.offset]
  exact same _ _ s.origin

theorem inputs (hv : ∀ n ≥ L, Scan.WordRoom v τ A n) (hc : 65 ≤ C) :
    Scan.WordInputs s.P.kit s.P.top s.P.B N L A s.z.law s.word := by
  have hh := (border_mono (Nat.le_add_right _ 3)).trans s.high
  refine Scan.word_inputs s.z s.ready hc s.zero (original N) hh s.tree ?_ rfl
  exact s.transfer (Q := fun _ w j => ∀ n ≥ L, Scan.WordRoom w j A n) hv

theorem samples (hv : ∀ n ≥ L, Scan.WordRoom v τ A n) (hc : 65 ≤ C) :
    Setup.Samples A s.P.kit s.P.top s.P.B N L (fun n => 2^A.lower n) s.z.law s.word := by
  have h := s.inputs hv hc
  exact ⟨s.top,s.roof,h.tail,h.squares,h.panels,h.rectangles,h.many⟩

theorem cutoff {C₀ : ℕ} (h : Setup.Cutoff A v τ C₀ L (fun n => 2^A.lower n)) :
    Setup.Cutoff A s.P.kit s.P.B C₀ L (fun n => 2^A.lower n) :=
  s.transfer (Q := fun _ w j => Setup.Cutoff A w j C₀ L (fun n => 2^A.lower n)) h

end Supply
end
end Erdos1183.World
