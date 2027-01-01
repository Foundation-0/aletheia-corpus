import HarnessLisp.Unmarked
import HarnessLisp.Flow

/-! The single-machine test. These definitions use only deterministic
    partial calls, plain binary data, and first-order recursive functions.
    No reference evaluator, instruction format, or translation is imported. -/
namespace HarnessLisp.DataModel
open DataFlow RichTree RichTree.X Unmarked

/-- Independent lossless numberings of values and snapshots.
    Only the initial snapshot has a prescribed number. -/
structure Format (M : System) where
  val : M.X → X
  obj : X → M.X
  put : M.S → X
  get : X → M.S
  obj_val : ∀ x, obj (val x) = x
  val_obj : ∀ z, val (obj z) = z
  get_put : ∀ s, get (put s) = s
  put_get : ∀ z, put (get z) = z
  empty : put M.start = nil

variable {M N : System}

def Format.run (a : Format M) : Run :=
  fun s p x y t => M.run (a.get s) (a.obj p) (a.obj x) (a.obj y) (a.get t)

end HarnessLisp.DataModel

namespace HarnessLisp.DataInternal
open DataFlow RichTree RichTree.X

/-- A recursive circuit describes the operational graph, on serialized
    calls. It need not do anything specific on malformed arguments. -/
def Computed (R : Run) :=
  ∃ b : Flow.C, ∀ s p x y t, R s p x y t ↔ Flow.Executes b p s x y t

/-- A single internal call binds a parameter to a program. Its own
    final snapshot is unconstrained. It need only run from the start. -/
def Binds (R : Run) :=
  ∃ q, ∀ p a, ∃ b u, R nil q (cell p a) b u ∧
    ∀ s x y t, R s b x y t ↔ R s p (cell a x) y t

end HarnessLisp.DataInternal

namespace HarnessLisp.UniversalHarness
open RichTree RichTree.X Unmarked DataInternal

/-- For every first-order transformation and every fixed parameter,
    some code realizes that transformation on every snapshot and input.
    This quantifier asks for no compiler and no uniform code selection. -/
def Covers (R : DataFlow.Run) :=
  ∀ (b : Flow.C) (a : X), ∃ p, ∀ s x y t, R s p x y t ↔ Flow.Executes b a s x y t

/-- A condition on one machine. The quantifiers over all programs
    and calls can require infinitely many observations. -/
def Complete (M : System) :=
  ∃ f : DataModel.Format M, Computed f.run ∧ Covers f.run ∧ Binds f.run

end HarnessLisp.UniversalHarness
