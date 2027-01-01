import HarnessLisp.UnaryTheorem30
import HarnessLisp.UnaryStreamEval
import HarnessLisp.UnaryStreamRows
import HarnessLisp.UnaryProtocolIso

/-! Reduce snapshot-fixing conjugacy to the bare unary theorem. Each
    machine is presented separately. Any simultaneous unary witness
    for the resulting two evaluators works without postprocessing. -/
namespace HarnessLisp.Unary.Stream
open DataFlow RichTree RichTree.X Protocol

variable {R S : Run} {U V : Graph}

/-- One unary evaluator presents every row of the original graph. -/
theorem presentation (r : DataCriterion.Acceptable R) :
    ∃ U, Godel U ∧ run U = R :=
  Reserve.represent r family_effective (emits r.1)

private theorem send_at (h : Renaming U V) {z s w : X} (e : At U z s w) :
    At V (h.code z) s (h.code w) := by
  induction e with
  | zero split hit => exact .zero (send_split h split) ((h.calls ..).mp hit)
  | step split _ ih => exact .step (send_split h split) ih

private theorem send_count (h : Renaming U V) {q t : X} (e : Count U q t) :
    Count V (h.code q) t := by
  induction e with
  | zero hit => exact .zero ((h.calls ..).mp hit)
  | step hit ne _ ih =>
    refine .step ((h.calls ..).mp hit) (fun eq => ne ?_) ih
    simpa only [h.left] using congrArg h.undo eq

private theorem transport (h : Renaming U V) {s p x y t : X} (e : run U s p x y t) :
    run V s (h.code p) (h.code x) (h.code y) t := by
  obtain ⟨_, _, _, hit, pos, split, count⟩ := e
  exact ⟨_, _, _, (h.calls ..).mp hit, send_at h pos, send_split h split, send_count h count⟩

/-- Only the value positions are renamed. The two snapshot positions
    use the same tree on both sides. -/
theorem lift_calls (h : Renaming U V) (s p x y t : X) :
    run U s p x y t ↔ run V s (h.code p) (h.code x) (h.code y) t := by
  refine ⟨transport h, fun e => ?_⟩
  simpa only [inverse, h.left] using transport (inverse h) e

/-- No extra properties of the witness or access to its proof are used. -/
def lift (h : Renaming U V) : DataIso.Match (run U) (run V) :=
  ⟨h.code, h.undo, h.encode, h.decode, h.left, h.right, lift_calls h⟩

/-- This is the only appeal to the unary existence principle. -/
theorem reduction (vs : Theorem30) (r : DataCriterion.Acceptable R)
    (q : DataCriterion.Acceptable S) : Nonempty (DataIso.Match R S) := by
  obtain ⟨U, u, rfl⟩ := presentation r
  obtain ⟨V, v, rfl⟩ := presentation q
  obtain ⟨h⟩ := vs.witness u v
  exact ⟨lift h⟩

end HarnessLisp.Unary.Stream
