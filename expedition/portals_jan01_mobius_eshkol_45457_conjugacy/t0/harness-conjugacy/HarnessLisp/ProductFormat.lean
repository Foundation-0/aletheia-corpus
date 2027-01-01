import HarnessLisp.Product
import HarnessLisp.DataCircuit
import HarnessLisp.TreeOrder

/-! A lossless effective presentation of the synchronous product. Each
    code describes two values, and the initial pair has code nil. -/
namespace HarnessLisp.Product
open RichTree RichTree.X TreeOrder DataFlow FlowEval

private def encode (p : X × X) := prev (cell p.1 p.2)
private def decodePair (x : X) := (l (next x), r (next x))

private theorem unpack (p : X × X) : decodePair (encode p) = p := by
  unfold decodePair encode
  rw [next_prev _ (by intro h; cases h)]
  rfl

private theorem repack (x : X) : encode (decodePair x) = x := by
  obtain ⟨a, b, e⟩ := next_cell x
  unfold encode decodePair
  rw [e]
  change prev (cell a b) = x
  rw [← e, prev_next]

private def format : DataModel.Format D where
  val := encode
  obj := decodePair
  put := encode
  get := decodePair
  obj_val := unpack
  val_obj := repack
  get_put := unpack
  put_get := repack
  empty := rfl

private theorem coordinate {f : X → X} (h : Total f) :
    Program (fun z y => Flow.Step evaluator evaluator
      (cell (f (l z)) (cell (f (l (r z))) (f (r (r z))))) y) := by
  have prep := Total.pair (.comp .fst h)
    (.pair (.comp (.comp .snd .fst) h) (.comp (.comp .snd .snd) h))
  have both := Program.comp (.total prep) (.base evaluator)
  simpa only [exists_eq_left'] using both

private theorem result {p s x z : X}
    (h : Flow.Step evaluator evaluator (cell p (cell s x)) z) :
    ∃ y t, z = cell y t ∧ T.run s p x y t := by
  obtain ⟨_, _, _, y, t, e, f, hit⟩ := (exact_step ..).mp h
  cases e
  exact ⟨y, t, f, hit⟩

/-- Project each input coordinate, evaluate both requests, then
    pair the two return values and the two new snapshots separately. -/
theorem computed : ∃ a : DataModel.Format D, DataInternal.Computed a.run := by
  have left := coordinate (step.comp .fst)
  have right := coordinate (step.comp .snd)
  have join := Total.pair
    (.comp (.pair (.comp .fst .fst) (.comp .snd .fst)) previous)
    (.comp (.pair (.comp .fst .snd) (.comp .snd .snd)) previous)
  refine ⟨format, DataInternal.computed_of_effective
    ⟨_, .comp (.pair left right) (.total join), ?_⟩⟩
  intro s p x y t
  constructor
  · rintro ⟨a, b⟩
    refine ⟨_, ⟨_, _, (exact_run ..).mpr a, (exact_run ..).mpr b, rfl⟩, ?_⟩
    change cell (encode (decodePair y)) (encode (decodePair t)) = cell y t
    rw [repack, repack]
  · rintro ⟨_, ⟨_, _, a, b, rfl⟩, e⟩
    obtain ⟨y₁, t₁, rfl, h₁⟩ := result a
    obtain ⟨y₂, t₂, rfl, h₂⟩ := result b
    change cell (encode (y₁, y₂)) (encode (t₁, t₂)) = cell y t at e
    cases e
    unfold DataModel.Format.run format
    simp only [unpack]
    exact ⟨h₁, h₂⟩

end HarnessLisp.Product
