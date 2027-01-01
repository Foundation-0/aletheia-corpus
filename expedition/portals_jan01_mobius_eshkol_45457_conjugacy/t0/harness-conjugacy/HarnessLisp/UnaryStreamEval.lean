import HarnessLisp.UnaryStream
import HarnessLisp.UnaryProtocolEval
import HarnessLisp.PartialLoop

/-! Evaluate a stream uniformly in a parameter for the unary graph.
    The scan consumes one input position per step. The output counter
    advances once per nonstationary self-application. -/
namespace HarnessLisp.Unary.Stream
open DataFlow RichTree RichTree.X TreeOrder Protocol

variable {U : X → Graph}

/-- Carry (description, (stream node, remaining position)) between applications. -/
private def scan (U : X → Graph) (i y : X) : Prop :=
  ∃ k m, Split (U (l i)) (l (r i)) k m ∧
    if r (r i) = nil then ∃ w, U (l i) k k w ∧ cell nil w = y
    else cell (cell nil nil) (cell (l i) (cell m (prev (r (r i))))) = y

private theorem scan_program (u : FamilyEffective U) : Program (scan U) := by
  have part := Program.comp (.total (.pair .fst (.comp .snd .fst))) (split_program u)
  have read := Total.pair (.comp .fst .fst) (.pair (.comp .snd .fst) (.comp .snd .fst))
  have finish := Program.comp (.comp (.total read) (apply_program u))
    (.total (.pair (.lit nil) .copy))
  have index := (Total.fst.comp .snd).comp .snd
  have advance := Total.pair (.lit (cell nil nil))
    (.pair (.comp .fst .fst) (.pair (.comp .snd .snd) (.comp index previous)))
  have work := Program.comp (.pair (.total .copy) part) (.branch index finish (.total advance))
  refine Eq.mp (congrArg Program ?_) work
  funext i y
  apply propext
  simp only [scan, l, r, exists_eq_left']
  constructor
  · rintro ⟨_, ⟨_, _, rfl, ⟨k, m, h, rfl⟩, rfl⟩, hit⟩
    exact ⟨k, m, h, hit⟩
  · rintro ⟨k, m, h, hit⟩
    exact ⟨cell i (cell k m), ⟨_, _, rfl, ⟨k, m, h, rfl⟩, rfl⟩, hit⟩

private theorem scan_iff (d z s w : X) :
    Iterate (scan U) (cell d (cell z s)) w ↔ At (U d) z s w := by
  constructor
  · intro h
    generalize eq : cell d (cell z s) = start at h
    induction h generalizing z s with
    | done hit =>
      subst_vars
      obtain ⟨k, m, split, step⟩ := hit
      simp only [l, r] at step
      split at step
      · subst_vars
        obtain ⟨_, ok, same⟩ := step
        cases same
        exact .zero split ok
      · cases step
    | more hit _ ih =>
      subst_vars
      obtain ⟨k, m, split, step⟩ := hit
      simp only [l, r] at step
      split at step
      · obtain ⟨_, _, e⟩ := step
        cases e
      · rename_i ne
        cases step
        have rest := ih m (prev s) rfl
        exact next_prev s ne ▸ At.step split rest
  · intro h
    induction h with
    | zero split hit => exact .done ⟨_, _, split, ⟨_, hit, rfl⟩⟩
    | @step z k m s w split _ ih =>
      have ne : next s ≠ nil := by
        obtain ⟨_, _, e⟩ := next_cell s
        rw [e]
        exact X.noConfusion
      refine .more (a := nil) (b := nil) ⟨k, m, split, ?_⟩ ih
      simp only [l, r, ne, if_false, prev_next]

/-- Carry (description, (current code, counter)) until self-application stabilizes. -/
private def tally (U : X → Graph) (i y : X) : Prop :=
  ∃ b, U (l i) (l (r i)) (l (r i)) b ∧
    (if b = l (r i) then cell nil (r (r i))
     else cell (cell nil nil) (cell (l i) (cell b (next (r (r i)))))) = y

private theorem tally_program (u : FamilyEffective U) : Program (tally U) := by
  have q := Total.snd.comp .fst
  have self := Program.comp (.total (.pair .fst (.pair q q))) (apply_program u)
  have n := (Total.fst.comp .snd).comp .snd
  have test := Total.test .snd (.comp .fst q) (.pair (.lit nil) n)
    (.pair (.lit (cell nil nil)) (.pair (.comp .fst .fst) (.pair .snd (.comp n step))))
  have work := Program.comp (.pair (.total .copy) self) (.total test)
  refine Eq.mp (congrArg Program ?_) work
  funext i y
  apply propext
  simp only [tally, l, r, exists_eq_left']
  constructor
  · rintro ⟨_, ⟨_, b, rfl, h, rfl⟩, hit⟩
    exact ⟨b, h, hit⟩
  · rintro ⟨b, h, hit⟩
    exact ⟨cell i b, ⟨_, _, rfl, h, rfl⟩, hit⟩

private theorem tally_sound {d q t : X} {i : Nat}
    (h : Iterate (tally U) (cell d (cell q (enum i))) t) :
    ∃ n, Count (U d) q (enum n) ∧ enum (i+n) = t := by
  generalize eq : cell d (cell q (enum i)) = start at h
  induction h generalizing q i with
  | done hit =>
    subst_vars
    obtain ⟨b, e, step⟩ := hit
    simp only [l, r] at step
    split at step
    · subst_vars
      cases step
      exact ⟨0, .zero e, rfl⟩
    · cases step
  | more hit _ ih =>
    subst_vars
    obtain ⟨b, e, step⟩ := hit
    simp only [l, r] at step
    split at step
    · cases step
    · rename_i ne
      cases step
      obtain ⟨n, count, eq⟩ := ih (q := b) (i := i+1) rfl
      exact ⟨n+1, .step e ne count, by rwa [show i + (n+1) = i+1+n by omega]⟩

private theorem tally_complete {d q t : X} (h : Count (U d) q t) :
    ∃ n, t = enum n ∧ ∀ i, Iterate (tally U) (cell d (cell q (enum i))) (enum (i+n)) := by
  induction h with
  | zero hit =>
    refine ⟨0, rfl, fun _ => .done ⟨_, hit, ?_⟩⟩
    simp only [l, r, if_true, Nat.add_zero]
  | @step q b t hit ne _ ih =>
    obtain ⟨n, rfl, ready⟩ := ih
    refine ⟨n+1, rfl, fun i => ?_⟩
    rw [show i + (n+1) = i+1+n by omega]
    refine .more (a := nil) (b := nil) ⟨b, hit, ?_⟩ (ready (i+1))
    simp only [l, r, ne, if_false, enum_succ]

private theorem tally_iff (d q t : X) :
    Iterate (tally U) (cell d (cell q nil)) t ↔ Count (U d) q t := by
  constructor
  · intro h
    obtain ⟨n, count, e⟩ := tally_sound (i := 0) h
    rw [Nat.zero_add] at e
    exact e ▸ count
  · intro h
    obtain ⟨n, rfl, ready⟩ := tally_complete h
    simpa only [Nat.zero_add] using ready 0

/-- Preserve the graph parameter through the scan and output count. -/
theorem family_effective (u : FamilyEffective U) :
    ∃ F, Program F ∧ ∀ d s p x y t,
      run (U d) s p x y t ↔ F (cell d (cell p (cell s x))) (cell y t) := by
  have call := Param.comp (.total (.pair .fst (.comp .snd .snd))) (apply_program u)
  have start := Param.pair call (.total (.comp .snd .fst))
  have walk := Param.comp start (show Param (fun d i w => Iterate (scan U) (cell d i) w) from by
    have work := Program.comp (.total (.pair .fst .snd)) (scan_program u).iterate
    simpa only [Param, exists_eq_left'] using work)
  have count : Param (fun d q t => Count (U d) (r q) t) := by
    have prep := Total.pair .fst (.pair (.comp .snd .snd) (.lit nil))
    have work := Program.comp (.total prep) (tally_program u).iterate
    simpa only [Param, exists_eq_left', tally_iff] using work
  have result := Param.comp (split_program u) (.pair (.total .fst) count)
  have work := Param.comp walk result
  unfold Param at work
  refine ⟨_, work, fun d s p x y t => ?_⟩
  simp only [run, l, r, exists_eq_left']
  constructor
  · rintro ⟨z, w, q, hit, atPos, pair, length⟩
    exact ⟨w, ⟨cell z s, ⟨z, s, hit, rfl, rfl⟩, (scan_iff ..).mpr atPos⟩,
      cell y q, ⟨y, q, pair, rfl⟩, y, t, rfl, length, rfl⟩
  · rintro ⟨w, ⟨_, ⟨z, _, hit, rfl, rfl⟩, atPos⟩, _, ⟨a, q, pair, rfl⟩,
      _, _, rfl, length, eq⟩
    cases eq
    exact ⟨z, w, q, hit, (scan_iff ..).mp atPos, pair, length⟩

end HarnessLisp.Unary.Stream
