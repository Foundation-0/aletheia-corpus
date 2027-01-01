import HarnessLisp.FlowCertificate
import HarnessLisp.FlowEval

/-! Two total enumerations of requests. One visits all requests,
    including divergent ones. The other accepts a candidate only
    when its accompanying finite computation certificate checks. -/
namespace HarnessLisp.Width
open DataFlow RichTree RichTree.X

def triple (s p x : X) := cell x (cell p s)

structure Requests where
  raw : X → X
  good : X → X
  raw_total : Total raw
  good_total : Total good
  expose : ∀ s p x, ∃ n, raw n = triple s p x
  safe : ∀ n, ∃ s p x y t, good n = triple s p x ∧ T.run s p x y t
  cover : ∀ s p x y t, T.run s p x y t → ∃ n, good n = triple s p x

/-- The enumeration uses a known terminating call whenever a candidate
    fails verification. Each actual success has some accepting witness. -/
theorem requests : Nonempty Requests := by
  obtain ⟨test, checked, law⟩ := Flow.certificate FlowEval.evaluator
  have raw := Total.pair .fst (.pair (.comp .snd .fst) (.comp .snd .snd))
  -- Read a candidate as (w, (input, output)), even on malformed trees.
  have check := raw.comp checked
  have input := Total.snd.comp .fst
  -- The evaluator input (p, (s, x)) becomes (x, (p, s)).
  have unpack := Total.pair (.comp .snd .snd) (.pair .fst (.comp .snd .fst))
  have good := Total.test check (.lit nil) (input.comp unpack) (.lit (triple nil nil nil))
  refine ⟨⟨_, _, raw, good, fun s p x => ⟨triple s p x, rfl⟩, ?_, ?_⟩⟩
  · intro n
    split
    · rename_i hit
      have ok := (law _ _).mpr ⟨_, hit⟩
      obtain ⟨p, s, x, y, t, e, _, run⟩ := (FlowEval.exact_step ..).mp ok
      exact ⟨s, p, x, y, t, by rw [e]; rfl, run⟩
    · exact ⟨nil, nil, nil, cell nil nil, nil, rfl, Use.cons⟩
  · intro s p x y t hit
    obtain ⟨w, ok⟩ := (law _ _).mp ((FlowEval.exact_run p s x y t).mpr hit)
    refine ⟨cell w (cell (cell p (cell s x)) (cell y t)), ?_⟩
    simp only [l, r, ok, if_true, triple]

end HarnessLisp.Width
