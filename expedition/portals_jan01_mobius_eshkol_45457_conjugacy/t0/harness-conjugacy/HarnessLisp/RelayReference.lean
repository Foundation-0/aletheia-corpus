import HarnessLisp.Relay
import HarnessLisp.UniversalIso

namespace HarnessLisp.Relay
open Unmarked DataFlow RichTree RichTree.X

/-- The reference can send the entire configuration through one
    readable value. The receiver ignores the intervening snapshot. -/
theorem reference : Reads T id ∧ Routes T id 1 := by
  constructor
  · refine ⟨fun z => ⟨z, rfl⟩, fun b => ⟨FlowCompile.compile b, fun s x z => ?_⟩⟩
    constructor
    · exact fun h => ⟨z, s, (FlowCompile.exact_run ..).mpr ⟨h, rfl⟩, rfl⟩
    · rintro ⟨_, t, call, rfl⟩
      exact ((FlowCompile.exact_run ..).mp call).1
  · have full := DataInternal.full UniversalIso.acceptable_T.2
    obtain ⟨p, put⟩ := full _ (.total (.pair .copy (.lit nil)))
    obtain ⟨q, get⟩ := full _ (.total (.pair (.comp .snd .snd) (.comp .snd .fst)))
    refine ⟨fun _ => p, fun _ => q, fun s x =>
      ⟨0, cell s x, nil, (put ..).mpr rfl, ?_⟩⟩
    intro u z eq
    change z = cell s x at eq
    rw [eq]
    exact (get ..).mpr rfl

end HarnessLisp.Relay
