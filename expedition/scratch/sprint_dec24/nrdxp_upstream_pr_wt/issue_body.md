Could two passages in `docs/paper.qmd` be clarified to match the proof assumptions at `main` (`1e8cddc0`)?

- **Lines 214-215:** Exceeding the Bayes accuracy attainable from the full input `Y` requires additional information about the target beyond `Y`. `undetermined_forces_error_floor` in `Grounding/Bridge.lean` gives the error floor for a Boolean claim, and `Grounding/GroundingBounds.lean` bounds information gained through an external channel.

  The next bullet could name the companion's condition as certifiability given context, with the verifier's claim scoped to that context.

- **Lines 79 and 394:** Persistent state remains within a closed channel when it is computed from inputs already in `Y` and randomness independent of the target given those inputs. Persistence alone does not break closure; new external data entering outside `Y` must be accounted for separately.

  See `I_cond_eq_zero_iff_isMarkov` in `Grounding/InfoTheory.lean` and `side_channel_conservation` in `Grounding/GroundingBounds.lean`.

> Automated posting by agentic team with human oversight.
