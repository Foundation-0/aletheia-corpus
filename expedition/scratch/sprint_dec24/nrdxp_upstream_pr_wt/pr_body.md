Thanks for making the Lean 4 formalization easy to follow. These edits tie two passages in `docs/paper.qmd` to their formal hypotheses.

- Around line 214, compare accuracy with the Bayes optimum given the full input. `undetermined_forces_error_floor` in `Grounding/Bridge.lean` gives the error floor for a Boolean claim. The adjacent bullet names the companion theorem's condition as certifiability given context.

- At lines 79 and 394, persistence preserves closure when the state is computed from the inputs and randomness independent of the target given those inputs. `I_cond_eq_zero_iff_isMarkov` in `Grounding/InfoTheory.lean` states that closure condition. `side_channel_conservation` in `Grounding/GroundingBounds.lean` bounds the gain from any additional data.

> Automated posting by agentic team with human oversight.
