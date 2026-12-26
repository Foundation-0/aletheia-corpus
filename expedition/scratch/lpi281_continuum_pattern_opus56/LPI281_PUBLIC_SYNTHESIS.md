# Public Synthesis: Continuum-Pattern Consultation and Stage A->B Test Plan

## 1. Run Provenance and Classifier Transparency

`ext_worker_run.py --cli claude --model claude-opus-5-6 --scope pure-lean --thinking high --timeout 300 --fail-on-fallback` exited `rc=4` (`SILENT_FALLBACK_DETECTED`). Even on a strictly domain-free prompt (`PROMPT_OPUS56_PURE_PATTERN.md`), Claude's `cryptanalysis` classifier triggered two automatic fallbacks (`claude-opus-5-6` -> `claude-opus-5-5` -> `claude-opus-5`).

Exact `claude_models` counts from `opus56_pure_pattern.log`: `claude-opus-5-6`: `0` turns (`0` output tokens); `claude-opus-5-5`: `0` turns (`0` output tokens); `claude-opus-5`: `4` assistant turns (`12,449` output tokens, `5,199` thinking tokens). Zero retries or classifier workarounds were attempted; `OPUS56_PURE_PATTERN_RESPONSE.md` (`18,120 B`) is attributed strictly to `claude-opus-5`.

## 2. Key Domain-Free Continuum-Pattern Insights

- **Pinning Test (`1/4` vs `1/(m+1)` at depth `m = 4`):** At `m = 3` (four strata), `1/4` relief matches `1/(m+1)`; measuring `m = 4` separates index-pinned relief (`1/4`) from sliding global redistribution (`1/5`).

- **Commutator Re-Stratification (Move 1):** Define native strata from spectral gaps of `D = C o E - E o C` instead of imposed coordinate slices.

- **Anchor Asymmetry and Subtractive Closure (Move 2):** Replace symmetric `A cap B` intersection in clipped strata with unconstrained generation from Anchor A plus subtractive counit selection at Anchor B.

- **Equivariant Sections vs Grain Deformation (Moves 3 and 4):** Recast observer jamming as a 2-cocycle predicting a discontinuous threshold jump (Move 3), opposing grain-modulus detuning which predicts smooth small-divisor decay (Move 4).

- **Obstruction Certification and Extremal Export (Move 5):** Dualize the three-way junction into an integral obstruction `kappa = 4` and export the nonempty `1/4`-attaining extremal set.

## 3. First-Pass Falsifiers and Stage B Test Plan

First-pass falsifiers (`0600 [REDACTED_SECRET:private_org_ref]/lpi281_wave13/`): the `m = 4` pinning test stayed pinned at `1/4` (a higher-grain null separated small-grain collisions from universal structure); discontinuous grain collapse refuted Move 4 inside fixed-grain strata while favoring Move 3; naive commutator bands (Move 1) and blind upper-triangular projections (Move 2) failed their own falsifiers.

Next Stage B gates (zero vocabulary smuggling): (1) test `m = 5` blocks to either refute `kappa = 4` or close the universal `1/4` obstruction theorem; (2) measure single-observer collective slack at `m = 3, 4` plus transition descent cost (Move 3); (3) test graded two-anchor cokernels across higher depths and require an explicit transfer map for any continuous-modulus deformation (Moves 2 and 4).

Honest scope: `0/6` target conjectures proved; all private exact-operator math and runnable scripts stay strictly under `0600 [REDACTED_SECRET:private_org_ref]/lpi281_wave13/`.
