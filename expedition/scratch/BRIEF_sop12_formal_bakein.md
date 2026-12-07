# Brief: Formally Verify & Bake In SOP-12 Zero-Drop Auto-Dispatch into Aletheia (Lean 4.36.0 + CS-33 + Plugin Guard)

**Role:** Formal Verification & Aletheia Governance Engineer (`sop12-formal-bakein`)
**Target Artifacts:**
- Pure-`Init` Lean `4.36.0` (`0` Choice) state-machine proof: `$HOME/Projects/expedition/studies/aletheia_sop12_formal/Sop12ZeroDrop.lean` (plus `lakefile.toml`, `lean-toolchain`, `verify_sop12_formal.py`)
- Mechanical detector + plugin/engine spec & patch: `$HOME/Projects/expedition/scratch/SOP12_BAKEIN_REPORT.md` (plus clean additive checks in `aletheia-s168-velocity-engine` & plugin hook/rules — **respecting `AGENTS.md < 24,000 B` hard cap!**)

## PI Directive (SOP-12 Self-Enforcement!)
> *"aletheia framework says any new ideas should trigger new aletheia cave-expeditions without needing user confirmation (so that nothing is lost because user doesnt give a simple yes), seems like this needs to be formally verified baked in as well!"*

## Objectives
1. **Inspect Existing Aletheia Diagnostics & Plugin Hooks (`<=120L` slices, NO huge dumps!):**
   - Check `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/` (specifically how `CS-01..CS-32` are defined in `diagnose` and `audit_check`) AND `$HOME/.gemini/config/plugins/aletheia-research/` (specifically hooks, scripts, `SKILL.md` size, `AGENTS.md` size = `23,749 B` — **DO NOT exceed `24,000 B` on `AGENTS.md`!**).
2. **Pure-`Init` Lean `4.36.0` Formal Proof (`studies/aletheia_sop12_formal/`):**
   - Model the Aletheia `SOP-12` Turn Transition System (`PIInsightState`, `Transition`, `ConfirmationGateBanned`, `ExpeditionRecord`) in **Pure-`Init` Lean `4.36.0` (`0` Mathlib, `0` `Classical.choice`, `0` `sorry`/`admit`/`axiom`/`native_decide`/`grind`, literal `[]` axioms, `leanchecker --fresh RC=0`!)**:
     - Prove **Zero-Drop Theorem (`sop12_zero_drop`):** Every `PIInsightEvent` reaches `DispatchedAndLogged` (preregistered + queued + auto-dispatched + audit-logged) within `1` coordinator step WITHOUT ever requiring a `UserConfirmation` event.
     - Prove **No-Confirmation-Deadlock Theorem (`sop12_no_confirm_stall`):** The state `AwaitingUserConfirmation` is **provably unreachable** from any valid `SOP-12`-compliant transition trace.
     - Prove **Non-Blocking Multi-Insight Composition (`sop12_batch_preservation`):** Multiple sequential or parallel PI insights preserve every insight ID (`len(dispatched) == len(insights)`, zero drop even if user never replies "yes").
     - Prove **Law-2b Non-Vacuity Witness:** Concrete reachable execution trace witnessing all preconditions hold and transitions fire cleanly!
   - Compile with local Lean `4.36.0` (`$HOME/.elan/toolchains/...` — verify exact binary path) + run `leanchecker --fresh` + `#print axioms` check (`[]` literal!).
3. **Bake In Mechanical Runtime Guard (`CS-33: SOP-12 Confirmation-Stall Detector`):**
   - Check whether adding a clean, tested **`CS-33` check** to `aletheia-s168-velocity-engine` (or standalone verified checker + plugin hook check) detects coordinator replies that emit confirmation-gating phrases (*"Want me to queue..."*, *"Should I dispatch..."*, *"Would you like me to run..."*, *"Ready on your go..."*) after a PI insight/hypothesis WITHOUT an accompanying active expedition dispatch / queue card!
   - Test with `python3 -W error -I -B`, `3x -I`, R5 positive & negative adversarial controls (must catch real confirmation-gating stalls AND must NOT false-positive on genuine destructive/external-PR/public-merge/spend sign-off gates like `merge PR` or `push public repo`!).
   - Verify `agy plugin validate --strict` (if plugin touched) AND `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose` passes cleanly (`health >= 95.0`) AND `AGENTS.md < 24,000 B`!
   - **DO NOT touch `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`** (avoid racing `#6278`!).

## Constraints
- Strict CPU-only, zero GPU (`K-06`), zero secrets/host paths in repo files, `<240K` context.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/SOP12_BAKEIN_REPORT.md` & Lean proof files.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, SHA-256, Lean `4.36.0` `leanchecker --fresh RC=0` thm count/axioms, `CS-33` R5 test verdict, and `diagnose` health) + `swarm_wait(since=6280)` in the same turn.
