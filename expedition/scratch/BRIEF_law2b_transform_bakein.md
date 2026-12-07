# Brief: SOP-12 Auto-Dispatched Governance Bake-In — Law 2b Transformational-Rescue Gate (Lean 4.36.0 + CS-34)

**Role:** Formal Verification & Aletheia Methodology Engineer (`law2b-transform-bakein`)
**Target Artifacts:**
- Pure-`Init` Lean `4.36.0` (`0` Choice) proof: `$HOME/Projects/expedition/studies/aletheia_law2b_formal/Law2bTransformRescue.lean` (+ `lakefile.toml`, `lean-toolchain`, `verify_law2b_formal.py`)
- Engine `CS-34` checker & report: `$HOME/Projects/expedition/scratch/LAW2B_BAKEIN_REPORT.md` + additive `aletheia/law2b_rescue_guard.py` in `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/`

## PI Directive (SOP-12 Auto-Dispatched — Hardcode Into Aletheia!)
> *"what seemed initially promising fell flat. this happened before in the early days of the initial cave-expedition. i then noted that some pattern fits may be a matter of applying some transformation, upon which we unlocked many insights. do not give up on pursuits because something is just slightly off. this needs to be hardcoded into aletheia. furthermore, some of the biological systems that arent panning out are extremely complex mechanisms that are being oversimplified into clean structures for calculations' sake..."*

## Objectives
1. **Inspect how `sop12-formal-bakein` built `studies/aletheia_sop12_formal/` and `aletheia/sop12_guard.py` (`<=100L` slices)** so `CS-34` matches exact codebase conventions and ZERO existing tests break (`run_all.py`, `agy plugin validate --strict`, **`AGENTS.md` strictly `<24,000 B` — currently `23,859 B`, ONLY `141 B` headroom, so prefer editing `SKILL.md` / engine / `aletheia/law2b_rescue_guard.py` / `diagnose` rather than bloating `AGENTS.md`!**).
2. **Pure-`Init` Lean `4.36.0` (`0` Choice, literal `[]` axioms, `leanchecker --fresh RC=0`) — `Law2bTransformRescue.lean`:**
   - Formalize the **Law 2b Anti-Premature-Abandonment State Machine**:
     - States: `ActivePursuit`, `InitialMiss(signal, failure_mode)`, `TransformRescueAttempted(transform_kind)` (where `TransformKind` covers: `CoordinateOrGaugeSplit`, `HigherOrderDerivative` e.g. `vel -> accel -> jerk`, `ScaleOrKrylovThreshold`, `MultiPartCoupling` anti-oversimplification, `DualOrPreconditioner`), `ObstructionProved(obstruction_cert)`, `RescuedPass`, `ClosedFalsifiedHonest`.
     - **Theorem 1 (`no_premature_close`):** `ClosedFalsifiedHonest` is **unreachable directly from `InitialMiss` when `signal == PromisingOrPartial`** without passing through EITHER `TransformRescueAttempted` OR `ObstructionProved`!
     - **Theorem 2 (`transform_unlock_preserves_honesty`):** If a `TransformRescueAttempted` still fails under matched controls, `ClosedFalsifiedHonest` IS cleanly reachable (prevents infinite sunk-cost loops — keeps Law 3/4 honesty intact!).
     - **Theorem 3 (`oversimplification_guard`):** Closing a multi-part biological/physical system purely from a `1`-DOF isolated ablation requires flagging `SimplifiedModelScope` (cannot claim full-system impossibility without a hard obstruction proof!).
     - **Theorem 4 (Law-2b Non-Vacuity Witnesses):** Concrete reachable traces witnessing BOTH a successful transform rescue (e.g., `InitialMiss -> HigherOrderDerivative -> RescuedPass`) AND an honest obstruction close (`InitialMiss -> ObstructionProved -> ClosedFalsifiedHonest`).
   - Verify with local Lean `4.36.0` + `leanchecker --fresh RC=0` + literal `[]` axioms + `verify_law2b_formal.py` (`3x -I` bit-identical + R5 controls)!
3. **Bake Mechanical `CS-34` Check into `aletheia-s168-velocity-engine`:**
   - Add `aletheia/law2b_rescue_guard.py` + CLI `aletheia law2b-check` + optional `diagnose --check-law2b`:
     - Scans study verdicts / reports / `AUDIT_LOG` snippets for premature `FALSIFIED` closures of near-miss / partial-regime hypotheses that show strong internal signal (`e.g. wins 1 regime or partial metric`) WITHOUT documenting at least one **Transformational Rescue Attempt** (gauge/subgroup split, higher-derivative/jerk, threshold/scale, multi-part coupling) OR an **Explicit Mathematical Obstruction**.
     - Includes clean R5 positive (premature abandon caught!) & negative (honest obstruction-backed or post-rescue `FALSIFIED` passes clear!) tests + `100%` `--guards` mutate + `run_all.py` full pass (`-I -B -W error`)!
   - Update `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` (if headroom allows cleanly under `<24,000 B`) with a crisp 3-line `Law 2b / CS-34 Transform-Before-Close` rule (DO NOT push `AGENTS.md` over `24,000 B`!), and verify `agy plugin validate --strict PASS` + `diagnose` health `>= 95.0`!

## Constraints
- Strict CPU-only, zero GPU (`K-06`), **DO NOT touch `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`**.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/LAW2B_BAKEIN_REPORT.md` & `Law2bTransformRescue.lean`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, SHA-256, Lean thm count + literal `[]` + `leanchecker --fresh RC=0`, `CS-34` mutate/R5/run_all status, and `AGENTS.md`/`SKILL.md` byte counts) + `swarm_wait(since=6292)` in the same turn.
