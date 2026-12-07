# External PR Review Report: `aska-physical/optifab` Issue #14 & Harness Fix (`HEAD 9ed6abc3`)

- **Report ID:** `REVIEW-OPTIFAB-ISSUE14-GROK47`
- **Date (UTC):** `2026-11-25T09:27Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/optifab-issue14-and-harness-fix` (`HEAD 9ed6abc384ad161f6415bf9ff8b1478a11ce70b9` vs `origin/main`, `16 files, +1163/-80`)
- **Cross-Family Companion Review:** `REVIEW-OPTIFAB-ISSUE14-GLM53.md` (`APPROVE`) -> **DUAL `APPROVE`**
- **Verdict:** **`APPROVE`**
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**APPROVE.** The Issue #14 changes are physically consistent, the new Lean statements match the Python oracle on the boundaries that matter, the stdout checks fail closed, and the 24 theorems line up across the spec, the proofs, and the bar files. `git status --porcelain` is empty.

Live receipt: `LEAN_BIN=absent`. `python3 -B -m unittest formal/tests/test_issue14_and_harness.py` ran 10 tests in 0.002s, **OK**, exit 0. With no `formal/.lake/build/bin/plantgate`, `_run_lean` returned `None` (`formal/tests/test_issue14_and_harness.py:30-32`), so this run checked the oracle and the harness only. `lake build` and `lake comparator` were not run; both write into the tree.

## 1. Physical gate and Lean statements

`lexImproves` (`formal/PlantGate.lean:237-240`) admits a candidate only when the objective strictly rises, or the objective is equal and headroom strictly rises. `accepts` (`formal/PlantGate.lean:245-248`) still requires a distinct in-bounds genome and `Verdict.ok` from the symmetric `judge`. Equal-objective erosion and tied headroom are refused (`formal/PlantGate/Spec.lean:97-101`, proof `formal/PlantGate/Proofs.lean:424-431`). `loop_lex_monotone` (`formal/PlantGate/Spec.lean:136-141`, proof `formal/PlantGate/Proofs.lean:503-525`) is the right lex statement: after any proposal list the objective rose, or it stayed equal and headroom did not fall. A zero-step run keeps equality, so the headroom comparison is `≤`. A strict objective gain may spend headroom; the symmetric radius still keeps every admitted margin at or below the limit.

`WellFormedPlant` / `WellFormedGenome` / `WellFormed` (`formal/PlantGate.lean:290-310`) match the executable checks (`formal/PlantGate.lean:313-336`). Genome rules are `pcm > 0`, `0 ≤ capture ≤ 1_000_000`, `wallU ≥ 0`, `floor > 0`, `0 ≤ shed ≤ 1_000_000`. Plant bounds cap `hi.capture` and `hi.shed` at `1_000_000`, require `lo.pcm > 0`, `outMin > 0`, and `hours > 0`. `wellformed_nonneg_demands` (`formal/PlantGate/Spec.lean:166-169`, proof `formal/PlantGate/Proofs.lean:553-578`) then gets `qFix ≥ 0`, `driveNum ≥ 0`, `outageNum ≥ 0`, `outageDen > 0`, and `floor > 0` from those signs. The reference point inhabits the hypothesis: the unit test’s `well_formed(REF_PLANT, REF_YEAR, REF_START)` passed, and that plant’s outage margin is `961_695` (`formal/tests/test_issue14_and_harness.py:198`).

`loop_keeps_wellformed_physics` (`formal/PlantGate/Proofs.lean:580-605`) keeps the final genome inside those bounds from `loop_in_bounds` plus `hi.shed` / `hi.capture` / `lo.pcm`, and takes `floor > 0` from `SelfCoolsAtFloor`, which `physics_of` (`formal/PlantGate/Proofs.lean:128-148`) extracts from a margin `≤ 1_000_000`. A floor of `0` makes `floorMargin` read `10_000_000`, so it cannot enter under that hypothesis.

`posDiff` / `posDistSq` (`formal/PlantGate.lean:342-348`) count only a strict upward step, `c - b` when `b < c`, else `0`. Inside the envelope, `gateAsymmetric` (`formal/PlantGate.lean:385-399`) refuses when `r * r < posDistSq`, so the boundary `posDistSq = r²` is admitted, and a pure downward move has distance `0`. `le_of_sq_le` (`formal/PlantGate/Proofs.lean:12-18`) plus `within_of_pos` (`formal/PlantGate/Proofs.lean:333-350`) give `asym_gate_ok_stays_within` (`formal/PlantGate/Proofs.lean:607-632`): with `r ≥ 0`, every upward step is `≤ r` and every baseline slack is `≥ r`, so the candidate stays `≤ limit`. `asym_gate_pure_safety_admitted` (`formal/PlantGate/Proofs.lean:634-652`) is the matching completeness fact for a non-increasing vector.

Out of limit, admission is `r < headroom(cand)` and `noNewExcess` (`formal/PlantGate.lean:352-354`): each coordinate obeys `c ≤ max(b, limit)`. A safe coordinate may touch the limit and may not cross it. A violating coordinate may fall and may not rise. `noNewExcess_sound` (`formal/PlantGate/Proofs.lean:352-363`) and the `max 0 (-headroom)` argument (`formal/PlantGate/Proofs.lean:670-675`) match `asym_gate_recovery_lyapunov_descent` (`formal/PlantGate/Spec.lean:214-222`). Headroom is integer, so each recovery step drops the worst excess by at least one. `runAsymmetric` stays inside the limit, with a non-increasing non-negative budget and an admission count bounded by the starting budget, when it starts inside the limit (`formal/PlantGate/Proofs.lean:365-390`, `formal/PlantGate/Proofs.lean:681-705`). The recovery branch is excluded there because the headroom is already non-negative.

## 2. Lean / Python parity

`formal/Main.lean` and `formal/tests/oracle.py` agree on the new paths.

| Check | Lean | Python | Relation |
|---|---|---|---|
| Cost | `PlantGate.lean:386` `cost ≤ 0` | `oracle.py:59` `cost <= 0` | Non-strict, checked before budget |
| Budget | `PlantGate.lean:387` `budget < cost` | `oracle.py:61` | Strict; `cost = budget` is allowed |
| Shape | `PlantGate.lean:388` length mismatch or empty base | `oracle.py:63` | Same order |
| In-limit distance | `PlantGate.lean:396` `r * r < posDistSq` | `oracle.py:70` | Strict refusal; equality admitted |
| Recovery | `PlantGate.lean:392` `r < headroom cand` | `oracle.py:67` | Strict |
| No new excess | `PlantGate.lean:353` `c ≤ max b limit` | `oracle.py:54` `c <= max(b, limit)` | Non-strict |
| Upward move | `PlantGate.lean:343` `b < c` | `oracle.py:46` | Equal contributes `0` |
| Empty headroom | `PlantGate.lean:29` | `oracle.py:20` | Both `0` |
| Objective tie | `PlantGate.lean:238-240` | `oracle.py:216-222` and `oracle.py:239-244` | Strict `>`; equal headroom is `headroom` |
| Worse vs headroom | `Main.lean:72-73` | `oracle.py:239-242` | Objective checked first |
| Well-formed | `PlantGate.lean:290-306` | `oracle.py:168-194` | Same strict and non-strict bounds |
| Verdict spellings | `Main.lean:38-45`, `99-117` | `oracle.py:57-72`, `212-213` | `ok`, `okRecovery`, `cost`, `budget`, `shape`, `distance`, `noImprovement`, `malformed` |

No new division was added. Existing `objective` divides only when `used > 0` (`PlantGate.lean:215`, `oracle.py:161`), and `ceilDiv` is the same `(a + b - 1) / b` formula (`PlantGate.lean:138`, `oracle.py:98-99`). Refusal names also match: `same` before `bounds` before the gate verdict (`Main.lean:67-73`, `oracle.py:231-244`). A 6-field `w` line and a 3-field `a` line do not collide with the 8-field design line (`Main.lean:85-118`).

## 3. Fail-closed stdout

`split_output_lines` (`formal/tests/run_tests.py:202-208`) keeps an empty string empty and strips one trailing newline. `compare_outputs` (`formal/tests/run_tests.py:211-217`) reports content mismatches and appends a failure whenever `len(out) ≠ len(want)`, so extra lines are not dropped by `zip`. `verify.py:1084-1091` uses the same split for the per-decision replay, counts `abs(len(expected) - len(out))`, and strips one trailing newline on the whole-run line. The five harness tests passed: one trailing newline, an extra line, a blank line, a missing line, and empty stdout (`formal/tests/test_issue14_and_harness.py:45-69`).

## 4. Proof and document integrity

`sorry` appears only as the spec placeholders in `formal/PlantGate/Spec.lean`. `formal/PlantGate/Proofs.lean` proves the same 24 names. `formal/comparator.json:4-29` lists those 24 names and the three permitted axioms. `formal/README.md:9-34` and `formal/SPEC.md:70-95` name the same 24, in the same order: 8 symmetric, 12 design and well-formedness, 4 asymmetric. `formal/bar.toml:58-85` records the new definitions, including `lexImproves`, `WellFormed`, `posDistSq`, `noNewExcess`, `gateAsymmetric`, and `runAsymmetric`. The new hypotheses are inhabited by the reference plant and by ordinary in-limit margin vectors; they are not contradictory.

## Residual notes

These do not fail the stated contract. `judge` / `step` / `loop` still call the symmetric `gate` (`formal/PlantGate.lean:230-231`). Large safety moves and out-of-limit recovery go through `gateAsymmetric`, which `Main.lean:115-117` exposes as mode `a`. `SPEC.md:64` and `README.md:38` describe that split. `asym_run_safe_and_bounded` assumes the start is already inside the limit, so its proof never takes the `okRecovery` branch; the recovery claim is the single-step theorem. `WellFormedPlant` allows `lo.floor = 0` (`formal/PlantGate.lean:296`) while a genome needs `floor > 0`. The `1_000_000` ppm margin hypothesis is what keeps a zero floor out of the proved loop. `oracle.lex_improves` (`formal/tests/oracle.py:216-222`) duplicates the inline test in `design_step` (`formal/tests/oracle.py:237-244`); both currently match Lean.
