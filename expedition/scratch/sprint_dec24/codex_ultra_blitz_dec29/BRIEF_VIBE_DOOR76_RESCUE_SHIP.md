# Vibe Flash Rescue + Verify + Critique + math0 PR Shipper: Door 76 (`BilayerCircuitCoDesign.lean` 40 KB + Weight-5 `[[180,4,14]]` Depth-5 Circuit)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door76_beat_gross_circuit_codesign`

## Context (Zero Stranded Work — SOP-14)
An earlier frontier session spent 36.7 minutes building a complete metacyclic/bilayer qLDPC circuit co-design verification suite (`BilayerCircuitCoDesign.lean` 40 KB, `benchmark_notes.md` 13 KB, `certify.py`, `check_geometry.py`, `check_memory_exact.py`, `check_presentations.py`, `choose.py`, `verify_metacyclic.py`, `bench/`), finding a weight-five `[[180, 4, 14]]` circuit at depth 5 and 12 verified schedules, and hit usage quota right before writing its final report and running Lean compilation.

## Part 1: Finish Verification & Write Report + Critique
1. Inspect ALL files in the workspace (`benchmark_notes.md`, `BilayerCircuitCoDesign.lean`, `certify.py`, `check_*.py`, `verify_metacyclic.py`, `bench/`). Do NOT waste time re-searching — focus on verifying EVERY exact construction already written on disk!
2. Run the existing verification scripts under 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and record exact verified metrics (`[[n, k, d]]`, exact $d_{\text{circ}}$, CNOT depth, check weight, thickness, mutation rejections, and any failures/caveats honestly under Law 4).
3. Test `BilayerCircuitCoDesign.lean` under Lean 4.37.1 (`host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh BilayerCircuitCoDesign'`). Fix any minor 4.37.1 elaboration issues ONLY if clean & zero-sorry/zero-axiom; NEVER weaken theorem statements or insert `sorry`/`axiom`!
4. Write `DOOR76_BEAT_GROSS_CODESIGN_REPORT.md` summarizing ONLY locally verified results, plus `PINGPONG_CRITIQUE_DOOR76.md` connecting the metacyclic/non-Abelian results directly to `META-06`'s sharp `672`-data-qubit cyclic-product lower bound and `META-02`'s `[[672,12,12]]` witness!

## Part 2: Ship Verified PR to `Foundation-0/math0` (ONLY if Lean + R4 verification PASS cleanly!)
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-door76` (NEVER `/tmp`!). Create branch `feat/bilayer-metacyclic-qldpc-circuit-codesign`.
2. Stage clean verified deliverables into `studies/bilayer-metacyclic-qldpc-circuit-codesign/` (exclude `*.log`, `.work/`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_DOOR76.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `verify_apros_gate.py --dupes --strict` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on exact staged bytes, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS`, commit, push, open PR on `Foundation-0/math0`, verify live PR `apros 0/0`, delete `$HOME/.cache/pr_stage/math0-door76`, and write `MATH0_DOOR76_PR_RECEIPT.md`.
