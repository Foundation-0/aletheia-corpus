# MATH0 C17 PR RECEIPT

- **PR:** https://github.com/Foundation-0/math0/pull/488 (OPEN)
- **Title:** Add study: avian formation turns and a deterministic graph coprocessor
- **Branch:** `feat/avian-formation-turns-graph-coprocessor`
- **Commit:** `5bb59cbf` (7 files, 387 insertions)
- **Staged path:** `studies/avian-formation-turns-graph-coprocessor/`
- **Staging dir:** `$HOME/.cache/pr_stage/math0-c17` (deleted after PR verification)

## Part 1: Local independent extraction, verification and critique

- Extracted `c17.py` and `C17.lean` verbatim from `CLOUD_C17_REPORT.md`; `awk` re-extraction + `diff` confirmed byte-identical to the report blocks.
- **3x R4 Python verification** (Python 3.12.16, NumPy 2.5.5, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`):
  - `-I -B`: RC=0; `-I -O -B`: RC=0; `-I -B -W error`: RC=0; all stderr empty.
  - All three stdout streams byte-identical, SHA-256 `4783a1e53c8a44472ed98844f3a1b3a7fae140d7c653dbc377e3dbbeb86e9f25`.
  - Output matches the report exactly, including `60/60` mutation rejections (`killed W H L reach S5 DAG 10 10 10 10 10 10`), the ring table (257 sites: 30,818 heat rounds vs 256 wave rounds) and all four benchmark rows.
  - Note: report claims Python 3.12.14 / NumPy 2.3.5; local run used 3.12.16 / 2.5.5 with byte-identical output.
- **Lean 4.37.1 verification** (toolchain commit `6be762c4573d467cf3159beda61a8e74cc269a36`, matching the report), via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`:
  - Local module (`lean_verify/`, module `C17`): `lake build` + `lake env leanchecker --fresh C17` → RC=0 (`LOCAL_C17_OK`).
  - Exact staged bytes (module `AvianFormationTurns`): `lake build` + `lake env leanchecker --fresh AvianFormationTurns` → RC=0 (`STAGED_OK`). Same guarded run, attempt 19, after retrying through heavy parallel-worker pool contention.
  - Axiom audit (`#print axioms` on all eight theorems, guarded run RC=0): `modal`, `wave`, `diffusion`, `speed`, `ray`, `loxo`, `signed`, `sound` each "does not depend on any axioms".
  - Static grep: 0 matches for `sorry|admit|axiom|native_decide|unsafe` in both module copies.
- **PINGPONG_CRITIQUE_C17.md** written (local only, excluded from staging). Key adversarial findings: the 60/60 count mixes invariant violations with output mismatches; G-column 768/768 is conditional on correct typing; LW did not beat R (deltas -15..+1); the eight Lean theorems are conditional on an assumed `Domain` scalar-law structure, not instantiated for ℝ; the group-loop telescoping claim is prose-only; the weft-loom avian study pin and any holosphere hook could not be verified locally (no local checkout contains them). META-04 hook verified locally: same typed-reachability contract (576/576 exhaustive 3-vertex graphs), and META-04's transport-quantization finding (576/576 → 165/576) independently converges with C17's failure audit. kernels hook verified locally: the signed-attention convention (per-plane beta/omega, `exp(-β²t)` gain, lag reversal inverts gain) matches C17's `T(d)` exactly, and the kernels host cap `β²·max|lag| ≤ 60` is an engineering cap on C17's amplification factor `κ(G)`.

## Part 2: PR ship

- Staged files (renamed to neutral names so all prose carries zero internal IDs; content verbatim): `AvianFormationTurns.lean`, `verify_formation_turns.py`, `verified_output.txt`, `lakefile.lean` (with `@[default_target]`), `lean-toolchain`, `README.md`, `SHA256SUMS`.
- Excluded per instructions: `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_C17.md`, `__pycache__`, `CLOUD_C17_REPORT.md`. `.lake/` and `lake-manifest.json` were deleted from the staged dir after the staged-bytes re-verification.
- **apros gate** (`verify_apros_gate.py --dupes --strict`): local README + PR body 0 failures, 0 warnings; live PR body + live README (fetched back from GitHub) 0 failures, 0 warnings. Live README byte-identical to staged; live body differs only by a trailing newline added by GitHub.
- SHA256SUMS (staged dir):
  - `3fad64bb…f47b7` AvianFormationTurns.lean
  - `05bc057d…18a4` README.md
  - `2aaa821e…0029` lakefile.lean
  - `8fb7c583…b205` lean-toolchain
  - `4783a1e5…9f25` verified_output.txt
  - `64febda7…2724` verify_formation_turns.py

## Environment notes

- Lean pool was heavily contended by parallel sprint workers (12+ concurrent lean processes); verification succeeded via a tight retry loop catching admission gaps. No guard flags were weakened: the mandated `--exec --pool lean --min-mem-gib 10 --timeout-seconds 900` command was used throughout (plus `--wait-seconds` for queueing).
- The staged lakefile needed `@[default_target]` for `lake build` with no explicit target; both local and staged builds used the final lakefile bytes.
