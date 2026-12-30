# Implement & Verify Aletheia Upgrade Invariants I1 and I2 (Pure Python / Lean Orchestration)

You previously diagnosed two concrete bugs/gaps in our own Aletheia verification and compaction infrastructure in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/SOP27_WHY_PEEL_PROJECTDXAI_MATH_PURE.md` (lines 95-112).

Strictly pure deterministic Python & Lean orchestration (ZERO ML/RL/LLM/quant/inference code).

## Target 1 — Invariant I1: Fix `post_compaction_reanchor.py` Slot 4/5 Truncation + `crystal_formula_check.py` Size Gate
Files:
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/post_compaction_reanchor.py`
- `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py`
- Live crystal (READ-ONLY — do NOT delete formulas or shrink the live crystal unless purely inspecting): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md`
- Live ledger (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`

Requirements for I1:
1. Back up both scripts to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i1_i2/backups/` BEFORE editing.
2. Inspect `post_compaction_reanchor.py` carefully. Today it reads only bytes `[0, 8192)` of `coordinator_crystal.md` (`~32.7 KiB`), so Slot 4 (`Living PI Threads`, around byte `29,605`) and Slot 5 (`Next-Wake Queue`, around byte `32,264`) are NEVER restored post-compaction, and it reads the head (oldest entries) of `PI_IDEAS_LEDGER.md` instead of the tail (newest active LPI entries).
3. Fix `_build_crystal_reanchor_slice` (and the ledger reader) so:
   - It parses the ENTIRE crystal file cleanly into its `## Slot ...` sections (safely capped against runaway files, e.g., reading full file up to e.g. 256 KiB rather than 8 KiB).
   - Allocates guaranteed per-slot budgets: Slot 5 tail >= 600 B (or full Slot 5 if shorter), Slot 4 >= 900 B (taking the newest/tail lines if Slot 4 exceeds budget, preserving its `## Slot 4...` header), Slot 1 gets the remaining budget, with total output strictly `<= 2,900` bytes (or existing hard ceiling if <= 3,072 B; target `<= 2,900` B).
   - Reads the TAIL (newest active rows) of `PI_IDEAS_LEDGER.md` so recent `LPI-` threads are surfaced rather than stale oldest rows.
   - Zero bare `assert`s; clean UTF-8 safe truncation (never splits a multibyte char); zero silent swallowing of errors.
4. In `crystal_formula_check.py`, add a crystal size health warning/gate check (warning or checkable `--max-bytes 24576` flag; default behavior must remain backwards-compatible so existing hooks/scripts don't unexpectedly break on the current `32.7 KiB` crystal unless `--strict-size` is passed, while explicitly reporting `size_bytes` and `SIZE_OVER_24KB` status!). Verify existing invocations of `crystal_formula_check.py` still exit 0.
5. **Kill Gate Verification for I1:**
   - Run `post_compaction_reanchor.py` directly on the live crystal & ledger (same way the hook invokes it) and verify:
     - `'## Slot 4' in out` is `True`
     - `'## Slot 5' in out` is `True`
     - `'LPI-' in out` is `True`
     - `len(out.encode('utf-8')) <= 2900` (or verify total injected crystal slice <= 2900 B)
     - Measure 20 runs and confirm `p95 latency < 50 ms`!
   - Run R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on both scripts + a clean standalone regression test script saved at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i1_i2/test_reanchor_i1.py` (testing small crystals, >32 KiB crystals with Slots 1-5, missing Slot 4/5 fallback, UTF-8 multibyte truncation, and ledger tail extraction).
   - Run `agy plugin validate --strict` (or check the exact CLI subcommand) to confirm plugin validation passes with 0 errors!

## Target 2 — Invariant I2: Real-Artifact Export Mutation + `native_decide` Planted Faults in `aletheia-s168-velocity-engine`
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (find where `claims-lock` and `planted-faults` live via `rg -n`).
1. Check existing tests and structure of `claims-lock planted-faults`.
2. Back up any modified files to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i1_i2/backups/`.
3. Extend `planted-faults` cleanly with:
   - (a) `native_decide`: a planted fault (`theorem f : 2^64 % 7 = 2 := by native_decide` or matching syntax for the installed Lean 4 toolchain) that MUST be flagged as a nonstandard axiom (`Lean.ofReduceBool` / `NONSTANDARD_AXIOM`) and rejected.
   - (b) `export_mutation`: exports a locked declaration with `lean4export`/`leanexport`, mutates its first nonzero `natVal` by `+1` in the NDJSON/export stream, and requires the secondary kernel (`nanoda` / `leanchecker`) to return nonzero. Per the I2 kill gate: if `nanoda` or `leanexport` is not installed on this host, the fault MUST report `SKIP` (explicitly NOT `PASS`), and if installed, it must execute cleanly and reject the mutated export!
4. Run the test suite of `aletheia-s168-velocity-engine` (`pytest` or `unittest`) + R4 3-mode parity (`-B`, `-O -B`, `-B -W error`) on all modified files. Note: remember NOT to pass `-I` to `aletheia audit-check` if PYTHONPATH is required, use `PYTHONPATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B ...`.
5. Keep `git status` / `git diff` clean and scoped (no untracked junk left in `~/.gemini/config/plugins/aletheia-research` or `publish/aletheia-s168-velocity-engine`).

## Output
Write a crisp receipt (`<= 40 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i1_i2/OPUS_I1_I2_RECEIPT.md`
with:
- `# VERDICT: PASS` (or `PARTIAL` / `FAIL` with exact cause)
- I1 live verification metrics (`slot4_present`, `slot5_present`, `lpi_present`, `slice_bytes`, `p95_ms`, R4 3-mode RC, `agy plugin validate` RC)
- I2 verification results (`native_decide` fault status, `export_mutation` fault status — `PASS` or honest `SKIP` if secondary kernel/exporter missing, test suite RC)
- Exact modified file paths and diff summary (`git diff --stat`).
