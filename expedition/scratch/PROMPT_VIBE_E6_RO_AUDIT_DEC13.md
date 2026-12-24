# Independent Read-Only Code, Proof, and Artifact Audit

You are performing a strictly independent, adversarial read-only audit of two staged study directories located in your current working directory:
- `pr1_siliquant160/`
- `pr2_siliquant161/`

## Tool & Budget Rules
- You only have `read_file` enabled (no shell, grep, or write tools).
- Batch multiple `read_file` calls in parallel on every turn so you complete the entire audit in `<= 20` turns.
- For files over 600 lines, read them in clean parallel line slices so nothing important is skipped. Read ALL code/proof/doc/config files in full for `pr1_siliquant160/`, and read `STUDY.md`, `check.sh`, `.gitignore`, `prereg/*`, `python/verify_gpu_receipts.py`, `receipts/strikeA_stage_0.json`, `receipts/strikeB_stage_0.json`, and `receipts/strikeB_summary.json` in full for `pr2_siliquant161/`, plus targeted inspection slices of the larger receipt files and both `scripts/run_strike*.py` files (especially header/imports, prereg/hashing, NVML logging, evaluation loops, and summary writing).
- Base every claim strictly on exact lines you read, citing `path:line` verbatim. Do not invent or assume contents you did not read.

## Complete File Manifest (relative to working directory)

### Directory 1: `pr1_siliquant160/` (10 files)
- `pr1_siliquant160/.gitignore` (8 lines)
- `pr1_siliquant160/STUDY.md` (80 lines)
- `pr1_siliquant160/check.sh` (163 lines)
- `pr1_siliquant160/certificate.json` (721 lines)
- `pr1_siliquant160/lean/lean-toolchain` (1 line)
- `pr1_siliquant160/lean/lakefile.toml` (9 lines)
- `pr1_siliquant160/lean/lake-manifest.json` (6 lines)
- `pr1_siliquant160/lean/AffineBiasCert.lean` (1776 lines)
- `pr1_siliquant160/python/verify_affine_bias.py` (955 lines)
- `pr1_siliquant160/src/affine_bias_cert.c` (876 lines)

### Directory 2: `pr2_siliquant161/` (16 files)
- `pr2_siliquant161/.gitignore` (9 lines)
- `pr2_siliquant161/STUDY.md` (159 lines)
- `pr2_siliquant161/check.sh` (70 lines)
- `pr2_siliquant161/prereg/prereg_strikeA.json` (38 lines)
- `pr2_siliquant161/prereg/prereg_strikeB.json` (95 lines)
- `pr2_siliquant161/python/verify_gpu_receipts.py` (1078 lines)
- `pr2_siliquant161/receipts/strikeA_stage_0.json` (111 lines)
- `pr2_siliquant161/receipts/strikeA_stage_1.json` (1564 lines)
- `pr2_siliquant161/receipts/strikeA_stage_2.json` (5489 lines)
- `pr2_siliquant161/receipts/strikeB_stage_0.json` (132 lines)
- `pr2_siliquant161/receipts/strikeB_stage_1.json` (4741 lines)
- `pr2_siliquant161/receipts/strikeB_stage_2.json` (4109 lines)
- `pr2_siliquant161/receipts/strikeB_stage_3.json` (1688 lines)
- `pr2_siliquant161/receipts/strikeB_summary.json` (236 lines)
- `pr2_siliquant161/scripts/run_strikeA_qwen4_genjutsu.py` (2532 lines)
- `pr2_siliquant161/scripts/run_strikeB_qwen4_genjutsu.py` (3744 lines)

## Audit Checklist

### 1. Audit of `pr1_siliquant160/`
Check every item carefully and cite exact `file:line`:
1. **Lean 4 Soundness & Non-Vacuity (`lean/AffineBiasCert.lean`)**:
   - Check for any `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or custom unsound escapes.
   - Check for Mathlib or external package imports (should be pure core/Std if claimed zero-dependency).
   - Inspect theorem statements and hypotheses for tautologies, vacuous preconditions (e.g. unsatisfiable hypotheses or trivially true conclusions), or semantic gaps between the proved Lean theorems and the mathematical claims in `STUDY.md`.
2. **Lockfiles & Toolchain Consistency (`lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `check.sh`, `certificate.json`, `STUDY.md`)**:
   - Verify neutral lockfiles (no local paths, no stray personal/host metadata, clean manifest).
   - Verify exact Lean toolchain version consistency across all files that reference it.
3. **C11 & Python Implementation & Verification Integrity (`src/affine_bias_cert.c`, `python/verify_affine_bias.py`, `check.sh`, `certificate.json`)**:
   - Check for shortcuts, hardcoded pass flags, skipped checks, or dead/hoistable benchmark loops (e.g., loop-invariant computations or compiler-eliminable sinks in C11).
   - Check for bare `assert` statements in Python (which vanish under `-O`) or C `assert` used for runtime verification instead of explicit fail-closed checks.
   - Check read-only default behavior: does running `check.sh` or `python/verify_affine_bias.py` avoid mutating tracked files (`certificate.json`, etc.) by default, requiring an explicit opt-in flag to regenerate/write?
   - Check exact integer/rational verification logic and consistency between `certificate.json`, Python, C11, and Lean.
4. **Scope & Hygiene (`STUDY.md`, `.gitignore`, all files)**:
   - Check whether `STUDY.md` states assumptions, exact scope, and limitations honestly without overclaiming.
   - Check all files for hygiene leaks: host filesystem paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`), secrets/tokens, internal project/track/ticket/procedure IDs, or stray automated-tool attribution strings.

### 2. Audit of `pr2_siliquant161/`
Check every item carefully and cite exact `file:line`:
1. **Offline Receipt Verifier Integrity (`python/verify_gpu_receipts.py`, `check.sh`)**:
   - Verify zero bare `assert` statements (all checks must survive `-O` and fail closed with non-zero exit).
   - Verify genuine leaf-to-headline recomputation: does the verifier recompute aggregate metrics, counts, rates, deltas, and verdict criteria directly from per-item/per-stage raw records in `receipts/*.json`, or does it trust/re-echo precomputed summary fields or hardcoded constants?
   - Assess mutation-test / negative-test strength: does `verify_gpu_receipts.py` or `check.sh` run self-tests / tamper tests, and do those tests cover meaningful failure modes (corrupted leaf values, altered SHA-256, altered prereg thresholds, NaN/Inf, missing keys)?
   - Assess strict JSON parsing (`parse_constant` rejecting `NaN`/`Infinity`, duplicate key handling, schema checks) and SHA-256 / preregistration integrity verification across `prereg/*.json` and `receipts/*.json`.
2. **Honest Falsification Reporting (`STUDY.md`, `prereg/*.json`, `receipts/*.json`, `scripts/run_strike*.py`)**:
   - Cross-check preregistered hypotheses and kill/pass criteria in `prereg_strikeA.json` and `prereg_strikeB.json` against the measured outcomes in `receipts/*.json` and the prose/tables in `STUDY.md`.
   - Verify that falsified, null, or negative hypotheses are reported plainly and prominently without post-hoc moving of goalposts.
3. **Artifact Hygiene & Physical Measurement Disclaimers (`STUDY.md`, `.gitignore`, `receipts/*.json`, `scripts/run_strike*.py`)**:
   - Confirm zero model weights or large binary weight blobs are present (`WEIGHTS=0`) and `.gitignore` prevents committing weight/cache artifacts.
   - Confirm explicit NVML power/energy measurement disclaimer is present and accurate (e.g., board-level telemetry scope, polling cadence/averaging caveats, non-wall-plug nature).
   - Scan for zero internal tracking/procedure/ticket IDs, zero host/user filesystem paths, zero secrets/credentials/tokens, and zero AI assistant/tool attribution names.

## Required Output Format
Produce a concise, thorough audit report with:
1. **Verdict Summary**:
   - `pr1_siliquant160`: `PASS` | `PASS_WITH_CAVEATS` | `FAIL`
   - `pr2_siliquant161`: `PASS` | `PASS_WITH_CAVEATS` | `FAIL`
2. **Findings for `pr1_siliquant160`** — grouped by severity (`BLOCKER`, `MAJOR`, `MINOR`, `NOTE`), each with exact `file:line` and concrete evidence.
3. **Findings for `pr2_siliquant161`** — grouped by severity (`BLOCKER`, `MAJOR`, `MINOR`, `NOTE`), each with exact `file:line` and concrete evidence.
4. **Checklist Verification Matrix** — compact table marking each required check above as `VERIFIED`, `CAVEAT`, or `FAILED` with `file:line` references.
