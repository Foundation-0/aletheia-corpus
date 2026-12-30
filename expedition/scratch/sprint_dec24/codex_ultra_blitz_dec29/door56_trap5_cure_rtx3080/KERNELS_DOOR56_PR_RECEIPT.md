# Kernels PR Receipt: Guided Expansion Trap 5 & W_mem Scaling Falsification Study

## PR

- **URL:** https://github.com/Moissanite-Labs/kernels/pull/90
- **Branch:** `feat/guided-expansion-trap5-falsification-study`
- **Commit SHA:** `69f185453e6ec4d2dee0d14dce480e694ee8f7a2`
- **Directory:** `studies/guided-expansion-trap5-wmem/` (90 files)
- **Base repo:** `Moissanite-Labs/kernels` (default branch `main`)

## Staging

- **Path:** `$HOME/.cache/pr_stage/kernels_trap5_study` (deleted after PR open)
- **Cleanup confirmed:** directory removed with `rm -rf`

## Verification Results

### R4 / py_compile (CPU-only, `CUDA_VISIBLE_DEVICES=""`)

- `py_compile` on all 8 `.py` files: **PASS** (0 errors)
- Bare `assert` check across all `.py` files: **0 found**
- `build_results.py` in `-I -B` / `-I -O -B` / `-I -B -W error`: **identical output** `{"gate_1": "PASS", "gate_2": "KILL", "gate_3": "KILL", "gate_4": "KILL", "gate_5": "PASS"}`
- `verify_exact_math.py` in all three modes: **PASS** (identical stdout, empty stderr)
- `verify_study_exact.py` full mode: **PASS** (sealed inputs, 57 trials, group product oracle, trace targets, NVML integrals; 15 adversarial rejections + 7 failure-boundary checks; 8 threshold fixtures; three CSV projections, summary and independent gate decisions)
- Gate verdicts preserved: **gate_1=PASS, gate_2=KILL, gate_3=KILL, gate_4=KILL, gate_5=PASS** (matches original KG-1=PASS, KG-2=KILL, KG-3=KILL, KG-4=KILL, KG-5=PASS)
- Zero GPU invocation during verification

### SHA256SUMS

- **89/89 files: OK** (`sha256sum -c SHA256SUMS` 100% pass)

### Apros Prose Gate (`verify_apros_gate.py --dupes --strict`)

- `README.md`: **0 failures** (14 A8 paragraph-length warnings, informational only)
- `math_notes.md`: **0 failures** (10 A8 warnings)
- `notes_b.md`: **0 failures** (2 A8 warnings)
- `notes_c.md`: **0 failures** (4 A8 warnings)
- `verification/AUDIT_LOG.md`: **0 failures, 0 warnings**
- `R4.txt`: **0 failures** (1 A8 warning)
- `results/validation_r4.txt`: **0 failures** (1 A8 warning)
- PR description: **0 failures** (1 A8 warning)

### Scrub Grep

Task-specified pattern `rg -n "/home/|shahid|Door 56|door56|LPI-|SOP-|KG-[0-9]|codex|astra|vibe|mistral|gemini|claude" .` on the study directory: **0 hits** (rg exit 1).

Extended pattern including `opus|aletheia|expedition/scratch|CS-[0-9]|Track S|EXP-Q|AUDIT-`: **0 hits**.

Em dash (U+2014) scan: **0 hits**. Weight binaries (`.pt`/`.safetensors`/`.bin`/`.pyc`/`__pycache__`): **0 found**.

One pre-existing hit in `tests/test_silikernels_v2_cpu.py` (repo file, not part of this PR) contains `SOP-` inside a regex pattern; confirmed pre-existing via git log.

## Scrub Summary

| Target | Action |
| --- | --- |
| `Door 56` / `door56` / `Door56` | Replaced with "the study" / "Study" / descriptive names |
| `KG-1`..`KG-5` | Renamed to `gate_1`..`gate_5` in code/JSON; "Gate 1".."Gate 5" in prose |
| `[REDACTED_SECRET:unix_home_path]/...` paths | Removed or generalized |
| `shahid` | Removed |
| `codex`, `astra`, `vibe`, `mistral`, `gemini`, `claude`, `opus`, `aletheia` | Removed from all published files |
| Em dashes (U+2014) | 0 present in source; 0 in output |
| Middle dots (`·`) | Replaced with `\|` or removed |
| Curly quotes | Replaced with straight quotes |
| Arrows (`→`) | Replaced with `->` or "to" |
| `@`-mentions | 0 in prose files (only `@torch.no_grad()` decorators in code, which are Python syntax) |
| `verify_door56_exact.py` | Renamed to `verify_study_exact.py` |
| `DOOR56_TRAP5_CURE_REPORT.md` | Renamed to `README.md` |
| `.deps/`, `STAGING.md`, `*.log` (agent logs) | Excluded |

## Hash Cascade

All SHA-256 seals recomputed consistently for the publication copy:

- New preregistration PIN: `e84129dc3db6277a406365633d4eb29ec2c422ab1b2a96b3e854f5a3541a7c9b`
- `PREREGISTRATION.sha256` updated
- `PIN` in `verify_study_exact.py` updated
- `plan_sha256` updated in all 57 raw JSON files, `device.json`, `teardown.json`, `STAGE1_VERDICT.json`, `summary.json`, `guard.log`, `README.md`
- `files` dict in `PREREGISTRATION.json` updated with new hashes of scrubbed sealed files (`.deps/pynvml.py` and host corpus path removed from the dict since they are excluded from the publication copy)
- `R4.txt` and `results/validation_r4.txt` regenerated via `r4.sh`
- `SHA256SUMS` refreshed (89 files)

## Exclusions Confirmed

- `astra_ultra_door56.log` (agent conversation log): excluded
- `vibe_kernels_door56_pr.log` (agent log): excluded
- `.deps/` (NVML Python binding cache): excluded
- `STAGING.md` (internal staging notes): excluded
- No `.pt` / `.safetensors` / `.bin` weight binaries: confirmed 0
- No `__pycache__` / `.pyc`: confirmed 0
