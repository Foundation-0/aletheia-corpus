# NANO SHIP RECEIPT — SphereMap v4 to Moissanite-Labs/quant

Date: 2026-12-28. Operator: agentic release engineering with human oversight.

## Result
- PR opened: https://github.com/Moissanite-Labs/quant/pull/228
- Branch: `feat/spheremap-v4-nextgen`, base `main`.
- Title: "Add SphereMap v4 mixed-precision and LUT-4 quantization benchmark with Lean proofs".
- Commits: `816b816` (deliverable + experiments index row), `918d724` (regenerated site hub index docs/data.json + docs/hub.html after CI hub-check flagged stale index).
- Author/committer: shahid arifuddin <shahid@askaconsult.com>. No Co-Authored-By trailer.

## Remediation applied (PR copy only; source tree read-only throughout)
- Blocker 1: BENCHMARK.md calibration table no longer carries `sprint_dec24/...` paths (bare filenames + SHA-256 kept); README.md fallback venv replaced with clean `python3 -m venv .venv && .venv/bin/pip install numpy` setup.
- Blocker 2: both `.html` links in POST_PAUSE_GPU_BENCH_SPEC.md (CuPy RawKernel, MLX custom Metal kernels) replaced with plain text. Zero `.html` links remain.
- Advisory A: results/lean.txt synthetic "Fresh replay passed." line removed; genuine re-run confirmed `lake build --wfail` exit 0 and `leanchecker --fresh` exit 0 printing only the replay banner.
- experiments/README.md index row added for spheremap-v4 (status `partial`).

## Gates (all passed)
- Hygiene grep (sprint_dec24|portal_dec|local41|LOCAL41|LPI-|EXP-Q|SOP-|CS-|Track S|/home/|\.html|Co-Authored-By) over experiments/spheremap-v4/: 0 matches.
- verify_apros_gate.py --dupes --strict on all 4 .md files: 0 failures, 0 warnings.
- verify.sh in PR copy (numpy 2.5.5 venv): exit 0; 9/9 CPU groups; cross-language 307,200 weights max err 3.979e-13; lake build + fresh replay exit 0.
- SHA256SUMS recomputed: 28 files, `sha256sum -c` 100% OK; zero .lake/__pycache__/.o/binaries staged.
- `git archive HEAD:experiments/spheremap-v4` extraction + `sha256sum -c`: exit 0, 28/28 OK.
- PR body and live PR body: apros gate 0 failures, 0 warnings; footer present exactly once.
- CI on PR #228: all checks pass (cpu-parity-and-hygiene 3.11/3.12/3.13, hub-check, parity, CodeQL, Analyze).

## Teardown
- Removed [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr85_quant_spheremap_v4 and /tmp/pr85_*.
- Original source deliverable re-verified untouched: `sha256sum -c SHA256SUMS` 28/28 OK, zero failures.

Note: pre-existing apros --dupes failures in experiments/README.md (#14, #20, PR #6 refs) predate this PR and were left untouched; CI does not run that gate on the index file.
