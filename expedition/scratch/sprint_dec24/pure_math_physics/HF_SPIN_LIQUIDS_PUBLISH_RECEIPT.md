# HF Publish Receipt: ahrazzle/frustrated-quantum-magnet-certificates

Published: 2026-12-30 (live upload, post-upload verification, cleanup all completed).

## Live artifact

- URL: https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates
- Repo type: dataset, `private=False` (confirmed live via `hf datasets info`)
- Live commit SHA: `c32776b68f855310340595829faecd1bd5f1a806`
- Live siblings: 75 (74 dataset files + `.gitattributes`)

## Sources (staged unmodified)

- `heisenberg_2d_frustrated/` = `Foundation-0/physics0` PR #40, branch `feat/heisenberg-2d-frustrated-lti-bounds`, commit `3601dc824db5bd15294d28ab4f8f62765c06e693`, directory `studies/heisenberg-2d-frustrated-lti-bounds/` (20 certificates: square J1-J2 14, triangular 1, kagome 2, chain 3).
- `quantum_spin_liquids/` = `Foundation-0/physics0` PR #41, branch `feat/quantum-spin-liquids-lti-bounds`, commit `f57be0a7c9148fed352513d2e7ea122e88ac38d3`, directory `studies/quantum-spin-liquids-lti-bounds/` (14 certificates: Shastry-Sutherland 8, triangular J1-J2 6).
- Root `LICENSE` (Apache-2.0) and `LICENSE-CC-BY-4.0` copied from upstream repo root.

## Staged package

- Staging dir (kept intact per SOP-13): `$HOME/hf-releases/frustrated-quantum-magnet-certificates/`
- Files: 74 (71 covered by root `SHA256SUMS` + `README.md`, `certificates_summary.jsonl`, `SHA256SUMS` itself)
- Total size: 1,470,944 bytes (1.6M)
- `certificates_summary.jsonl`: 34 rows (20 + 14), SHA-256 `a61ebbc45806d687801f6f7f27ff40caaefb72c0c14f3737bc7f37d31b7e1e57`; novelty tally 17 N2 / 3 N1 / 14 N0; lattices: square 14, Shastry-Sutherland 8, triangular 7, chain 3, kagome 2.
- `README.md` SHA-256: `45bdfaf4f88b8f073121c639ad730504df32f205ec10b432de9bcc833303eff9`
- Root `SHA256SUMS` SHA-256: `47fff81a9e4de799981294e0854e64036daf7a47b0709cf135a789e85f15497d` (71 entries, LC_ALL=C sorted, relative paths); local `sha256sum -c` = 100% OK.

## 3x R4 verification (all inside the staged subdirectories)

Modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, each with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3` (3.12.16). Main verifier and mutation suite per study, 12 runs total: every run exit 0, 0 stderr bytes, stdout byte-identical to the shipped transcript and identical across all three modes.

| Program | stdout SHA-256 (all 3 modes) | Transcript match |
|---|---|---|
| verify_heisenberg_lti.py | `6c866004d53fac57e95d11acad651705bd2e6c7af3e4b98b816025ffff7d1e52` | IDENTICAL (12/12 runs) |
| mutate_heisenberg_lti.py | `5751d23245ccfb2527d98519106c512f62fcd531965065f18d43d7b59abbd472` | IDENTICAL (12/12 runs) |
| verify_spin_liquids_lti.py | `6dc91d8eb495e4454e7f29c11ff173d746b94c761ca3f24f3cd56ec28482265f` | IDENTICAL (12/12 runs) |
| mutate_spin_liquids_lti.py | `1e966a08970b8ae3273bc00053cf8aee61e6e8b8bcf60a24ba13bef7d406f750` | IDENTICAL (12/12 runs) |

## Gates

- apros `verify_apros_gate.py --dupes --strict`: local README full 0 failures / 0 warnings; YAML-stripped body 0/0; live downloaded README full 0/0 and body 0/0.
- Zero-Leak & Internal-ID gate: 0 hits on all staged files (host paths, internal IDs, em/en dashes, @-mentions, `__pycache__`/`.pyc`/`.log`/weights, secret patterns); repeated on the live download: 0 hits.
- publish_hf_artifact.sh pre-upload gates: GATE_LICENSE, GATE_NO_PYCACHE, GATE_LEAK_SCAN, GATE_INTERNAL_IDS (74 files), GATE_SHA256SUMS all PASS; dry-run PASS before live publish.

## Post-upload live verification

- `hf datasets info`: `private=False`, sha `c32776b68f855310340595829faecd1bd5f1a806`.
- Live `README.md` downloaded: byte-identical SHA-256 `45bdfaf4f88b8f073121c639ad730504df32f205ec10b432de9bcc833303eff9`; apros gate 0/0 on full text and body.
- Full live repo downloaded to `$HOME/.cache/pr_stage/hf_magnets_live_verify/`: `sha256sum -c SHA256SUMS` = 100% OK (0 non-OK lines); live `certificates_summary.jsonl` byte-identical, 34 rows.

## Cleanup

- Removed git worktrees `wt40`, `wt41` (via `git worktree remove`) and deleted `$HOME/.cache/pr_stage/hf_magnets_src/` and `$HOME/.cache/pr_stage/hf_magnets_live_verify/`. No magnet-related temp dirs remain under `$HOME/.cache/pr_stage/`; other tasks' artifacts there were left untouched.
- Staging directory `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` kept intact per SOP-13.
