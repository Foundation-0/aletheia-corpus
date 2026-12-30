# HF Magnets v2 Publish Receipt

Date: 2026-12-30
Dataset: https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates

## Live state

- v2 commit SHA: `6585a3e13b938921d9603898c1fbc6de60b581cc`
- Previous v1 commit SHA: `c32776b68f855310340595829faecd1bd5f1a806`
- `private=False` (public), confirmed via `hf datasets info` after upload
- Live siblings: 114 (113 dataset files + HF-auto `.gitattributes`)
- Total staged files: 113 (including top-level `SHA256SUMS`); total size 4,592,905 bytes (4.38 MiB)
- Uploaded with `publish_hf_artifact.sh --type dataset`; all pre-upload gates PASS
  (GATE_LICENSE, GATE_NO_PYCACHE, GATE_LEAK_SCAN, GATE_INTERNAL_IDS over 113 files,
  GATE_SHA256SUMS, HF_AUTH user=ahrazzle)

## Source verification (Foundation-0/physics0 PR #42)

- Cloned branch `feat/kagome-kitaev-lti-bounds` into `$HOME/.cache/pr_stage/hf_magnets_v2_src/`
- HEAD commit verified: `336f43c9bc2a1eacc088f972fabb529c7659eb6d` (exact match)
- `sha256sum -c SHA256SUMS` inside `studies/kagome-kitaev-lti-bounds/`: 38/38 OK
- Study copied UNMODIFIED to staging as `kagome_kitaev/`; internal SHA256SUMS re-verified 38/38 OK in staging
- 0 `__pycache__`, 0 forbidden weight extensions in the copied study
- Live `kagome_kitaev/` diffed against the PR #42 source after upload: IDENTICAL

## certificates_summary.jsonl (rebuilt, 54 rows)

- SHA-256: `3febcd2ebe282ce66c50a7d6d56e0943ecd81a195ec0414a53da2ee6b4141560`
- 54 rows total, deterministic order: 20 `heisenberg_2d_frustrated/` (byte-identical to v1),
  14 `quantum_spin_liquids/` (byte-identical to v1), 20 `kagome_kitaev/` (new, sorted by certificate filename)
- First 34 lines byte-identical to the v1 file (prefix check passed)
- Novelty tally (verified from each study's ground truth, not guessed): 17 N2 / 14 N1 / 23 N0
  - New 20 rows contribute 11 N1 / 9 N0 / 0 N2, matching the study's PRIOR_ART.md ledgers
- Lattices (6): square (14), shastry-sutherland (8), triangular (7), kagome (9), honeycomb (13), chain (3)
- New-row decimal formatting rules validated against all 34 pre-existing rows (0 mismatches):
  exact decimal with trailing zeros stripped when terminating, else ceiling toward +infinity at 9 places
- New-row bounds cross-checked against the study README headline tables and verification.txt
  (exact rationals, 184 total PSD blocks: 7x12 kagome + 12x8 honeycomb + 4 Klein control)

## 3x R4 parity verification (staging, CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1)

All runs with `$HOME/.venvs/aletheia-gpu/bin/python3`, exit 0, 0 stderr bytes,
stdout byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`:

| Program | stdout SHA-256 (all 3 modes) | Result |
|---|---|---|
| kagome_kitaev/verify_kagome_kitaev_lti.py | `9362d1ba2c37d69700a0398cab257e58d87b567e49a8dba1320dbab3765d0a55` | 20/20 PASS, 184 PSD blocks |
| kagome_kitaev/mutate_kagome_kitaev_lti.py | `f3db4c68a9c6b9e5c94ef90be5c9c2e6bd45f15fb39f9d5cb1066ef1d27fd1dc` | 2,096/2,096 killed, 0 survivors |
| kagome_kitaev/check_boundaries.py | `d41362e57df3bc551aee78ed87e7a02bd063047e0ff2d12b134551d572c609d7` | 34/34 rejected, 3/3 controls pass |

- All three digests match the study's shipped `parity.txt` record exactly
- All three stdout streams byte-identical to the shipped transcripts
  (verification.txt, mutation_audit.txt, boundary_audit.txt)
- Zero-regression sanity (`-I -B`) on pre-existing studies:
  - heisenberg_2d_frustrated/verify_heisenberg_lti.py: exit 0, digest
    `6c866004d53fac57e95d11acad651705bd2e6c7af3e4b98b816025ffff7d1e52` (matches v1 README), 20/20 ALL VERIFIED
  - quantum_spin_liquids/verify_spin_liquids_lti.py: exit 0, digest
    `6dc91d8eb495e4454e7f29c11ff173d746b94c761ca3f24f3cd56ec28482265f` (matches v1 README), 14/14 PASS, 140 PSD blocks
- Total: 54/54 certificates verified across all 3 subdirectories

## Gate checks

- apros gate (`verify_apros_gate.py --dupes --strict`) on staged top-level README.md:
  0 failures, 0 warnings, on BOTH full file and YAML-stripped body
- apros gate on LIVE downloaded README.md: 0 failures, 0 warnings, full and YAML-stripped
- Zero-leak scan across all staged files: ALL CLEAN
  (no /home/ or /Users/ paths, no username, no ASTRA/OPUS/CLAUDE/CODEX/GEMINI/VIBE/MISTRAL/SWARM,
  no EXP-Q/LPI-/SOP-/AUDIT-/CS-[0-9]/Track S/kaizen/aletheia, no em/en dashes in top-level README.md,
  no @-mentions in .md, no __pycache__/.pyc, no weight blobs, no secret patterns)
- Top-level SHA256SUMS regenerated (LC_ALL=C sorted, relative paths, 112 entries covering
  every staged file except SHA256SUMS itself); `sha256sum -c` passes 112/112 OK

## Live re-verification (post-upload)

- Live metadata: `private=False`, sha `6585a3e13b938921d9603898c1fbc6de60b581cc`, 114 siblings
- Live README.md SHA-256 `45519d9d011a8e9b9a2113037b4649ef93219f1b1c10708d99f6522105dcec9b`
  byte-identical to staged; apros gate 0/0 (full and YAML-stripped)
- Full live repo downloaded to `$HOME/.cache/pr_stage/hf_magnets_v2_live_verify/`:
  - `sha256sum -c SHA256SUMS`: 112/112 OK, 0 failures
  - live `certificates_summary.jsonl` byte-identical to staged (SHA-256 above),
    54 rows, novelty 17 N2 / 14 N1 / 23 N0, 6 lattices
  - live `heisenberg_2d_frustrated/` and `quantum_spin_liquids/` diffed against the v1
    commit `c32776b68f855310340595829faecd1bd5f1a806` download: IDENTICAL (zero regression)
  - live `kagome_kitaev/` diffed against PR #42 source: IDENTICAL

## Cleanup

- Deleted `$HOME/.cache/pr_stage/hf_magnets_v2_src/` (PR #42 clone)
- Deleted `$HOME/.cache/pr_stage/hf_magnets_v2_live_verify/` (live download)
- Deleted `$HOME/.cache/pr_stage/hf_magnets_v1_compare/` (v1 comparison download)
- KEPT `$HOME/hf-releases/frustrated-quantum-magnet-certificates/` intact per SOP-13

## Key hashes

| Artifact | SHA-256 |
|---|---|
| certificates_summary.jsonl | `3febcd2ebe282ce66c50a7d6d56e0943ecd81a195ec0414a53da2ee6b4141560` |
| README.md | `45519d9d011a8e9b9a2113037b4649ef93219f1b1c10708d99f6522105dcec9b` |
| top-level SHA256SUMS | `e9e88be1a20da35420380a3f47d23d1b3384c1de6b11389b69f9284a00835f65` |
