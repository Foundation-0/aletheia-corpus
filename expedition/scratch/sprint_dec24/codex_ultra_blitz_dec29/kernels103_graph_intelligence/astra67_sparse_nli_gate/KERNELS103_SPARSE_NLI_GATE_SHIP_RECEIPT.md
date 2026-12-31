# KERNELS103 Sparse NLI Gate Triple-Holdout Ship Receipt

## PR

- **URL**: https://github.com/Moissanite-Labs/kernels/pull/109
- **Commit SHA**: `219f28eb21fdb234a8f2deb7f3eba99d34dc637d`
- **Branch**: `feat/kernels103-sparse-nli-gate`
- **Base**: `main`
- **Directory**: `studies/kernels103-sparse-nli-gate/`
- **Refs**: #103 (does NOT close #103)
- **Commit author**: ahrazzle, clean message, no co-author or CLI/vendor trailer

## Issue #103 Comment

- **URL**: https://github.com/Moissanite-Labs/kernels/issues/103#issuecomment-8238816950
- **Comment ID**: `8238816950`
- Links PR #107 (discourse-register identifiability theory), PR #108 (dual-holdout residual adapter + bottleneck repair) and PR #109 (this study), each exactly once
- Final line: `Posted via an automated research workflow on behalf of ahrazzle.`

## Shipped Files (25 files + self-excluded SHA256SUMS.txt)

| File | SHA-256 |
| --- | --- |
| `ACTION_LABELS.csv.gz` | `ab2c75e4b464446d2d90212c686f10a660387051cb6737fb798abadf7278520b` |
| `ATTRIBUTION.csv` | `0bd9598ccc77627ea474e6e6071a12e9ee3fc5625197660f6635e772f30c0ce8` |
| `BOARD_TOTAL.json` | `9ec2ca59e37a54a6e09a7b344f1747d1c0fb06536440125e7d2cb9d7ebc7b0b4` |
| `BY_SEED.csv` | `2bee3e4bcb45ccd6a13b575502e04eeb51695646eb74f2f07f902371292dcb78` |
| `CALL_AUDIT.csv` | `339d56317c4acbcac0a5f7d7054e0f70a778980ee802950f66619bd95305f17f` |
| `CAUSALITY.json` | `0a37f7ee56aa5d1342cdc11ae5a931654760c20f8eb3c29b35452a0433d7b00b` |
| `CONFUSION.csv` | `7b2208cb873d2867d5d015cb6bc7d81db5af90c7ee82b60f9e3b71357cd37eb5` |
| `CONTROLS.csv` | `3358f95a59261dad2b21e4127556fadeaba45cbc5c2d73d02253d090b9044509` |
| `COUNTEREXAMPLES.csv` | `fd79e153da85804c1dcca60aeb598264a1e6ff9c40c9e7453deae8f1ace9f040` |
| `GATE_GAPS.csv` | `9cb55424198c281d91a6770e4491f998602785156d114e1708f345e96a2eacbe` |
| `GPU_TEARDOWN.json` | `1036e72cfb333aab241ecfc8a5d7666beb30a99ce76151b7c65db7fdd7df48a5` |
| `GUARD_IMPACT.csv` | `e6da3f74b044f3f9803449a666d3703dc279f849105ceac239d113e93fd9803e` |
| `GUARD_TRUTH_TABLE.csv` | `bab66654cf502ec01046dc5b3c897f3ac922c6615c277a01d845cfcf5e6e892d` |
| `HARDWARE.csv` | `d36a63a79b8e018d63f84277ba321f3d93853d185f5848f927ad58ca2aa1b49b` |
| `LEDGER_EFFECTS.csv.gz` | `5c5ad2ef227626a9b59c1ebaf7e4dc8e485696f7f6cebca144997cc646050812` |
| `MEASUREMENTS.csv` | `9f6c86f51e15ff180f75c4fb10ec138fd19145a8c73e8b874d10be01d00eb8e1` |
| `MUTATIONS.json` | `9a972031f93c393795ecd1706a2793f505de51dbca6c311efa4e670042d85d7f` |
| `OPERATING_POINTS.csv` | `c679dc5ea12c6a70617b05ee947651886983dd6a0e541153ccf7926d78143708` |
| `PAIRED.csv` | `b3969dbd8b7bf1d0b71d5b755a2ef332cd0fe0a96e7a7a495a0f7991ce4b4ce3` |
| `README.md` | `07d813edd1b704df7c5817089f4750514bb302c07eb7c9030b89e7d318c0c16d` |
| `REPORT.md` | `74a62cb9fcc90752b0b2aad42ed14f715db12727a556ad44a37a5d15e6e909b7` |
| `SUMMARY_VERDICT.json` | `e70541fa087e529f96d8791bb981b1ad197a62de91ce3c53264c7623b751f18b` |
| `mutate_study.py` | `15b7d6b6fcbd00df2e4ea14e2fbb954a650cd982ed98cd422d5366ce8216532a` |
| `prompts.py` | `00dfc661ebc02d5a4f379b09c38321c8108e2e5055072e66ab4d337c2e83c653` |
| `verify_study.py` | `e04775b0ad695d8fe7c68ecff37b1d7a702d4b5707f57ffc6c7419b02292fda6` |
| `SHA256SUMS.txt` | (self-excluded) |

## Verification Results

### Staging (pre-push, in `~/.cache/pr_stage/kernels103_sparse_nli_gate`)

- `sha256sum -c SHA256SUMS.txt`: RC=0 over 25 files
- `verify_study.py` 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): RC=0,0,0; stderr=0,0,0; stdout byte-identical (sha `be9093817d20d8c9`)
  - Output: `PASS | 3 seeds | 3 batteries | 54,432 matched decisions | 6 arms | G1-G6 verified | Z2 4/9 cells | SHORT_GATE_INFEASIBLE | WEIGHTS=0`
- `mutate_study.py` 3x R4: RC=0,0,0; stderr=0,0,0; stdout byte-identical (sha `4c47de9014fbed25`)
- AST assert scan: 0 bare `assert` across all `.py` files
- WEIGHTS=0: 0 weight files
- Leak scan (incl. `zgrep` inside both `.csv.gz`): 0 hits for `/home/`, `shahid`, `ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-`, `K-0`, `CS-`, `AUDIT-`, `OOD-58`, `codex`, `claude`, `vibe`, `mistral`, `gemini`, `anthropic`, `openai`, em-dash, en-dash, `@`, `../`
- Vendor scan (incl. `zgrep`): 0 hits for `nvidia`, `rtx`, `torch`, `cuda`, `geforce`, `pytorch`, `cudnn`, `pynvml`, `amd`, `intel`
- apros gate `--dupes --strict` on `README.md`: 0 failures, 0 warnings
- apros gate `--dupes --strict` on `REPORT.md`: 0 failures, 0 warnings
- apros gate `--dupes --strict` on staged PR body: 0 failures, 0 warnings
- apros gate `--dupes --strict` on staged #103 comment: 0 failures, 0 warnings

### Fresh Clone (post-push, in `~/.cache/pr_stage/kernels103_sparse_nli_gate_verify`)

- `sha256sum -c SHA256SUMS.txt`: RC=0 over 25 files
- `verify_study.py` 3x R4: RC=0,0,0; stderr=0,0,0; stdout byte-identical, hash matches staging exactly
- `mutate_study.py` 3x R4: RC=0,0,0; stderr=0,0,0; stdout byte-identical, hash matches staging exactly
- Mutation kill count: **55/55 killed, 0 survivors, 0 crashes**
- AST assert scan: 0 bare `assert`
- WEIGHTS=0: 0 weight files
- Leak scan (incl. `zgrep`) + vendor scan: 0 hits total
- apros gate `--dupes --strict` on cloned `README.md` and `REPORT.md`: 0 failures, 0 warnings

### Live Artifacts

- Live PR body fetched via `gh pr view 109`: matches staged body (modulo trailing newline); apros `--dupes --strict`: 0 failures, 0 warnings; final line `Posted via an automated research workflow on behalf of ahrazzle.`
- Live #103 comment fetched via `gh api` (ID `8238816950`): matches staged comment (modulo trailing newline); apros `--dupes --strict`: 0 failures, 0 warnings; final line `Posted via an automated research workflow on behalf of ahrazzle.`

## Staging Directory Deletion

- `$HOME/.cache/pr_stage/kernels103_sparse_nli_gate`: **DELETED** (confirmed absent)
- `$HOME/.cache/pr_stage/kernels103_sparse_nli_gate_verify`: **DELETED** (confirmed absent)

## Original Workspace Integrity

- No file in the original study directory was modified. `sha256sum -c SHA256SUMS.txt` in the original directory passes with zero failures after the ship.

## Notes

- `GPU_TEARDOWN.json` was cleanly derived from the raw original: vendor name fields (`device`, `torch`) and internal hash/timestamp fields (`encoder_close`, `encoder_open`, `registered`, `start_ns`, `end_ns`, `post_ns`) were omitted. All retained fields (`WEIGHTS`, `allocated_bytes`, `reserved_bytes`, `exit_code`, `fit_peak`, `frozen`, `guard`, `initial_bytes`, `offline`, `post_mib`, `success`) are verbatim from the raw original.
- `SUMMARY_VERDICT.json` was cleanly derived from the shipped CSVs (verdict, 9 cells, Z2 4/9 passing, 540 vs 466 answers, +74 delta, 0 Z2 false deletions, 0 filler calls) and is re-verified against the CSVs by `verify_study.py`. The original workspace `STAGE1_VERDICT.json` and `MUTATIONS.json` were not shipped.
- `MUTATIONS.json` was regenerated from the standalone `mutate_study.py` output (55 mutations, 100% kill rate).
- `ACTION_LABELS.csv` (25.8 MB) and `LEDGER_EFFECTS.csv` (22.4 MB) were gzipped to `.csv.gz` (5.1 MB and 3.3 MB) to keep the PR compact.
- Internal workspace files (`PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `guard67.sh`, `BRIEF_*.md`, `*.log`, `audit67.py`, `run67.py`, `design67.py`, `evaluate67.py`, `calibrate67.py`, `calls67.py`, `cpu67.py`, `diagnostics67.py`, `gaps67.py`, `register67.py`, `release67.py`, `report67.py`, `tables67.py`, `telemetry67.py`, `models67.py`, `verify_astra67.py`, `mutate_astra67.py`, `prompts67.py`, `controls_*.json.gz`, `paths_*.json.gz`, `T*.json.gz`, `train_*.json.gz`, `validation_*.json.gz`, `NVML.json.gz`, `NLI_CALLS.json`, `TIMINGS.json`, `QUERIES.csv`, `QUERY_COUNTEREXAMPLES.csv`, `REQUIRED_LINKS.csv`, `RETRIEVAL_BY_HOP.csv`, `TEMPLATES.csv`, `SEMANTIC_AXES.csv`, `SPARSITY.csv`, `VALIDATION.json`, `WORKER.json`, `WORKER.log`, `R4_PARITY.json`, `STAGE1_VERDICT.json`, original `MUTATIONS.json`, `KERNELS_103_FOLLOWUP_DRAFT.md`, original `SHA256SUMS.txt`) were omitted per the self-containment rules.
- `prompts.py` is a clean standalone copy of the four frozen questions with zero internal IDs and zero asserts.
- `README.md` and `REPORT.md` were rewritten leak-free: zero internal IDs, zero em/en dashes, zero host paths, zero vendor names other than the studied open model Qwen2.5-1.5B-Instruct, zero @-mentions, explicit Law-4 scope and NVML board-only power disclaimer.
