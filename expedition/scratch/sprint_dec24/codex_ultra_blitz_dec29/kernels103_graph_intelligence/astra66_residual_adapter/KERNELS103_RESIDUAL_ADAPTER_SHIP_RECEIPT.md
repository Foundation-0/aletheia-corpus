# KERNELS103 Residual Adapter Dual-Holdout Ship Receipt

## PR

- **URL**: https://github.com/Moissanite-Labs/kernels/pull/108
- **Commit SHA**: `774848d5ec7adc5f51e040b37f2cc2b91d493213`
- **Branch**: `feat/kernels103-residual-adapter-dual-holdout`
- **Base**: `main`
- **Directory**: `studies/kernels103-residual-adapter-dual-holdout/`
- **Refs**: #103 (does NOT close #103, no comment posted on #103)

## Shipped Files (23 files)

| File | SHA-256 |
| --- | --- |
| `ACTION_LABELS.csv.gz` | `a9e9fbad3b8ba262c9c750b03e9bcc1b644ab824ad5ae5d7efe8cadaa6a5f604` |
| `ATTRIBUTION.csv` | `a155652a442b859baceed3d44cedd8126879755d3560352b25e791c1e4f20343` |
| `BOARD_TOTAL.json` | `cbb2fba016f444e4b798d8ef67641918605b5432c29e9e286767593667d942ec` |
| `BY_SEED.csv` | `ef9266b1e654ae2df144221a2d0d98281d3f87ffdaedfcc1133b05cfbafcfbec` |
| `CAUSALITY.json` | `6a14d4207500e5900630f302ffb99a0fd5918038c748f708b6ec6e5ab2dd1be8` |
| `CONFUSION.csv` | `27dc58d5928882a057d5bff7298e884335445941c854af77e8e7448faf9d082d` |
| `CONTROLS.csv` | `0dcff119d8313460647b45e9e10106379f1c324c1680aac59ed326ab3278b1a5` |
| `COUNTEREXAMPLES.csv` | `38b9f770ef317aba0e50e2681cde8e53827756c65a5d0840010513223f19db38` |
| `GPU_TEARDOWN.json` | `f7de0ca3e454dee32460b25584e49ae452c153fb6cb69dbf030774778d4e51e1` |
| `GUARD_IMPACT.csv` | `49e3b8579898fe286e5d747e82c4ecee143901cb1f1c1e50ce72a14fe2f32bc2` |
| `GUARD_TRUTH_TABLE.csv` | `32afc57dc6a3286d74d8d820b448cda8cd28ee0260543e253aa298b806cc5fea` |
| `HARDWARE.csv` | `fae83fd36c00f01da06473390f53ae36ca309f3122edea97e7426a9faa0c5527` |
| `LEDGER_EFFECTS.csv.gz` | `e5ee00fbe531a6f26f2d8e1b9b637019a1e51e6a757c4cbd37b0f891e1a91ca9` |
| `MEASUREMENTS.csv` | `2f6ef76ca735b50262e388acef4b2e33d0c06ae17db5a8c7504d59efaeb5d93c` |
| `MUTATIONS.json` | `55b2198fae87dd6a700fd3f396335a22fad88d09f5e5dfe4871a3b7c36e7cfe4` |
| `OPERATING_POINTS.csv` | `8f6d49d4bc35814c79cfe72efe6dead178f77c2069d9dbf1b5f3815f9eea1048` |
| `PAIRED.csv` | `56e3ae57d26a04e93116663cd8804d311439582ebe0fa288a6a996169e87cebd` |
| `README.md` | `f4a7d5362fa6d5116dadfaf6eda956c02d9c49c2782ca90b676e094dc1b05660` |
| `REPORT.md` | `1faf59c78a145790b946643e5e74eeb223975682b77453f337d601397aa64672` |
| `STAGE1_VERDICT.json` | `550cde90191c143170b4d909027ae5e6896390b5807b61c3dbd68dec7da1f949` |
| `mutate_study.py` | `9d2965f972e6b31e0aef86842c95f3122f2b9ab66f53a12ec19bfa8f6ea90df6` |
| `verify_study.py` | `9aa3637802ca9b9806725e4db7490eade8066606ea73eee471f755cffd1254e7` |
| `SHA256SUMS.txt` | (self-excluded) |

## Verification Results

### Staging (pre-push)

- `sha256sum -c SHA256SUMS.txt`: RC=0
- `verify_study.py` 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): RC=0,0,0; stderr=0,0,0; stdout byte-identical
- `mutate_study.py` 3x R4: RC=0,0,0; stderr=0,0,0; stdout byte-identical
- AST assert scan: 0 bare `assert` in all `.py` files
- WEIGHTS=0: 0 weight files (`.pt`/`.pth`/`.bin`/`.safetensors`/`.gguf`/`.onnx`/`.ckpt`/`.npz`/`.npy`)
- Leak scan (incl. `zgrep` on `.gz`): 0 hits for `/home/`, `shahid`, `ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-`, `K-0`, `CS-`, `AUDIT-`, `codex`, `claude`, `vibe`, `mistral`, `gemini`, `anthropic`, `openai`, em-dash, en-dash, `@`
- Vendor scan: 0 hits for `nvidia`, `rtx`, `torch`, `cuda`, `geforce`, `pytorch`, `cudnn`, `pynvml`, `amd`, `intel`
- apros gate `--dupes --strict` on `README.md`: 0 failures, 0 warnings
- apros gate `--dupes --strict` on `REPORT.md`: 0 failures, 0 warnings
- apros gate `--dupes --strict` on staged PR body: 0 failures, 0 warnings

### Fresh Clone (post-push)

- `sha256sum -c SHA256SUMS.txt`: RC=0
- `verify_study.py` 3x R4: RC=0,0,0; stderr=0,0,0; stdout byte-identical
  - Output: `PASS | 3 seeds | 2 batteries | 42,336 matched decisions | 7 arms | G1-G6 verified | SHORT_GATE_INFEASIBLE | WEIGHTS=0`
- `mutate_study.py` 3x R4: RC=0,0,0; stderr=0,0,0; stdout byte-identical
  - Mutation kill count: **41/41 killed, 0 survivors, 0 crashes**
- AST assert scan: 0 bare `assert`
- WEIGHTS=0: 0 weight files
- Leak scan (incl. `zgrep`): 0 hits
- Vendor scan: 0 hits
- apros gate `--dupes --strict` on `README.md`: 0 failures, 0 warnings
- apros gate `--dupes --strict` on `REPORT.md`: 0 failures, 0 warnings
- apros gate `--dupes --strict` on live PR body (fetched via `gh pr view`): 0 failures, 0 warnings

### Live PR Body

- Fetched via `gh pr view 108 --json body`: apros 0 failures, 0 warnings
- Final line: `Posted via an automated research workflow on behalf of ahrazzle.`

## Staging Directory Deletion

- `$HOME/.cache/pr_stage/kernels103_residual_adapter`: **DELETED**
- `$HOME/.cache/pr_stage/kernels103_residual_adapter_verify`: **DELETED**
- Both confirmed absent after deletion.

## Notes

- `GPU_TEARDOWN.json` was cleanly derived from the raw original: vendor name fields (`device`, `torch`) and internal hash fields (`encoder_close`, `encoder_open`, `registered`, timestamps) were omitted. All retained fields (`WEIGHTS`, `allocated_bytes`, `reserved_bytes`, `exit_code`, `post_mib`, `success`, `guard`, `frozen`, `offline`, `initial_bytes`, `fit_peak`) are verbatim from the raw original.
- `MUTATIONS.json` was regenerated from the standalone `mutate_study.py` output (41 mutations, 100% kill rate). The original workspace `MUTATIONS.json` (162 tests) referenced internal framework names in test descriptions and was not shipped.
- `ACTION_LABELS.csv` (16.4 MB) and `LEDGER_EFFECTS.csv` (13.2 MB) were gzipped to `.csv.gz` (2.8 MB and 0.87 MB respectively) to keep the PR compact.
- Internal workspace files (`PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `guard66.sh`, `BRIEF_*.md`, `*.log`, `audit66.py`, `run66.py`, `design66.py`, `evaluate66.py`, `models66.py`, `cpu66.py`, `diagnostics66.py`, `register66.py`, `release66.py`, `report66.py`, `tables66.py`, `telemetry66.py`, `T*.json.gz`, `validation_*.json.gz`, `controls_*.json.gz`, `paths_*.json.gz`, `NVML.json.gz`, `QUERIES.csv`, `REQUIRED_LINKS.csv`, `RETRIEVAL_BY_HOP.csv`, `TEMPLATES.csv`, `TIMINGS.json`, `VALIDATION.json`, `WORKER.json`, `WORKER.log`, `R4_PARITY.json`, `KERNELS_103_FOLLOWUP_DRAFT.md`, original `SHA256SUMS.txt`) were omitted per the self-containment rules.
