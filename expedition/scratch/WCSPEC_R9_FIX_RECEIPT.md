# `wc-spec` R9 Surgical Fix Receipt (`HALO OrthTriad`)

- **Worker:** `fix-wcspec-r9` (Swarm `#6642`)
- **Date (UTC):** `2026-12-05T13:13:55Z`
- **Status:** **`ALL_WCSPEC_R8_BLOCKERS_AND_P2S_CLOSED`** (`$0.00` spend, `0` Modal calls, `0` secrets logged, `H4` `0`-Claude)
- **Repository & Commit:** `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 7eb8eabfda5b8896c856196fb4e4bb6c2ed1e1c4`, `8` files `+390/-85`, `dirty=0`)
- **Isolation Confirmed:** `wc-opti` untouched by this worker; `wc-showcase#1` untouched (`main @ c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, `dirty=0`).

## 1. Closed Findings (`2 P0 + 2 P1 + wc-spec P2s` from `AUDIT_HALO_ORTHTRIAD_R8_DEC05.md`)

| Finding | Target | Fix & Verification |
| :--- | :--- | :--- |
| **`P0-1`** | `experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml` | Removed `eval_dataset:` block; set `test_size: 0.1`; removed `freeze_vision_tower: true` adapter conflict (`halo/entrypoints/data_setup.py:374`); verified via real HALO `v1.3.0` `HaloArgumentParser(allow_extra_keys=False)` & `halo.cli --dry_run`. |
| **`P0-2`** | `experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml` | Removed `eval_dataset:`; set `test_size: 0.1`; verified via real HALO `v1.3.0` `HaloArgumentParser(allow_extra_keys=False)` & `halo.cli --dry_run`. |
| **`P1-1`** | `scripts/launch_meta_ft_orthtriad.py` | Enforced shared `validate_halo_yaml_schema` (`ERR_FORBIDDEN_HALO_YAML_KEY` on `eval_dataset:`, `ERR_HALO_TEST_SIZE_MISSING` on missing/invalid `test_size`, `ERR_HALO_CONFLICTING_VISION_PEFT`), removed `eval_dataset` from `materialize_resolved_recipe_yaml`, and added `verify_staged_yaml_with_halo_parser` running real `HaloArgumentParser(allow_extra_keys=False)` (`ERR_HALO_PARSER_REJECTED`). |
| **`P1-2`** | `scripts/stage_meta_dec9_dryrun.py` | Added shared quote-aware `_split_yaml_inline_comment`, `validate_halo_yaml_schema`, and `dataset:`-only `_extract_yaml_dataset_paths`; regenerated `results/STAGE_DRYRUN_META_DEC9.json`. |
| **`P2-4` / `P2-6`** | `halo_ft_meta/*.yaml`, `STAGE_DRYRUN_META_DEC9.json` | Switched `dpo_muse_glimmer_30b.yaml` & `offline_grpo_muse_glimmer_30b.yaml` to 1x H200 (`141 GB` HBM, `$5.20`/`$5.50`) LoRA (`use_peft: true`, `lora_r: 32`, `lora_alpha: 64`, `language_model` regex); documented `test_size: 0.1` internal split vs frozen `*_eval.jsonl` (`113` rows) across YAML headers & dry-run/launch receipts (`eval_split_policy`). |
| **R5 Tests** | `tests/test_orthtriad_oracle_lock.py` | Added `test_r9_all_three_ft_meta_yamls_halo_v130_parser_and_fail_closed_guards` verifying all 3 YAMLs pass real `HaloArgumentParser(allow_extra_keys=False)` and fail-closed rejection (`ERR_FORBIDDEN_HALO_YAML_KEY`, `ERR_HALO_TEST_SIZE_MISSING`, `ERR_HALO_CONFLICTING_VISION_PEFT`, `ERR_HALO_PARSER_REJECTED`) across launcher, materializer, dry-run receipt builder, and `HaloArgumentParser`. |

## 2. Verification Gates & Pinned File Digests (`$0.00` Spend)

| Gate | Outcome | Verified SHA-256 |
| :--- | :--- | :--- |
| **`test_orthtriad_oracle_lock.py` (`3x -I`)** | `13/13 OK` (`-I -B`, `-I -O -B`, `-I -B -W error`) | — |
| **`test_firewall_scale.py` (`3x -I`)** | `6/6 PASS` (`3x` bit-exact) | `245eee93766a53100fd1aa4673145da8934ea568b0a35ab9bf0784f081c4aecc` |
| **`pytest -q -p no:cacheprovider`** | `19 passed in 19.90s` (`PYTHONDONTWRITEBYTECODE=1`) | — |
| **`verify_meta_firewall_scale.py --check` (`3x -I`)** | `PASS` (`66/66` `SHA256SUMS`, `10/10` raw codec) | `7b4e3293605726ad6cbfe0382e1f288025a58f645da8a55e03f534b0a163ad29` |
| **`stage_meta_dec9_dryrun.py --dry-run` (`3x -I`)** | `PASS` (`3x` bit-exact == `STAGE_DRYRUN_META_DEC9.json`) | `f53ddd385a8f69c82bae65c4edac98386305558f70a11dbb4f101d5c249eda71` |
| **`launch_meta_ft_orthtriad.py --dry-run` (`3x -I`)** | `PASS` (`sft` / `dpo` / `grpo` w/ `HaloArgumentParser`) | `97eb7699...` / `d78937c5...` / `744185dc...` |
| **`verify_orthtriad_oracle_lock.py --check`** | `PASS` (`Lean 4.36.0` `38/38 []`, `leanchecker_fresh_rc=0`, `30/30` R5) | `8ac3ce4f51d680530f8295a553ed0cf865821cdacdb7b63d24849fedf33d4d96` |
| **`halo.cli launch ... --dry_run`** | `3/3 RC=0` (`sft`, `preference/dpo`, `grpo/offline`) | — |
| **`aletheia audit-check` (`wc-spec`)** | `PASS` (`352` files, `PYCACHE/LAKE/WEIGHTS=0`, `dirty=0`) | — |

- **Modified File SHA-256s:**
  - `experiments/meta_sam31_firewall_scale/halo_ft_meta/sft_lora_muse_glimmer_30b.yaml`: `6212ca473530d960da43b2c8d1888206483e435e58edc75a89dcf9c3600f8f53`
  - `experiments/meta_sam31_firewall_scale/halo_ft_meta/dpo_muse_glimmer_30b.yaml`: `f2bcb9f3ad0e047471c0630412789ed884cdee31f1aa08b2d098c99e40d62c41`
  - `experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_muse_glimmer_30b.yaml`: `a383f52931d60e3643e7bfc1c2e195a299b414fe140b613747982dd9f6a4520c`
  - `experiments/meta_sam31_firewall_scale/SHA256SUMS`: `d01aa7f8e23472bc489250994da96264211c28dd9f4389ad15ad3205c86a8881`
  - `scripts/launch_meta_ft_orthtriad.py`: `4027f747623e708d1ceb2a84a98375053f3c48584e617428c635e57a732d735d`
  - `scripts/stage_meta_dec9_dryrun.py`: `aa4c90277587faf9f0699947095ef494a187479893d581fc3a2ac1fc58fc8724`
  - `results/STAGE_DRYRUN_META_DEC9.json`: `f53ddd385a8f69c82bae65c4edac98386305558f70a11dbb4f101d5c249eda71`
  - `tests/test_orthtriad_oracle_lock.py`: `1d028820773b6fbca4f65dac7b22f2b2e5f951b8e78dca2e535b0a4586512e54`
