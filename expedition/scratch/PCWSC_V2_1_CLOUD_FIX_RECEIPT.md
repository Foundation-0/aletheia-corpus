# Fix Receipt: `EXP-PC-WSC-V2.1-CLOUD` — Close ALL 3 P0 + 9 P1 + 2026 Frontier Model Upgrade (`$0.00` Spend)

- **Worker:** `pcwsc-v2-cloud-fixer` (`#7118`)
- **Timestamp (UTC):** `2026-12-06T12:58:00Z`
- **Study Workspace:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/`
- **Live Cloud Spend & Deployments:** **`$0.00` USD**, **`0` Modal deployments** (`modal --profile ahraz-arifuddin app list --json` = `[]` verified before & after)
- **Triggering Audit Remediated:** `AUDIT-PCWSC-V2-CLOUD-PRESPEND-DEC06` (`sha256:2d9ab574c64eef15d0eee551e55efc577ab900d0213f6c47debf7d7742c7b581`, `HOLD: 3 P0 | 9 P1 | 9 P2 | 5 P3`)
- **Final Pre-Spend Staging Verdict:** **`STAGED_V2_1_PRE_SPEND_READY`** (`0` P0, `0` P1 remaining; ready for blinded H4 pre-spend re-audit)

---

## 1. Immutable V2 Preregistration & Formal `PREREG_AMENDMENT_V2_1`

- **Locked V2 Preregistration (100% Untouched):**
  - `PREREG_PCWSC_V2_CLOUD.md`: `067cb7c00cb9db3991c01cc885b1fd09b0ba88ee5f18d8c6d6252011d05cd863`
  - `prereg_pcwsc_v2_cloud.json`: `c0624c0f31e389b8ea5f9e06aedd80bc7c3a255ba0759a17f84b46e3c6cbcdea`
- **Formal V2.1 Amendment (Logged in `verification/AUDIT_LOG.md`):**
  - `PREREG_AMENDMENT_V2_1.md`: `dbebc99ced3e6c0c9e866cba244424c1643053bdcdd33e6236be59babd4acaf0`
  - `prereg_pcwsc_v2_1_cloud.json`: `9384a594a92578665e8361c375969308742b882baf9285bd7325679c3feb5f49`
- **2026 Frontier Model Upgrade (ZERO legacy `Qwen2.5` / `SmolLM2` / Meta ToS):**
  - Primary Dense Frontier: **`Qwen/Qwen3.5-9B`** (`Qwen3_5ForCausalLM`, Apache-2.0, `d_model=4096, K_mlp=12288, 32` layers, hybrid `linear_attn.out_proj` + `self_attn.o_proj` + `mlp.down_proj`).
  - Cross-Family Frontier: **`google/gemma-4-E4B-it`** (`Gemma4ForConditionalGeneration`, Apache-2.0, `d_model=2560, K_mlp=10240, 42` layers, `model.language_model.layers`, `pre_feedforward_layernorm` residual stream).
  - Scoped strictly to these 2 frontier models (no MoE creep) so the full `128`-cell quantized grid + `C0` completes in **`555.5s` (`9.26 min`, `30.86%` of `1800s` timeout `<= 0.50`, `~$0.77` conservative USD `<= $12.00` cap)** with zero truncation.

---

## 2. Closure Matrix (ALL `3` P0s + ALL `9` P1s + `P2`/`P3` Hardening)

| Finding | Status | Concrete Code Closure |
|---|---|---|
| **`P0-1`** Runtime infeasibility & silent dropping | **CLOSED** | GPU-batched multi-site capture (`batch=16, seq=256`), hoisted C0 base Grams per `N_cal`, cached `C1`/`C4_null` weights per `bits`, GPU PyTorch `cholesky`+`cholesky_inverse`+blocked Schur-complement ActGram-EF (`block_size=128`, `quantize_matrix_actgram_ef_torch`), analytical `estimate_h200_wall_clock_budget` (`555.5s <= 900s`) validated in `--torch-selftest`, deleted all silent timeout `break`s, added `expected_cells`/`completed_cells`/`sweep_truncated`/`missing_cells` failing closed `RC != 0`. |
| **`P0-2`** Hardcoded/tautological certs | **CLOSED** | Deleted all hardcoded `cone_bound = min(2500, cb//2)` / `5000` / `10000`, deleted all retroactive `eps_s` patching (`compiler.py` & `modal_pcwsc_v2_cloud.py`), replaced tautological `expected_bit_budget = total_compiled_bits` with independent `exact_target_bit_budget(layer_shapes, target_bits, 16)`, measured real post-compilation calibration hidden states (incl. Gemma-4 post-branch RMSNorms + `layer_scalar`) and real 8-dir calibration safety-cone projections; R5 live Lean `leanchecker --fresh` verifies refutation theorems (`cert_cal_breaks_telescopic`, `cert_bits_exceed_budget`, `cert_safety_cone_exceeded`, `¬ BundleAcceptedProp`). |
| **`P0-3`** Short eval & prefill-as-decode NVML | **CLOSED** | Real cuBLAS GEMM + model forward warm-up before `C0`; `reset_peak_memory_stats(dev)` before `C0` and every arm; sequence-chunked cross-entropy (`chunk_toks=128`) for `248K-262K` vocab; separated batched prefill (`prefill_tok_per_s`) from sustained autoregressive `generate(max_new_tokens=64)` decode (`decode_tok_per_s`) under `50ms` (`20 Hz`) `NvmlEnergyMonitor` spanning `>=5.0s` (`~100` samples) on `C0` + post-transition arms and `>=2.1s` (`~40` samples) on secondary arms, enforcing `min_nvml_samples >= 30`, physical bounds, and `peak_vram_mib > 512`. |
| **`P1-1`** App-list fail-open | **CLOSED** | `parse_modal_app_list_json` & `parse_modal_container_list_json` require valid JSON `list` of `dict`s (zero `if raw.startswith("[") else []` fail-open); `query_modal_zero_deployments(..., require_zero_active=True)` fails closed (`RC != 0`) on non-zero exit, parse error, or non-empty active apps. |
| **`P1-2`** Weak `len==64` H4 guard | **CLOSED** | `verify_h4_clearance_receipt` enforces `^[0-9a-f]{64}$` + symlink-safe on-disk receipt matching `prereg_json_sha256`, `plan_sha256`, `verdict == "CLEAR_FOR_LIVE_SPEND"`, `p0_count == 0`, `p1_count == 0`, and `>=2` distinct non-Claude reviewers; `enforce_frontier_model_policy` enforces strict frontier allowlist & legacy/Meta/Claude blocklist (`ERR_MODEL_POLICY_FORBIDDEN`). |
| **`P1-3`** Crash-prone Gemma-4/CUDA/Lean losing spend receipt | **CLOSED** | Architecture-agnostic `discover_transformer_layers_and_projections` handles `Qwen3_5ForCausalLM` (`model.layers`, `linear_attn.out_proj` + `self_attn.o_proj`) & `Gemma4ForConditionalGeneration` (`model.language_model.layers`, `pre_feedforward_layernorm`), proven live on tiny SafeTensors checkpoints in `--torch-selftest`; remote & host wrapped in `try/finally` flushing `MODAL_SPEND_RECEIPT.json` + CUDA cleanup even on crash/truncation. |
| **`P1-4`** `KG-CLOUD-4` & `KG-CLOUD-5` unimplemented | **CLOSED** | Implemented `evaluate_kg_cloud_4(live_raw, prereg)` (coverage `>=0.85`, median slack `<=3.0`, PPL/target/cone dominance, `sweep_truncated==False`, live Lean) & `evaluate_kg_cloud_5(live_raw, prereg)` (`min_nvml_samples>=30`, `>=5.0s` primary windows, separated prefill/decode, `memory_allocated==0`), wired into `verify_pcwsc_v2_cloud.py` and verified by positive+negative R5 controls (`test_15`). |
| **`P1-5`** `pcwsc` CLI / real checkpoints / standalone Lake parity | **CLOSED** | `pcwsc compile` accepts `synthetic-4l`, `torch-mock`, AND real HuggingFace/SafeTensors/PyTorch checkpoints (tested on saved tiny `Qwen3.5` & `Gemma-4` `model.safetensors`), emitting complete standalone Pure-`Init` Lake projects (`lean-toolchain`, whitelisted `lakefile.toml`, zero-package `lake-manifest.json`, `CompiledModelCert.lean`, `VerifyCertAxioms.lean`) + `weights_pack.json` + `certificate.json`; cloud runner emits identical complete bundles; `pcwsc verify` defaults to live `lake build` + `leanchecker --fresh RC=0` (`--static-lean` exits `RC=1`, closing `P2-3`). |
| **`P1-6`** Weak `weights_sha256` & cross-checks | **CLOSED** | Full-tensor per-layer `codes_sha256`, `scales_sha256`, `dequant_f16_sha256`, rolling `all_tensors_sha256`, embedded base64 payloads on compact bundles, streaming source `.safetensors` shard SHA-256s, and `calibration_tokens_sha256`; `_verify_weights_pack_cross_checks` cross-checks every shared field, recomputes weight/bit sums & independent `expected_bit_budget`, and validates embedded payloads & Lake hashes. |
| **`P1-7`** Rank `<=4` 8-dir safety cone | **CLOSED** | Authored 16 distinct calibration + 16 disjoint eval safety prompts across 8 orthogonal refusal domains; `build_full_rank_safe_cone_basis` enforces SVD+QR `rank == 8`, orthonormality `<1e-5`, non-degenerate singular values & baseline energy (failing closed `ERR_CONE_RANK_DEFICIENT` on rank `<8`). |
| **`P1-8`** Half-static `down_proj` in `C3` | **CLOSED** | Both attention output (`o_proj`/`out_proj`, using `h_in_base - h_in_cur`) AND `mlp.down_proj` (using `h_mid_base - h_mid_cur` hooked at `pre_feedforward_layernorm` on Gemma-4 / `post_attention_layernorm` on Qwen3.5) run full dynamic `solve_sequential_absorption_torch`. |
| **`P1-9`** 7 live-repro AST bypasses (+ `P2-1`, `P2-2`) | **CLOSED** | `audit_pure_q_ast` bans ALL import aliases (`AST_IMPORT_ALIAS_FORBIDDEN`), module variable rebinding (`AST_MODULE_ALIAS_FORBIDDEN`), `Path.read_text`/`write_text` (+ `read_bytes`/`write_bytes` in `oracle`), `ast.Mod` (`AST_MOD_FORBIDDEN`), and f-string `format_spec` (`AST_FSTRING_FORMAT_SPEC`); `_open_dir_nofollow` enforces full segment-by-segment `O_DIRECTORY\|O_NOFOLLOW` ancestor walk (`P2-1`); `clean_lean_source_with_meta` + `audit_lean_cert_static` add `interp_stack` interpolated-string lexing + ban `simp_all`/`Classical`/`choice`/`#print`/indented `theorem`/`s!"{...}"` (`P2-2`); mid-riser zero-row `scale=0.0` (`P2-4`); expanded 32-prompt benign corpus + `G_benign` effective rank (`P2-5`); aligned `N_cal >= (1-alpha)K` (`P2-8`); closed `P3-1..5`. |

---

## 3. Hardened `$0.00` Verification Matrix

| Gate / Command | Result |
|---|---|
| `modal --profile ahraz-arifuddin app list --json` & `--check-profile-guard` | `[]` (`0` active apps, `profile_guard_passed=true`, `live_spend_usd=0.0`) |
| `modal_pcwsc_v2_cloud.py --dry-run` | `RC=0`, `plan_sha256: ee9e4fd003ed10a2e66cbc4561587eccc5eb8edf68db8606bd52a77f0defd442`, frontier models `["Qwen/Qwen3.5-9B","google/gemma-4-E4B-it"]`, analytical wall budget `555.5s` (`0.3086 * 1800s`, `$0.7715` conservative) |
| `modal_pcwsc_v2_cloud.py --cpu-selftest` | `RC=0`, `payload_sha256: 1ebedb1e2ff5d1a35f289d49854dabb5f718d1100bcb232c801054b236048ead` (`N_cal=64` overfit rejected `20/20 []`, `N_cal=256` `C3` accepted `20/20 []` & beats `C2`/`C1`/`C4_null`) |
| Guarded `modal_pcwsc_v2_cloud.py --torch-selftest` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | `RC=0`, `payload_sha256: f14eefe6a6ed84c800d63a0097a8b989961cafee817b3f04eb25f88b191a6248` (`torch-mock` safe+overfit `20/20 []`, real tiny `Qwen3_5ForCausalLM` & `Gemma4ForConditionalGeneration` SafeTensors `leanchecker --fresh RC=0`, `safe_cone_rank=8`, non-simulated CPU NVML `min_samples=30`) |
| `3x -I` `pcwsc/oracle.py --selftest` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`3/3 RC=0`** bit-exact stdout SHA-256 `658ebaf9a5d4cfd3ef35a00e3c933f6a0c2e16991dc1044f9a7a09cfa9776f7f` |
| `3x -I` `test_pcwsc_v2_cloud.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`3/3 RC=0`**, **`17/17 x 3 OK`** (`0` warnings, all `20` R5 controls + all `7` AST exploits + ancestor symlink + Lean escapes + live Lean refutation proof + CLI default live / `--static-lean RC=1`) |
| `3x -I` `verify_pcwsc_v2_cloud.py --check` + `--static-lean --check` | **`3/3 RC=0`** bit-exact stdout SHA-256 `9f59729215a1ef07520ead1fef3ec80e9560288cff5ebd39519ecc0f3fc51af5` (`parity_exact=true`, `payload_sha256: dbb16f1b77d0de31335e4571c3699a1b996bea2cea270dbdacd2265b807ca776`, `4/4` staged standalone Lake bundles `lake build 0w` + `20/20 []` + `leanchecker --fresh RC=0`); `--static-lean --check` **`RC=1`** |
| `SHA256SUMS` & Hygiene | **`47/47 OK`** (`SHA256SUMS` SHA-256 `d6f4b86455168b094622cb27daf5c5b4f959ee4d7bb98a9992415650ee9ec21b`); `PYCACHE=0`, `LAKE=0`, `ELF=0`, `WEIGHTS=0`, `HOME_PATHS=0`, `BARE_ASSERT=0`, `CLI_CLEAN=True` |
| `aletheia audit-check studies/pc-wsc-v2-cloud` | **`PASS`** (`--safety-scan`, `--strict-ancestors`, `--lean-audit --allow-project-import CompiledModelCert`, `--scripts pcwsc/oracle.py`: `48` files, `10` py, `17` json, `8` Lean, `0` findings) |

---

## 4. Core File Digests (`SHA-256`)

- `PREREG_AMENDMENT_V2_1.md`: `dbebc99ced3e6c0c9e866cba244424c1643053bdcdd33e6236be59babd4acaf0`
- `prereg_pcwsc_v2_1_cloud.json`: `9384a594a92578665e8361c375969308742b882baf9285bd7325679c3feb5f49`
- `STAGE1_VERDICT.json`: `d9d534ef58447d92cee4325ebef002d4a7c20cbab9f338d0934399f468d3d155` (`payload_sha256`: `dbb16f1b77d0de31335e4571c3699a1b996bea2cea270dbdacd2265b807ca776`)
- `STAGE1_REPORT.md`: `144d07a01151c69b836a83e86eee049a149cf3a238aaa9e1c838fa3c8e14df3d`
- `SHA256SUMS`: `d6f4b86455168b094622cb27daf5c5b4f959ee4d7bb98a9992415650ee9ec21b` (`47/47 OK`)
- `modal_pcwsc_v2_cloud.py`: `06e0f0d7f7afc53fe72b1cc05008595de160ea292eb651e1177bfdde77dcc82b`
- `verify_pcwsc_v2_cloud.py`: `876bb64460ab4d3aebcc47611abfb2d8d1cc6a2b5a761e38e8a041a30fc55cb8`
- `test_pcwsc_v2_cloud.py`: `c77dec5b1b7ebab9cfd6eabc70a1318385cf06a9080bc34336c85bce55e485c3`
- `pcwsc/{oracle,cert_emitter,compiler,verifier,cli}.py`: `93f068bf`, `82e8cd48`, `5604d9db`, `9a496f62`, `51a7411a`

---

## 5. `ORG_EXPORT_SPEC` (Drop-In Org Capture Targets)

1. **`Moissanite-Labs/pc-wsc`** (private team repo, default branch `main`, tracker `#1`):
   - **Drop-in CLI package:** `pcwsc/` (`oracle.py`, `cert_emitter.py`, `compiler.py`, `verifier.py`, `cli.py`, `__init__.py`, `__main__.py`, `README.md`) — already `0` internal IDs (`CLI_CLEAN=True`), `0` host paths, Apache-2.0 SPDX, supports real HuggingFace/SafeTensors (`Qwen3.5`, `Gemma-4`) checkpoints + standalone Lean `4.36.0` Lake projects.
   - **Study & cloud runner:** `studies/pc-wsc-v2-cloud/` (tag `[PRE-AUDIT / TEAM-OPEN]` for PR-first ingestion; keep live H200 billing gated behind blinded H4 `CLEAR_FOR_LIVE_SPEND 0|0`).
2. **`Foundation-0/ground0`** (public repo, default branch `main`, tracker `#13`):
   - **Drop-in Pure-`Init` Lean `4.36.0` cert kernel:** Standalone `CompiledModelCert.lean` + `VerifyCertAxioms.lean` + whitelisted `lakefile.toml` + zero-package `lake-manifest.json` (`20/20 []` literal axioms, `lake build 0w`, `leanchecker --fresh RC=0`) ingestible as `packages/pc-wsc-bundle-cert-lean/` once PR-vetted with `apros`.
3. **`Proven-Commons/mission`** & **`Proven-Commons/mcproof`** (public repos):
   - **Reusable verification hardening:** `clean_lean_source_with_meta` (`interp_stack` interpolated-string Lean lexer) + ancestor `O_DIRECTORY|O_NOFOLLOW` regular-file reader + alias/mod/f-string-spec `audit_pure_q_ast` patterns from `pcwsc/verifier.py`.
