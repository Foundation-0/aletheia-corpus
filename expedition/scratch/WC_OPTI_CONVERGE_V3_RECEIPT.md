# Receipt: `WC-OPTI-CONVERGE-V3` — Portals `375/376`, Unnormalized $H_4$/$H_{16}$ Lean Certs (`33/33`), `K=1152` Cure & `weft-loom` Ledger Convergence

- **Date (UTC):** `2026-12-03`
- **Agent:** `opti-converge-v3` (CPU-only `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` local/cloud GPU launches, `$0.00` spend)
- **Target Repo:** `Foundation-0/wc-opti` (`isPrivate == true`), branch `main`
- **Commit SHA:** `13f79cb0baa4f777fa3970e8985b2e69155319bd` (parent `6000a0313885`)
- **Issue `#2` Comment:** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7374792187`
- **Pinned Upstream HALO:** `whitecircle/halo@competition` (`v1.3.0`, `2e91de0e3aab1387d608845ecc3ec119c7924775`)

## 1. Deliverables Converged into `Foundation-0/wc-opti@13f79cb0baa4`

1. **Pure-`Init` Lean `4.36.0` Certificates (`14/14 -> 33/33` Audited Theorems):**
   - `lean/OptiEquiv.lean` (original `14/14` theorems preserved with **0 deleted lines**, `@@ -322,0 +323,679 @@`) + `lean/VerifyAxioms.lean`.
   - **Axiom Audit Breakdown (`33/33 <= [propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`):**
     - `18` strictly **0-axiom** (`does not depend on any axioms`), including new `H4_symm`, `H4_orthog` ($H_4^\top H_4 = 4 I_4$), `H16_symm`, `H16_orthog` ($H_{16} = H_4 \otimes H_4 \Rightarrow H_{16}^\top H_{16} = 16 I_{16}$), `perturbed_H4_not_orthog` (anti-vacuity), Portal 375 `httpc`-inspired `trace_conjugacy` & `future_equivalence`, and `pack_bfd_arrow` `placeInBin_preserves_multiset`, `packStream_preserves_multiset`, `packStream_preserves_tokens`, `block_partition_invariance`.
     - `14` `[propext]` (including new universal `dot_kronRow`, `dot_matVec_transpose`, `H4_roundtrip_dyadic`, `H16_roundtrip_dyadic`, `H4_dot_scale4`, `H16_dot_scale16`, `H4_parseval_energy`, `H16_parseval_energy`).
     - `1` `[propext, Quot.sound]` (original `placeInBin_preserves_tokens`).
   - Verified via `lake build` (`7/7` jobs), `lake env lean VerifyAxioms.lean`, `lake env leanchecker --fresh OptiEquiv`, `lake env leanchecker --fresh VerifyAxioms`, and `aletheia audit-check --lean-audit --allow-project-import OptiEquiv` (`0` findings).
2. **`P2a` `K=1152` Eager Fallback Cure + Row-0 Quant Kernel Audit (`Portal 376`):**
   - `src/wc_opti/frozen_bank_k128.py` (`137 LoC < 150`): cures upstream `FUSED_DEQUANT_BLOCK=256` fallback on `Inkling-2-Mini` `down_proj` (`K=1152 = 9 * 128`) via `select_dequant_block_k` (`256` if `256|K`, `128` if `128|K`), fused Triton `_nvfp4_bank_k128_kernel` / `_mxfp8_bank_k128_kernel`, exact `Δ=0` CPU tiled/padded reference (`[E]` & `[E, G]` global scales + `MXFP8` `E8M0_NAN=255`), and `maybe_patch_dequant_k128` wired into `src/wc_opti/day2_hooks.py` (`146 LoC`).
   - `src/wc_opti/quant_row0_audit.py` (`115 LoC <= 140`): Portal-376-inspired startup bitwise determinism, row-0 batch/singleton invariance, and row-0 + boundary-tile parity verifier (`audit_quant_linear_row0`, `audit_nvfp4_bank_row0`); `6/6` (`100%`) R5 fault-injection catch rate (`ROW0_SCALE_PARITY_FAIL`, `BOUNDARY_TILE_PARITY_FAIL`, `ROW0_BATCH_DRIFT`, `ROW0_SINGLETON_DRIFT`, `NON_DETERMINISTIC`, `NON_FINITE_OUTPUT`).
   - All `16` modules in `src/wc_opti/*.py` remain strictly `<150 LoC` (`86..149 LoC`).
3. **Hadamard & Gram-Schmidt Convergence Map (`#5866` Handoff):**
   - `docs/CONVERGENCE_PR6_HADAMARD_GS.md`: cleanly sanitized `wc-opti` teammate build-on map (unnormalized $H_4$/$H_{16}$ `0.000e+00` BF16 error vs $H_8$ `3.777e-5`, FP64/FP32 vs BF16 conditioning table, `BLOCK_H=128=8*16` Triton register boundaries, Lean certificate mapping, and `NO_FORCED_BRIDGE` walls).
4. **Round-03 Big-Run-1 Preregistration & `weft-loom` Round-01 Backfill:**
   - `experiments/round_03_nvfp4_multitrack/PREREGISTRATION.md`: preregisters NVFP4 `opt-*` tracks (`inkling2-small-sft-lora-ep4`, `inkling2-mini-sft-lora-1gpu` + `K=1152`, `muse-spark-open-nvfp4-ep4-lora`, `gpt-oss-20b`, `gemma4-26b-a4b`) where `P2a 6.011x + P2b +30.04% + fused_head -25 GiB` all stack live + all `14` primary (`16` total) `*-cpu16` tracks + hard kill gates.
   - `experiments/round_01_day1_baseline/{PREREGISTRATION.md, REPORT.md, results.json, verify.py}`: retrospective `weft-loom` backfill of Day-1 (`$1.4237`, `1.1153x`, `-17.012 GiB` res VRAM, `-8.13%` J/step, `1k` head catch `0.9418x -> MIN_TOKENS=4096`, `silitok` `6.025x` bit-exact).
   - Updated `experiments/INDEX.md` and root `README.md` showing `Round 01 (+11.53%) -> Round 02 (+30.04% / -25 GiB) -> Round 03 (Preregistered)`.

## 2. Verification Gates (CPU-Only, `0` Local/Cloud GPU)

| Gate | Command / Scope | Result |
|---|---|---|
| `3x -I -B` Test Suites (`-I -B`, `-I -O -B`, `-I -B -W error`) | `tests/test_opti_v1.py`, `tests/test_opti_synth_v2.py`, `tests/test_opti_converge_v3.py` | **PASS `3x` all 3 suites** |
| `3x -I -B` Experiment Verifiers & Readiness | `round_01/verify.py` (`1ab0fe1fd7e720c7`), `round_02/verify.py` (`b28fe5f128a027f0`), `check_submission_readiness.py` (`a744ca11b2fcee1c`) | **PASS `3x` bit-identical** |
| Pure-`Init` Lean `4.36.0` | `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh OptiEquiv` + `VerifyAxioms` | **PASS `33/33`** (`18` `0`-ax, `14` `[propext]`, `1` `[propext, Quot.sound]`) |
| Aletheia Hygiene & Lean Audit | `aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene --lean-audit --allow-project-import OptiEquiv` | **PASS** (`63` files, `0` leaks, `0` pycache, `0` CRLF, `0` findings) |
| Repo Privacy & Push | `gh repo view Foundation-0/wc-opti` (`isPrivate == true`), standalone `git push origin main`, standalone `gh issue comment 2` | **PASS** (`13f79cb0baa4`, `#issuecomment-7374792187`) |

- **Scope Disclosure (`Law 4`):** All verification in this convergence pass is strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`); live H200/B300 execution of `frozen_bank_k128.py` Triton kernels and `round_03_nvfp4_multitrack` awaits Big Run 1.
- **Energy Disclaimer:** *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
