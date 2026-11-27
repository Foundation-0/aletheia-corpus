# Track S182e (`EXP-Q79`) Stage-1 Abort & Partial Discovery Receipt

- **Status:** `ABORTED_AT_TEARDOWN` (1-Pass Live-GPU Budget Honored; Opt 1 approved at `#4565`, no 2nd GPU pass executed)
- **Track / Prereg:** `TRACK-S182E` / `PREREG-W22-SILIQWEN-FLAGSHIP` (`d11a0e10fcc6f9b0df67f8752e5526ddfdc45efbd3ea2c844b875ad73b4e4435`, pre-run amended from `a304f3ba...` `600.0s -> 720.0s` per `#4562`)
- **Staged Artifact (`upload_authorized=false`):** `$HOME/hf-releases/staging-siliqwen-1.0-flagship/` (`siliquant_dequant.py verify` `PASS`, `0` SECDED syndromes, `14/14` receipt files verified)
- **Energy Claim:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED`

## 1. Exact Teardown Failure & Infra Root Causes

1. **L2696 `nvidia-smi`-inside-Python Teardown Abort:**
   - Single guarded `--run-live-gpu` pass (`task-131`, `~763s` total wall clock) executed all 6 arms (`F0`, `F1`, `F1b`, `F2`, `F3`, `F3b`), staged `$HOME/hf-releases/staging-siliqwen-1.0-flagship/`, reloaded `SiliquantForCausalLM` on GPU, and passed `verify_all_syndromes()` (`0` errors) + `tie_word_embeddings=True` + reload parity.
   - `s182e_siliqwen_flagship.py` L2695-2696 then raised `S182eFailure: [POST_VRAM] 257.0 MiB > 50.0` BEFORE writing `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` because `s182c._gpu_mem_used_mib()` queried `nvidia-smi` while the active PyTorch CUDA process still held its `~255 MiB` CUDA driver context (`+2 MiB` display = `257.0 MiB`). Immediately upon process exit, `nvidia-smi` returned `2 MiB` (`<= 50.0 MiB`).
   - Because L2696 aborted before L2755, in-RAM metrics for `F0`, `F1`, `F2` (3 seeds), and `F3` (seeds `1752`, `1753`) plus exact `peak_vram_mib` and `gpu_wall_s` were not persisted to `STAGE1_VERDICT.json`.
2. **L2203 Redundant Tied `lm_head.weight` Save (`+445.13 MiB`):**
   - `export_flagship_release` L2203 wrote `state_dict["lm_head.weight"] = state_dict["model.embed_tokens.weight"].clone().contiguous()`, saving an extra `466,747,392 B` (`~445.13 MiB`) tensor in `model.safetensors` (`1,791,659,039 B` vs shipped anchor `1,319,757,780 B`).
3. **Effective BPW Above `5.215` Cap (`5.237 bpw`):**
   - `G1..G4` gauged weights + `colscale_fp32_bits` + `perm_in` yielded `857,686,415` packed bytes across `1,310,195,712` quantized weights (`effective_packed_bpw = 5.237 > 5.215` PREREG cap, `0` SECDED syndrome errors across `81,887,232` `A_16` blocks).

## 2. Verified On-Disk Empirical Findings (`STAGE_RELEASE_DIR`)

1. **`F1b_QuadLPT_G1G4_CliffL0L27` Step-0 Breakthrough (`+0.1801 bpw`, `0` ES steps):**
   - Replacing `L0` and `L27` (`14` matrices) with block-32 MXFP8 (`8.25 bpw`) atop `F1_QuadLPT_G1G4_Base` (`siliqwen_cliff_l0l27_ablation_manifest.json`) achieved:
     - **`wt2_test_ppl = 13.98643`** (`wt2_test_nll = 2.63809`) — **beats shipped `F0` anchor (`14.0448` / `2.64225`) before Step 1!**
     - **`ood_gsm8k_gold_nll = 0.62831`**, **`ood_gsm8k_direct_pass1 = 0.09375`** (`6/64`) — **strongly beats `F0` (`0.64160` / `0.078125`)!**
     - `countdown_test_gt_nll = 0.54155`, `countdown_test_pass1 = 0.0625` (`8/128`).
2. **`F3_SiliQwen10_16step_Full` Seed `1751` Reverted to `best_step=0`:**
   - Staged `F3` winner (`best_f3_seed = 1751` in `siliquant_verification_receipt.json`) recorded `countdown_test_gt_nll = 0.53886` (`> 0.45` `KG-SQ3` target).
   - Post-ES cliff ablation `F3b_SiliQwen10_CliffL0L27` (`countdown_test_gt_nll = 0.5415507555007935`, `countdown_test_pass1 = 0.0625`, `ood_gsm8k_gold_nll = 0.6283050179481506`, `ood_gsm8k_direct_pass1 = 0.09375`, `wt2_test_nll = 2.6380877941846848`, `wt2_test_ppl = 13.986433081838626`) matches `F1b` within `1.19e-7` CD NLL and `2.38e-7` GSM NLL (`bfloat16` rounding noise), proving `F3` seed `1751` reverted completely to `best_step = 0` (`F3 == F1`).

## 3. Verified SHA-256 Receipts & Next-Wave Checklist (`S182e-R1`)

- `$HOME/Projects/expedition/track-s182e-siliqwen-flagship/PREREG_W22_SILIQWEN_FLAGSHIP.json`: `d11a0e10fcc6f9b0df67f8752e5526ddfdc45efbd3ea2c844b875ad73b4e4435`
- `$HOME/Projects/expedition/track-s182e-siliqwen-flagship/s182e_siliqwen_flagship.py`: `0a7cf7a6ea19d9bbc46f3e8c9a3da388c7ed751b9fb90bfe6aed5aa091a5d3ac`
- `$HOME/Projects/expedition/track-s182e-siliqwen-flagship/test_s182e_stage1.py`: `063c9b8897fa1e048d2cb36edc7c66f5504a77222dc347b078b4898ae3b411f9`
- `$HOME/hf-releases/staging-siliqwen-1.0-flagship/model.safetensors`: `64a99fc754ed5a7dcca6f96d83f7bd063496d97024d8ec3329aad2f1b2042670`
- `$HOME/hf-releases/staging-siliqwen-1.0-flagship/siliquant_verification_receipt.json`: `4f10107ecb38bff5966c68b79dae885a69c465d400da311ef49d85fecd0d30dd`
- `$HOME/hf-releases/staging-siliqwen-1.0-flagship/siliqwen_cliff_l0l27_ablation_manifest.json`: `65c2e3ab9356a6a1a87697c6f93ac624a5f080bc29627640230415c23f20286e`
- **Follow-up fixes for `S182e-R1`:** (1) check `torch.cuda.memory_allocated` inside Python and `nvidia-smi` externally post-exit; (2) omit redundant `lm_head.weight` from `model.safetensors` when `tie_word_embeddings=True`; (3) diagnose why `F3` reverted to `best_step=0` under the balanced GSM/WT2-val clamp; (4) tune `s182e` wall-clock (`~750s -> <=720s`) and overflow budget (`5.237 -> <=5.215 bpw`) in a fresh preregistered wave.
