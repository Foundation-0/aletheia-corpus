# EXP-LPI58-GPU Strike B Launch Receipt (`2026-12-13`)

- **Job ID:** `6b1e504283f78225c4a23b9c` (`exp-lpi58-gpu-strike-b-v2`; supersedes v1 `6b1e4f9283f78225c4a23b57` which exited `1` in `from_pretrained` before Stage B0 on callable `hub_kernels._kernels_enabled` in `transformers==5.27.1`, `~$0.10`).
- **Job URL:** `https://huggingface.co/jobs/ahrazzle/6b1e504283f78225c4a23b9c`
- **Hardware & Cap:** `1x h200` (`$5.00/hr`, `--timeout 90m`, `--max-wall-mins 80`, hard cap `<= $7.50`), `pytorch/pytorch:2.6.0-cuda12.4-cudnn9-devel`, `USE_HUB_KERNELS=0`, `H4` `0`-Claude, `WEIGHTS=0`, `WC_PRIV=0`.
- **Preregistration:** `$HOME/Projects/expedition/scratch/PREREG_LPI58_GPU_STRIKEB_DEC13.json` (`sha256:6b53f51ab33586e19c43a2567b3c624ae61600164fc36302e67ca83d6c6858fa`; logged in `verification/AUDIT_LOG.md` as `PREREG-LPI58-GPU-STRIKEB-DEC13` + `-R1`).
- **Script:** `$HOME/Projects/expedition/scratch/run_lpi58_qwen4_genjutsu_strikeB.py` (`sha256:3a32cfe018d991af5bdcb7383d03ccb1fc5f9fb0fbf6b3cf74373ba5fd2d88e1`; uploaded to `hf://buckets/ahrazzle/jobs-artifacts/lpi58_gpu/run_lpi58_qwen4_genjutsu_strikeB.py`).
- **Receipt Bucket:** `hf://buckets/ahrazzle/jobs-artifacts/lpi58_gpu/strikeB_receipts/` (`strikeB_stage_0.json` `3,646 B` already flushed at `+76.4s`).
- **Live Startup Verification (`+98s`, `08:00:36Z`):**
  - **State:** `RUNNING` (`NVIDIA H200` `140.4 GiB` VRAM, `66.09 GiB` allocated, `2,804.3 GiB` host RAM avail).
  - **Model & Layer Split:** `Qwen/Qwen4-35B-A3B` BF16 loaded in `66.49s` (`35.48B` GPU + `20.48B` CPU PLE); **exact `30` GDN (`linear_attention`) + `10` QSA (`indexed_attention`)** verified!
  - **Stage B0 Autograd Self-Test:** **PASSED in `6.45s`** (`plain_grad_norm=447.5741`, `svd_grad_norm=81.3102`, `fla_modules=0`) — Strike A SM90 Triton/FLA crash eliminated!
  - **Active Stage:** `STAGE B1 [1/8] D0_bf16_baseline` running cleanly (preceding `D1`/`D1b`/`D5a-c`/`D6a-b` on `3/3` Genjutsu + `12` high-res OCR/VQA, Stage B2 `4.25-bpw` `PC-WSC` vs `RTN` + `3.25-bpw` router cliff, and Stage B3 adaptive EoT + `V_ctrl` zero-expert-edit adapter).
- **Inspect / Stream:** `hf jobs inspect ahrazzle/6b1e504283f78225c4a23b9c` | `hf jobs logs -f ahrazzle/6b1e504283f78225c4a23b9c`
