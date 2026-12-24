# EXP-LPI58-GPU Strike C Launch Receipt (`2026-12-13`)

- **Job ID:** `6b1e648a83f78225c4a25339` (`exp-lpi58-gpu-strike-c-v2`; supersedes v1 `6b1e638383f78225c4a251c2` which exited after `2m08s` `~$0.17` post-load/post-autograd when `attach_vctrl_adapter` `finally: reset_state()` cleared `current_frob_ratio` before C0 check, and `6b1e6376cc12545d656667da` canceled in `4s` `~$0.005` on CLI `-lc` arg parse).
- **Job URL:** `https://huggingface.co/jobs/ahrazzle/6b1e648a83f78225c4a25339`
- **Hardware & Cap:** `1x h200` (`$5.00/hr`, `--timeout 57m`, `--max-wall-mins 50`, combined v1+v2 max `<= $4.92 < $5.00` hard cap), `pytorch/pytorch:2.6.0-cuda12.4-cudnn9-devel`, `USE_HUB_KERNELS=0`, `H4` `0`-Claude, `WEIGHTS=0`, `WC_PRIV=0`.
- **Preregistration:** `$HOME/Projects/expedition/scratch/PREREG_LPI58_GPU_STRIKEC_DEC13.json` (`sha256:5d06be21040afc033bb085c9e7997a58e5fad97ae38f0c8d2ff5c141de4c804a`; original v1 `sha256:a154b954c52a644234c7e4fcee14a263d99f78fc04d25b4875e7da4fc2ef96a8`; logged in `verification/AUDIT_LOG.md` as `PREREG-LPI58-GPU-STRIKEC-DEC13` + `-R1`).
- **Script:** `$HOME/Projects/expedition/scratch/run_lpi58_qwen4_genjutsu_strikeC.py` (`sha256:f614361dc8bc1fd4f275dc1950d3e6664a555b7a2a506ed71813a14138be6bb6`; `0` bare `assert`s, `py_compile` + CPU unit tests clean; uploaded to `hf://buckets/ahrazzle/jobs-artifacts/lpi58_gpu/run_lpi58_qwen4_genjutsu_strikeC.py`).
- **Receipt Bucket:** `hf://buckets/ahrazzle/jobs-artifacts/lpi58_gpu/strikeC_receipts/` (`strikeC_stage_0.json` `4,393 B` already flushed at `+81.0s`).
- **Live Startup Verification (`+175s`, `09:28:25Z`):**
  - **State:** `RUNNING` (`2m 55s`, `vram=66.09 GiB`, `host_mem_avail=2,736.6 GiB`).
  - **Model & Exact GPU Census:** `Qwen/Qwen4-35B-A3B` BF16 loaded in `70.46s` (`35.48B` GPU + `20.48B` CPU PLE; exact `30` GDN + `10` QSA); `experts=32.212B (90.78%)`, `text_ctrl(40 rtr + 150 GDN + 50 QSA)=1,317.27M (3.712%)`, `ctrl+vis(+110 vis)=1,759.01M (4.957%)`.
  - **Stage C0 Autograd Self-Test:** **PASSED in `6.64s`** (`plain_grad_norm=446.5371`, `c0_frob_ratio <= 1.15`, `fla_modules=0`, `strikeC_stage_0.json` flushed).
  - **Active Stage:** `STAGE C1` running cleanly (`D0_bf16_baseline` -> `C1a..C1f` + `C1d2` full-`10,240`-expert Pareto frontier with BF16 control plane & `5.25`/`6.25-bpw` attn -> `STAGE C2` 2D-FFT `D9a-e` vs `D1_box_2x2` -> `STAGE C3` bounded `V_ctrl` `C3b`/`C3a` with `10,240`-expert SHA-256 seal).
- **Inspect / Stream:** `hf jobs inspect ahrazzle/6b1e648a83f78225c4a25339` | `hf jobs logs -f ahrazzle/6b1e648a83f78225c4a25339`
