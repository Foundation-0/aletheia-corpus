You are executing Strike GLIMMER-RUN1-DIAG-FIX (`SOP-25` root-cause diagnosis & surgical hardening for `Moissanite-Labs/siliglimmer#1`).

CONTEXT:
The live Muse Glimmer 1.5 H200 job `ahrazzle/6b280f251ba84414f287d486` (`cathedral-3b824ddf4a`) ran for only 2m56s (~$0.24) and exited cleanly fail-closed at:
`scripts/evaluate_cathedral.py:196 -> scripts/cathedral.py:215 -> require((k != 0).any(), "vacuous gauge") -> ValueError: vacuous gauge`.

MANDATORY STEPS:
1. **Dump & Inspect Full Live H200 Log (`SOP-25`):**
   - Run `hf jobs logs ahrazzle/6b280f251ba84414f287d486 > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_h200_run1.log` and `hf jobs inspect ahrazzle/6b280f251ba84414f287d486 > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/glimmer_h200_run1_inspect.json`.
   - Inspect the FULL log! Determine:
     (a) How long pip install, model download, model load, calibration forward pass, and layer-by-layer quantization took.
     (b) WHICH exact layer and tensor hit `ValueError: vacuous gauge` (was it the very first tensor `layer 0` or a later tensor?), and what stdout/metrics appeared right before it.
     (c) Why `k == 0` for all channels occurred mathematically in `scripts/cathedral.py` (`smooth = (peak(x) / peak(weight)).sqrt()`, `select(...)`, `round(log2(...))`, alpha grid, clamp bounds, BF16 scaling, etc.)! Distinguish clearly between:
         - **Case 1 (Real-Model Well-Conditioned Layer):** On real Muse Glimmer 1.5 (e.g., RMSNorm-conditioned projection or balanced channel peaks), `alpha = 0` (identity gauge `k = 0`) legitimately minimizes reconstruction error OR `smooth^alpha` lies inside `(2^-0.5, 2^+0.5)` so `round(log2)` is `0` on some tensors while other tensors DO use nonzero dyadic gauges!
         - **Case 2 (Grid/Scaling Bug):** Does `select(...)` have an alpha grid, clamping, or scaling bug where `k` is forced to `0` across ALL real tensors (e.g., if `smooth` is tiny/huge or `h` scaling makes `alpha=0` artificially dominate or `d` is clipped)? Check `scripts/cathedral.py` line-by-line!

2. **Full End-to-End Fail-Closed Guard Audit Across ALL `siliglimmer_repo/scripts/*.py`:**
   Inspect EVERY `require(...)` and every gate in `cathedral.py`, `evaluate_cathedral.py`, `vision_smoke.py`, `dflash_sweep.py`, `stage_cathedral.py`, `load_cathedral.py`, `h200.sh`:
   - **Check 1 (`vacuous gauge`):** If a single well-conditioned tensor legitimately attains its lowest calibration error at `k == 0` (`d == 1`), `quantize()` MUST allow `k == 0` for that tensor (recording `nonzero_gauge_frac` and `is_identity_gauge` telemetry!), while **model-wide / aggregate gate** enforces non-vacuity across the quantized model (e.g., a nontrivial fraction of layers/channels use `k != 0` AND dyadic beats `pc` overall!). ALSO check whether `select()`'s search grid should include finer/wider alpha or per-group scale-normalized `smooth` so dyadic shifts genuinely activate whenever channel peaks vary by >= 1.4x (do NOT force worse `k != 0` if `k == 0` truly has lower loss — never degrade quality to satisfy a guard!).
   - **Check 2 (`quality(errors)` per-tensor vs model-wide):** Look closely at `require(errors["dyadic"] <= min(errors["pc"], errors["sq_search"]), ...)` inside `evaluate_cathedral.py`! On 364 real linear projections with finite held-out calibration/eval panels, a single noisy tensor might have `dyadic` equal to `1.0002 * pc` due to finite-sample variance even when dyadic beats `pc` and `sq_search` decisively across the model (and on 95%+ of tensors)! Make sure we do NOT abort an entire 52-layer H200 run over 1 noisy tensor out of 364: log per-tensor win rates, worst-case ratio, and enforce **strict fail-closed MODEL-WIDE gates** (total/mean held-out error `dyadic < pc` AND `dyadic <= sq_search`, forward KL vs BF16 gate, `12/12` OCR gate, loadable reload gate) BEFORE staging upload!
   - **Check 3 (Telemetry & Progress Logging):** Print concise per-layer progress (`layer i/52`, elapsed time, mean dyadic vs pc vs sq error, `% nonzero k`, VRAM MiB) with `flush=True` so live H200 logs show exact progress and real activation/gauge geometry on Muse Glimmer 1.5!
   - **Check 4 (DFlash / Vision / Staging / Timeout):** Check whether `evaluate_cathedral.py` invokes `dflash_sweep.py` or `vision_smoke.py` cleanly, whether `stage_cathedral.py` works with `HF_TOKEN` inside HF Jobs, whether all pip package versions installed cleanly in Run 1 (verify from `glimmer_h200_run1.log`!), and whether 90m (`5100s`) timeout has comfortable headroom for 52 layers + export + upload!

3. **Implement Fix, Verify 3x R4 Locally, & Push Commit to `Moissanite-Labs/siliglimmer#1`:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/siliglimmer_repo` on existing branch `feat/dyadic-pcwsc-schur-cathedral`.
   - Use `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Add explicit unit tests covering BOTH well-conditioned identity-gauge tensors (`k == 0` allowed per-tensor, model-wide non-vacuity enforced) AND outlier-heavy tensors (`k != 0` activates and beats `pc`/`sq_search`), plus aggregate model-wide gating with single-tensor noise tolerance.
   - Run full 3x R4 test suite (`-I -B`, `-I -O -B`, `-I -B -W error`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), verify `0` bare asserts, `WEIGHTS=0`, `0` host paths/internal IDs, `hub_check.py` PASS, and `bash scripts/h200.sh <NEW_COMMIT> --dry-run` PASS!
   - Push the new commit to `origin feat/dyadic-pcwsc-schur-cathedral` (standalone `git push`, NO force-push!).
   - **DO NOT run `--submit` yourself!** Just return the exact verified commit SHA and `--dry-run` receipt.

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `glimmer_h200_run1.log` + `glimmer_h200_run1_inspect.json`
2. `REPORT_GLIMMER_RUN1_DIAGNOSIS.md` (full SOP-25 root-cause diagnosis + every guard audited + fix summary + dry-run verification)
3. `RECEIPT_GLIMMER_FIX.md` (STRICTLY <= 22 lines: Run 1 exact elapsed/cost/failure line, root cause verdict, every guard hardened, new pushed commit SHA on `Moissanite-Labs/siliglimmer#1`, 3x R4 test counts, `--dry-run` PASS, ready-to-submit command).
