You are implementing and benchmarking **Tidepool v2.6** in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` (`LPI-239` ML North Star: pure C++20 + AVX-512 bare-metal spherical diffusion), integrating the verified breakthroughs from `v2.5`, `LPI-260A`, and `LPI-261`!

STRICT HYGIENE & SCIENTIFIC DISCIPLINE:
- ZERO em dashes (`-`) anywhere in reports, receipts, or comments.
- ZERO model weights or dataset binaries inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (`WEIGHTS=0`). Write ALL pilot checkpoints, logs, and receipts ONLY under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26_pilot/` (and `/tmp/tidepool-v26-selftest*`).
- ZERO bare `assert`s in any Python verifier/analysis scripts; use exact math where applicable.
- Honest scope & gate accounting (Law 4): NEVER exaggerate a descriptive pilot into a causal claim; freeze ONE single compiled binary (`sha256sum ./tidepool`) before running ANY timed arm so EVERY arm uses the EXACT same binary SHA-256!
- Wrap timed training/benchmark invocations in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 360 -- <cmd>`

CONTEXT & PRIMARY FILES TO READ FIRST:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W25_LPI239_TIDEPOOL_V25_PILOT.md` (shows `v2.5` reached `3.5561 BPB` vs `v2.4` `5.0641 BPB` and `AR` `2.5600 BPB`, with `Engram` worth `+1.109 BPB` and `TwinHead` worth `-0.0033 BPB`, plus the exact methodological fixes required for `v2.6`!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/SOP27_WHY_PEEL_LPI261_ARXIV_2606_16140.md` (exact `T4` orthogonal bypass theorem: trainable low-rank `B in R^{256 x k}` initialized on `ker(W^T) = col(W)^perp` with `W` frozen -> exact additive projector `P_W + P_B` leaving `G1`/`G4` untouched!).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/RECEIPT_LPI260A_MEMORY_SLEEP_ML.md` (OBD diagonal saliency pruning for `Engram` + geometric retention gate `K <- (1 - alpha) K_new + alpha K` + NW-to-Sigsoftmax unit-norm reuse).
4. Source files in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` (inspect Makefile, headers, CLI options, `self-test-v2`, and `v2.5` implementation).

EXACT `TIDEPOOL v2.6` ARCHITECTURE + CONTROLLED PROTOCOL:
1. **Architecture Upgrades (`v2.6`):**
   - **Drop ineffective `TwinHead`** (`-0.0033 BPB` dead weight in `v2.5` - keep CLI flag clean or disabled by default in `v2.6`).
   - **Keep proven `Engram`** (`+1.109 BPB` core driver in `v2.5`), upgraded with **OBD diagonal curvature/saliency weighting/pruning (`LPI-260A`)** and **geometric retention gate `K <- (1 - alpha) K_new + alpha K`** (`alpha in (0, 1)`, preserving exact boundedness / stability!).
   - **Add `LPI-261` Orthogonal Low-Rank Bypass `B in R^{256 x k}` (`k = 16` or `32`):**
     - Initialize `B` strictly on `ker(W^T) = col(W)^perp` (verified numerically to `<1e-6` orthogonality `||W^T B||_F` in `--self-test-v2`!) while keeping the spherical projection / codebook `W` frozen so `P_W + P_B` is strictly additive and `G4` W4 packing + `G1` throughput remain intact!
     - Include full W4 packing parity test covering ALL new `v2.6` tensors in `--self-test-v2`!
2. **Methodological Fixes (Fixing ALL `v2.5` Audit Critiques!):**
   - Implement **resumable timed alternating interleaved slices** (e.g., `--interleaved-pilot` or clean checkpoint-resume driver running 6 alternating 5s slices = exact `30s/arm` total for `Tidepool v2.6` vs `AR` vs `v2.5-baseline` - OR `3 x 10s` alternating slices = `30s/arm` total - all executed from **ONE SINGLE FROZEN BINARY** with verified identical `sha256sum ./tidepool` across every single receipt!).
   - Record **matched Eq. 10 `R_ret` retention diagnostic** on the EXACT SAME held-out sites across `v2.5-ref`, `v2.6`, and `AR` checkpoints!
   - Compile with `make -C [REDACTED_SECRET:unix_home_path]/Projects/tidepool`, verify `0` warnings, verify `./tidepool --self-test-v2` passes `100%` (including new `v2.6` orthogonal `W^T B = 0`, OBD saliency, geometric gate, W4 full coverage, and interleaved resume tests!), and record the frozen `sha256sum [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool`.
3. **Controlled Interleaved 30s/Arm Pilot (Budget-Disciplined, Guarded!):**
   - Run under `host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 360` with `seed = 23901`, `4` threads, manifest SHA-256 `b1b7a5b0...` (exact same dataset slice as `v2.5`!), alternating slices:
     - Arm A: `Tidepool v2.6` (`Engram` + `LPI-261` orthogonal `B in ker(W^T)` + `LPI-260A` OBD/geometric gate, `No TwinHead`) - `30s` total (`3 x 10s` interleaved slices)
     - Arm B: `AR` reference - `30s` total (`3 x 10s` interleaved slices)
     - Arm C: `Tidepool v2.6 No-OrthBypass` ablation (`15s` or `30s` interleaved slice from the SAME frozen binary!) to isolate the exact causal delta of `LPI-261` `B in ker(W^T)`!
   - Measure ALL 6 Gates (`G1` sites/s, `G2` FP32 & deterministic Val BPB, `G3` distinct2/UTF-8/acc, `G4` full-coverage W4 KL & parity, `G5` cert flips/acc, `G6` visual MSE) + matched `Eq. 10 R_ret`!
4. **Deliverables (write BEFORE timeout, `0` em dashes!):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W26_LPI239_TIDEPOOL_V26_PILOT.md` (exact frozen binary SHA-256, `self-test-v2` count, full G1-G6 table comparing `v2.6` vs `No-OrthBypass` vs `AR` on identical frozen binary + interleaved timing, matched `R_ret`, and explicit `GO_TO_220S` vs `NEXT_STRUCTURAL_PEEL` verdict!).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W26_LPI239_TIDEPOOL_V26_PILOT.md` (`<=18` lines: verdict, frozen binary SHA-256, `self-test-v2` pass count, exact G1-G6 numbers, `No-OrthBypass` causal delta, matched `R_ret`, `WEIGHTS=0` verification).
