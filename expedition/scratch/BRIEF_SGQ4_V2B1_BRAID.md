# Brief: `sgq4-v2b1-braid-exec` — `EXP-SGQ4-V2B-1` Inference-Only Orthogonal Weight-Space Braid Sweep (`Qwen4-35B-A3B` H200)

## Role & Non-Negotiables
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`<=120L` slices, keep ctx `<350K`, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `WEIGHTS=0` in git).
- **STRICT `H4` (PERMANENT):** ZERO Claude (hosted/`claude -p`/aggregators) on any audit/code/run — use `hermes` (`deepseek-v4.1-flash-1017`), `devin` (`swe-2-1-fast`), or `vibe` (`mistral-large-4-0`) via `scripts/ext_worker_run.py --read-only`.
- **STRICT MODAL ISOLATION:** `--profile ahraz-arifuddin` ONLY (**NEVER `mlabs`**!). You hold the **EXCLUSIVE** Modal lock for this wave. Verify `modal --profile ahraz-arifuddin app list == []` immediately BEFORE and AFTER every Modal call!
- **STRICT BUDGET CAP:** **`<= $4.50` conservative** (`~$2.00–$3.50` target actual — `0` training, inference-only delta-merge sweep!).
- **NEVER OVERWRITE EXISTING ADAPTERS:** Read ONLY from `/checkpoints/stage1_sft_lora/adapter_lora.safetensors` (`A2`) and `/checkpoints/v2_base_rlvr/final_adapter/adapter_lora.safetensors` (`A4`) — write merged telemetry/checkpoints ONLY under `/checkpoints/v2b1_braid/`!

## Scientific Mission (`SOP-22b` Braid + `CONV-C5-01`/`CONV-C5-02`)
Read `$HOME/Projects/expedition/studies/siligoedel-qwen4/PROPOSAL_V2B_BRAID_AND_SCALE.md` (`17L`) and `FINDINGS_V2_BASE_RLVR.md` (`28L`).
`@kaizen-core` Cycle 5 proved two exact diagnostic invariants:
1. **`CONV-C5-02`:** On non-tampered attempts, `A4` already solves **`543/1,245 = 43.61%` > `A2` `40.94%`** (`+2.68 pp`) — `A4`'s ONLY drag on `Pass@1` (`31%`) is `355/1,600` (`22.2%`) `ERR_STATEMENT_TAMPERED` formatting slips (`A2` has **`0/1,600`**!).
2. **`CONV-C5-01`:** `A2`/`A4` RMS ratio is `10.35×` (`107.17×` Fisher energy!), so naive `1:1` merging drowns `A4`. Instead, $\theta(\alpha,\beta) = \theta_0 + \alpha\Delta W_{A2} + \beta\Delta W_{A4}$ (and Frobenius/$G$-orthogonal $\Delta W_{A4}^\perp = \Delta W_{A4} - \frac{\langle \Delta W_{A4}, \Delta W_{A2} \rangle}{\|\Delta W_{A2}\|^2 + \epsilon} \Delta W_{A2}$) cuts `A2`'s KL cost by **`\alpha^2` (`25×` at `0.20`)** while matching RMS energy `1.035:1` at `(0.20, 2.0)`!

### Phase 1 — Design, Math Verification & Local CPU Tests (`$0`)
1. Write a clean, minimal, OOM-proof Modal inference-only sweep script (`studies/siligoedel-qwen4/modal_sgq4_v2b1_braid.py` + `test_sgq4_v2b1_braid.py`):
   - **Pre-vLLM Fail-Fast (`<= 5s`):** Verify mount-safe leaf reads of BOTH `/checkpoints/stage1_sft_lora/adapter_lora.safetensors` (`A2`) and `/checkpoints/v2_base_rlvr/final_adapter/adapter_lora.safetensors` (`A4`) BEFORE loading any 35B weights!
   - **Exact Per-Module Geometry Diagnostic (Saved to JSON):** Compute per-module and global $\|\Delta W_{A2}\|_F$, $\|\Delta W_{A4}\|_F$, cosine similarity $\cos\theta(\Delta W_{A2}, \Delta W_{A4})$, projection ratio, and `catastrophic_cancellation_kappa` across all `290/290` LoRA modules (`ple_shards_modified=0`, bit-exact PLE intact!). Also check whether saved `G_dual` exists on `/checkpoints` for true $G$-metric inner product $\langle U, V \rangle_G = \operatorname{tr}(U G V^\top)$; fall back cleanly (documented in prereg!) to exact Frobenius inner product $\operatorname{tr}(U V^\top)$ if raw `G` matrices were not persisted!
   - **4 Preregistered Braid Arms on Held-Out `test_pure_init` (`n=200/200`, `T=0.7/p=0.8`, exact `A0/A2/A3B/A4` parity):**
     - `B1`: `(\alpha=0.20, \beta=1.0)` linear
     - `B2`: `(\alpha=0.35, \beta=1.0)` linear
     - `B3`: `(\alpha=0.20, \beta=2.0)` linear (`1.035:1` RMS-matched)
     - `B4`: `(\alpha=0.20, \beta=2.0)` **orthogonalized** ($\Delta W_{A4}^\perp$, preventing destructive interference!)
   - **Smart Wall-Time & Teardown Discipline:** Run each arm cleanly in its own subprocess (`21s` delta-merge of `8/33` shards -> `vLLM` BF16 `KernelConfig(enable_flashinfer_autotune=False)` -> `200×8` `Pass@8` + `7.03x` umbrella `leanchecker --fresh` -> checkpoint arm JSON immediately to `/checkpoints/v2b1_braid/` -> cleanly exit subprocess to `0 MiB` VRAM!). Run `repair3` (`200×3`) on ALL 4 arms if wall budget allows, or GUARANTEED on the **best-Pass@8 winning braid arm** (clearly preregistered in `PREREG_SGQ4_V2B1_BRAID.json`!) so total GPU time stays crisp (`~25–35 min`, `<= $4.50` cons cap!).
   - **Real Sustained NVML Telemetry:** `telemetry_complete=True`, `100%` valid samples per arm (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).
2. **Preregistration (`PREREG_SGQ4_V2B1_BRAID.json` + SHA-256 in `AUDIT_LOG.md` BEFORE any spend):**
   - Lock exact `KG-V2B1` gates (`Pass@8 >= 63.0%`, `Pass@1 >= 37.0%`, `single-mode <= 30.0%`, `tampered <= 40/1,600`, `0` accepted axiom violations) + exact 2-sided McNemar & 2,000-rep paired bootstrap vs `A0`, `A2`, `A3B`, `A4`.
3. **Local `$0` Unit Tests (`3x -I` Parity, `0` Bare `assert`s, `PYCACHE=0`):**
   - Exact-$\mathbb{Q}$ / float64 orthogonality & invariance check on $\Delta W_{A4}^\perp$ ($\langle \Delta W_{A4}^\perp, \Delta W_{A2} \rangle = 0$), scaling checks for `(0.20, 1.0)` / `(0.35, 1.0)` / `(0.20, 2.0)`, LoRA `B @ A` exact low-rank merge equivalence (verify `alpha * (B2 @ A2) + beta * (B4 @ A4)` merges cleanly into BF16 delta weights with `ple_shards_modified=0`!), mount-safe leaf check, and graceful deadline commit.

### Phase 2 — Mandatory Pre-Spend Blinded H4 External RO Audit (`$0`, `0-Claude`)
- Stage clean snapshot in `$HOME/.cache/aletheia-snaps/sgq4_v2b1_audit/` (`0` model/vendor/tier/CLI names in prompt).
- Run `scripts/ext_worker_run.py --read-only` on a non-Claude peer (`hermes` `deepseek-v4.1-flash-1017` or `devin` `swe-2-1-fast`).
- Delete snapshot + `rmdir` (`SNAP_GONE=1`). Fix any `H/M` until **`CLEAR_FOR_LIVE_SPEND (0|0)`** and log in `verification/AUDIT_LOG.md`.

### Phase 3 — Pre-Cleared `[GO-MODAL]` Live H200 Sweep (`<= $4.50` Cons Cap)
- Once `CLEAR_FOR_LIVE_SPEND (0|0)` + `PREREG_SGQ4_V2B1_BRAID.json` SHA-256 + `modal --profile ahraz-arifuddin app list == []` hold, you are **PRE-CLEARED `[GO-MODAL]`**.
- Execute the 4-point inference-only braid sweep on `1x H200` (`--profile ahraz-arifuddin` ONLY, `mlabs $0`, hard cap `<= $4.50` cons).
- Verify `modal --profile ahraz-arifuddin app list == []` (`ACTIVE_APPS=0`, `containers=[]`) immediately post-exit and record exact settled Modal billing cost!

### Phase 4 — Independent Local Re-Verification & Honest Law-4 Ship
- Independently re-verify 100% of unique accepted `test_pure_init` proofs from the winning braid arm (and all 4 arms if fast!) locally via `host_resource_guard.py --exec --pool lean` (`workers=1`, `<150 MiB` RSS, `start_new_session=True` + `os.killpg`, `ORPHAN=0`, `leanchecker --fresh RC=0`, `0` axiom violations).
- Write `studies/siligoedel-qwen4/FINDINGS_V2B1_BRAID.md` (`<=30L`, full 8-row comparison `A0/A2/A3B/A4/B1/B2/B3/B4` with exact `Pass@1`, `Pass@8`, `repair3`, `Union`, `single-mode%`, `distinct`, `tampered`, `cos(A2,A4)`, NVML `J/tok`, settled cost, and clear Go/No-Go handoff for Track 2 `V2B-2`!) + receipt `scratch/SGQ4_V2B1_BRAID_RECEIPT.md`.
- Update `SHA256SUMS`, `cartography/COMPUTE_CREDITS.md`, `verification/AUDIT_LOG.md`, `cartography/EXPERIMENTATION_QUEUE.md`.
- Post compact `[done]` (`<=8L / <=1,500 B`) + `swarm_wait` in final turn!
