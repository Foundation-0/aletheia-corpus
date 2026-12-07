# Brief: `sgq4-stage1b-inversion` — `EXP-SGQ4-V1B` (`SOP-25` Scale-Invariant `G_dual` + LoRA-Toggle KL Anchor Cure for SFT `Pass@8` Collapse)

## Role & Non-Negotiables
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`<=120L` slices, keep ctx `<350K`, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `WEIGHTS=0` in git).
- **STRICT `H4` (PERMANENT):** ZERO Claude (hosted/`claude -p`/aggregators) on any audit/code/run — use `hermes` (`deepseek-v4.1-flash-1017`) or `devin` (`swe-2-1-fast`) or `vibe` (`mistral-large-4-0`) via `scripts/ext_worker_run.py --read-only`.
- **STRICT MODAL ISOLATION:** `--profile ahraz-arifuddin` ONLY (**NEVER `mlabs`**!). You hold the **EXCLUSIVE** Modal lock for this wave. Verify `modal --profile ahraz-arifuddin app list == []` immediately BEFORE and AFTER every Modal call!
- **STRICT BUDGET CAP:** `<= $8.00` conservative (`<= $6.50` target actual — fits strictly inside Stage-1's remaining `$11.60` untouched cap, keeping cumulative `EXP-SGQ4-V1` `< $20` of `$107`!).
- **STRICT LICENSE / ZERO-LEAK:** Exact same zero-leak permissive `test_pure_init` (`n=200/200`) and permissive `train`/`val` splits (`0` Meta `HOLD_PRIVATE_TOS`, `0` AGPL, `0` `license:null`, `0/0` overlap).

## Scientific Motivation (`SOP-25` Expectation-Mismatch Inversion)
In Stage-1 (`FINDINGS_STAGE1.md`, `ef37f4d7`), Rejection-SFT on `Qwen/Qwen4-35B-A3B` lifted `Pass@1` **`+9.00 pp`** (`30.00% -> 39.00%`, `p=0.0039`), `Zero-Shot` **`+6.00 pp`** (`32.00% -> 38.00%`, `p=0.0357`), `A3_repair3` **`+4.50 pp`** (`46.00% -> 50.50%`), and zeroed format cheats (`TAMPERED 279 -> 0`, `SORRY 14 -> 0`), YET `Pass@8` dipped **`-3.00 pp`** (`58.00% -> 55.00%`) as single-mode collapse tripled (`15.63% -> 50.51%`) and distinct proofs dropped `-25.8%` (`267 -> 198`).
**Exact Root Cause Isolated:**
1. Dividing $\operatorname{tr}(\Delta W G_{\mathrm{benign}} \Delta W^\top)$ by `numel = d_out * d_in (~8e6)` crushed `dual_gram_penalty_last` to **`0.0` (`< 5e-7` vs CE `~0.25`)**, turning `A3_sft_braid` into unconstrained plain SFT (`A2_sft_plain`)!
2. Heavy `x10` repetition on `80` Stage-0 proofs with zero KL-to-base anchor caused severe policy entropy sharpening.

## Phase 1 — Forensic Audit & Exact `SOP-25` Cure Design (`$0` CPU)
1. Inspect `studies/siligoedel-qwen4/{FINDINGS_STAGE1.md,PREREG_AMENDMENT_002_STAGE1.json,modal_sgq4_stage01.py,sgq4_common.py}` (`<=120L` slices) to confirm exact Stage-1 eval temperature (`T`), top-p, LoRA `r`, and `G_dual` loss lines.
2. **Design & Prove Dimensionless `G_dual` + LoRA-Toggle KL Anchor (`PREREG_AMENDMENT_003_STAGE1B_SOP25.json` + SHA-256 in `AUDIT_LOG.md` BEFORE any spend):**
   - **Dimensionless `G_dual` (Law-5 scale-invariant!):** Replace `1 / (d_out * d_in)` with the dimensionless trace-normalized Rayleigh/rank-normalized penalty:
     $$\mathcal{R}_{\mathrm{dual}}(\Delta W) = \frac{1}{r} \cdot \frac{\operatorname{tr}(\Delta W G_{\mathrm{benign}} \Delta W^\top)}{\max(\operatorname{tr}(G_{\mathrm{benign}})/d_{\mathrm{in}}, \epsilon)}$$
     (or verify exact magnitude on dry-run synthetic + real shapes so `lambda_dual * R_dual` sits genuinely in `[0.02, 0.15]` — i.e., `~10–40%` of CE `~0.25`, NOT `0.0` and NOT crushing learning!). Log exact per-step `dual_gram_penalty` and `kl_to_base` in telemetry!
   - **Zero-Extra-VRAM Exact LoRA-Toggle KL Anchor:** Compute completion-token $\mathrm{KL}(\pi_\theta \| \pi_0)$ on-the-fly using `with model.disable_adapter(), torch.no_grad():` on the same minibatch (or chunked logits `< 8 GiB` / fp32 log-softmax on completion tokens only so VRAM stays `<= 85 GiB` on 141 GiB H200!). Choose clean principled $\beta_{\mathrm{KL}}$ (e.g., `0.05`–`0.10`, verify on dry-run!).
   - **De-collapsed Weighting:** Temper the `1..6/8` proof oversampling from `x10` down to `x3` (keeping `0/8` GT `x2` + `3,248` clean `train.jsonl` `x1` + `0` `test_pure_init`/`val` leak) so modal templates don't crush exploration!
   - **Zero-Cost Eval Diagnostic Bonus (`T_default` + `T_diverse`):** First check whether Stage-1's ALREADY-SAVED `stage1_sft_lora` adapter is merely temperature-sharpened (fast ~3-min eval at higher `T` if affordable within budget, OR keep focus squarely on evaluating `A3B_sop25_braid` cleanly at the EXACT SAME Stage-0/Stage-1 eval protocol `T` first for apples-to-apples comparison, plus an optional second temperature sweep ONLY if budget & wall time allow!). Apples-to-apples exact Stage-0/Stage-1 eval protocol is MANDATORY primary!
3. **Pre-Registered Kill Gates (`PREREG_AMENDMENT_003_STAGE1B_SOP25.json`):**
   - `KG-1B-1` (Mechanism Active): `dual_gram_penalty` strictly in `[0.005, 0.5]` (non-vanishing!) & `kl_to_base` finite & bounded, `val.jsonl` CE drops cleanly, `TAMPERED <= 5`, `0` accepted axiom violations.
   - `KG-1B-2` (Diversity Recovery): Single-mode collapse strictly below plain-SFT's `50.51%` (target `<= 35%`) AND distinct accepted proofs strictly `> 198` (target `>= 240`).
   - `KG-1B-3` (Primary Lift): `A3B Pass@8` beats BOTH Stage-1 plain-SFT (`55.00%`, target `>= +5.0 pp`) AND Stage-0 base (`58.00%`, target `>= 60.00%` / `>= +2.0 pp`), while holding `Pass@1 >= 36.00%` (`>= +6.0 pp` over base) and `repair3 >= 48.00%`!
4. Run full local `$0` tests: `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s), exact-$\mathbb{Q}$ / finite-difference test verifying $\mathcal{R}_{\mathrm{dual}}$ is invariant to rescaling $G \mapsto c G$ and invariant to embedding dimension padding, LoRA-toggle KL unit test, `PYCACHE=0`.

## Phase 2 — Mandatory Pre-Spend Blinded H4 External RO Audit (`$0`, `0-Claude`)
- Stage clean snapshot in `$HOME/.cache/aletheia-snaps/sgq4_stage1b_audit/` (`0` model/vendor/tier/CLI names in prompt).
- Run `scripts/ext_worker_run.py --read-only` on a non-Claude peer (`hermes` `deepseek-v4.1-flash-1017` or `devin` `swe-2-1-fast`).
- Delete snapshot + `rmdir` (`SNAP_GONE=1`). Fix any `H/M` until **`CLEAR_FOR_LIVE_SPEND (0|0)`** and log in `verification/AUDIT_LOG.md`.

## Phase 3 — Pre-Cleared `[GO-MODAL]` Live H200 Execution (`<= $8.00` Cons Cap)
- Once `CLEAR_FOR_LIVE_SPEND (0|0)` + `PREREG_AMENDMENT_003` SHA-256 + `modal --profile ahraz-arifuddin app list == []` hold, you are **PRE-CLEARED `[GO-MODAL]`** (post `[DECISION]` only if a genuine blocker arises).
- Save `A3B_sop25_braid` adapter to a NEW Modal Volume path `sgq4-v1-checkpoints/stage1b_sop25_lora/` (do NOT overwrite `stage1_sft_lora`!).
- Record real separated sustained NVML telemetry (`telemetry_complete=True`, `100%` valid samples) for Train and Eval.
- Verify `modal --profile ahraz-arifuddin app list == []` (`ACTIVE_APPS=0`, `containers=[]`) immediately post-exit and record exact settled Modal billing cost!

## Phase 4 — Independent Local Re-Verification & Honest Law-4 Ship
- Re-verify 100% of unique accepted `test_pure_init` proofs locally (`workers=1`, `<150 MiB` RSS, `start_new_session=True` + `os.killpg` on timeout, `ORPHAN=0`) via `host_resource_guard.py --exec --pool lean` (`leanchecker --fresh RC=0`, `0` axiom violations).
- Write `studies/siligoedel-qwen4/FINDINGS_STAGE1B_SOP25.md` (`<=30L`, full 3-arm table: `A0 Base` vs `A2 Plain-SFT (G_dual=0)` vs `A3B SOP-25 Fixed` with exact McNemar p-values, bootstrap CIs, histogram, unique proofs, single-mode %, NVML `J/tok`, settled cost) + receipt `scratch/SGQ4_STAGE1B_RECEIPT.md`.
- Update `SHA256SUMS`, `cartography/COMPUTE_CREDITS.md`, `verification/AUDIT_LOG.md`, `cartography/EXPERIMENTATION_QUEUE.md`.
- Post compact `[done]` (`<=8L / <=1,500 B`) + `swarm_wait` in final turn!
