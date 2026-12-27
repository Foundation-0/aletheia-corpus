# Nanbeige4.3-3B Tier 2 IH-4 · R4: Full End-to-End Fused GEMV Benchmark & Complete-Answer Chat Eval (RTX 3080)

## Context from R3 (`FINDINGS_CHAT_EVAL_R3.md`)
R3 proved two huge facts on the RTX 3080:
1. The activation-side `H_64` + register-fused Triton `IH-4` GEMV in `nanbeige_spheremap.py` is **algebraically exact**: across ALL `620/620` checks (`154` real IH-4 projections + INT8 head, `M = 1–4`), **FP32 `max_abs_err = 8.58e-6`, `min_cos = 0.99999999999992`** (`0/620` failures). The R3 BF16 gate tripped ONLY because `< 0.02` was smaller than `1 ULP` of BF16 at magnitude `~26.5` (`0.125`), where dense BF16 (`-26.625`) and fused FP32-accumulated (`-26.5`) straddled `-26.5625` (`min_cos = 0.99999315`, and FP64 oracle proved the fused path actually avoided lossy intermediate BF16 weight rounding!).
2. On isolated Layer 0 (all 7 `M = 1` projections), the fused GEMV achieved **`0.831 ms` vs `3.297 ms` (`3.97×` faster!)** and **`0.0664 J` vs `0.1897 J` (`2.86×` lower energy / `-65%` J!)**, and **`0.813 ms` / `0.0649 J` (`4.05×` faster / `2.92×` lower energy!)** with CUDA Graph!

## Your Goal (DO NOT Modify Quantized Weights!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/`. Confirm IH-4 checkpoint SHA-256 `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f` stays 100% unchanged!

### Step 1: Update Parity Gate to Mathematically Exact ULP Criterion (`test_gemv_r3.py`)
- Keep the strict **FP32 exact gate** (`max_abs_err < 1e-4`, `min_cos > 0.999999`, `0/620` failures).
- For **BF16**, check against the exact mathematical criterion: **FP64 reference oracle error <= 1 ULP of BF16** (or `<= 1 ULP` between dense and fused + `min_cos > 0.99999`), rather than a fixed `0.02` threshold smaller than 1 BF16 ULP! Verify `0/620` failures cleanly.

### Step 2: Full End-to-End RTX 3080 Evaluation of Fused `nanbeige_spheremap.py`
Wrap ALL GPU runs with:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- ...`
using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.

Measure ALL FOUR metrics end-to-end on the FULL `22L×2` (`44`-effective-layer) `Nanbeige4.3-3B` Tier 2 IH-4 model with the fused GEMV active (and real NVML board telemetry: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, peak board VRAM):
1. **Chat PPL & Logit Parity vs BF16 (same 4 held-out chat messages / 289 tokens as R1):** Verify Chat PPL (expected `~119.68` vs `136.84` BF16), Top-1 agreement, KL, Logit RMSE, `NaN=0, Inf=0`.
2. **Full End-to-End Decode Speed & Energy (warmed-up autoregressive decode, >=128 generated tokens, batch=1):** Compare directly against historical BF16 streaming (`6.46 tok/s`, `8.15 J/tok`, `7,349 MiB`) AND unfused IH-4 R2 (`6.04 tok/s`, `13.14 J/tok`, `3,287 MiB`)! (Also note if prefill uses activation-side `H_64` too, and check real end-to-end `tok/s` and `J/tok`!)
3. **Complete-Answer 5-Prompt Chat Eval (`enable_thinking=False`, `max_new_tokens=384` on `P1`–`P5`, PLUS default thinking `max_new_tokens=512` on `P1`–`P2`):**
   - Run Fused Tier 2 IH-4 on ALL 5 direct prompts (`max_new_tokens=384`) + 2 thinking prompts (`max_new_tokens=512`).
   - ALSO run BF16 streaming on any prompt whose cap changed (`P2`, `P3` at `384`, or all 5 direct prompts if fast enough within budget — remember BF16 direct 547 tok took only 84s!) so comparison is 100% apples-to-apples!
   - Verify exact `is_prime` sieve check (`-100..100000`) on P3, exact final answers on P1–P5, EOS hit flags, zero triple repeats, `NaN=0, Inf=0`.
   - Save complete verbatim completions, token IDs, judgments, parity, and NVML traces to `metrics/nanbeige43_v2_chat_eval_r4_receipt.json`.

### Step 3: Release Staging Hygiene & Final Verdict
- Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) on `test_nanbeige43_v2_release_cpu.py` and `verify_nanbeige43_reference.py`.
- Confirm `POST_EXIT_VRAM_MIB < 50`, `WEIGHTS=0` added/changed in `expedition/`, and IH-4 checkpoint SHA-256 unchanged at `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`.
- **Verdict & Sync Rule:**
  - If Fused Tier 2 IH-4 passes: (a) FP32 exact + BF16 ULP parity (`0/620`), (b) Chat PPL parity (`<= BF16` or `< +5%`), (c) matches BF16 on `P1–P5` direct (including P3 PASS at 384!) and `2/2` thinking with `0` NaN/Inf/triple-repeats, AND (d) clearly beats BF16 streaming in BOTH end-to-end decode `tok/s` AND `J/tok` (and `< 3.5 GiB` VRAM!):
    - Sync the verified `nanbeige_spheremap.py` (and updated `metrics/` receipt if appropriate) into `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/`, update its non-weight file SHA-256 entries cleanly (NEVER touching weights!), verify `sha256sum -c` passes 100%, and set **`VERDICT: READY_FOR_AUDIT`**!
  - Otherwise set an honest **`VERDICT: HOLD`** with exact root cause!
- Write `FINDINGS_CHAT_EVAL_R4.md` (`<=35` lines) with exact tables comparing BF16 streaming, unfused IH-4 (R2), and Fused IH-4 (R4) across `tok/s`, `avg_w`, `J/tok`, `tok/J`, peak VRAM, Chat PPL, `P1–P5` PASS/FAIL, `POST_EXIT_VRAM_MIB`, and final verdict!
