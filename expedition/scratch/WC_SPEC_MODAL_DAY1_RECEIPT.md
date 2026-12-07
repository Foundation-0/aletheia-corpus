# `WC_SPEC_MODAL_DAY1_RECEIPT` — First Frugal Live Modal Cloud GPU Smoke Run & Live Lean 4.36.0 Eval (`Foundation-0/wc-spec`)

- **Worker:** `spec-modal-day1`
- **UTC Timestamp:** `2026-12-03T06:33Z`
- **Target Repo:** `Foundation-0/wc-spec` (`isPrivate == true`, branch `main`)
- **Commit SHA:** `ea81084b0f0712498664fff21bb36fe65270fc7a` (fast-forward from `282b8f1`)
- **Hardware & Budget Guardrails (`K-06` / `SOP-20` / `H4`):**
  - **ZERO local GPU usage (`CUDA_VISIBLE_DEVICES=""` locally).**
  - **Modal profile `mlabs`**, persistent `modal.Volume("wc-spec-hf-uv-cache")` mounted at `/wc_cache`, pinned official HALO image `public.ecr.aws/whitecircle/halo:hopper-1.3.0` (`PyTorch 2.11.0+cu130`, `transformers 5.24.1`, `peft 0.22.0`, `trl 1.14.2`).
  - **Frugal spend:** `2` GPU launches total (Run 1 failed in ~10s / `~$0.01` exposing `Gemma4AudioModel` SDPA refusal, verified fix on CPU first; Run 2 completed cleanly in `749.16s` on `1x NVIDIA H100 80GB HBM3` = **`$0.822`** @ `$3.95/hr`; total `~$0.83 << $5.00` cap, hard `timeout=900`).
  - **Zero Claude (`H4`), zero secrets/tokens/host paths leaked, zero `.pyc`/weights/binaries committed.**

## 1. Deliverables Shipped (`7` files changed, max file `126 KB << 10 MB`)

1. **`infra/modal_day1_smoke.py`** — Frugal Modal `1x H100` (`timeout=900`, persistent `/wc_cache` Volume) Zero-Shot + 1-Seed LoRA SFT + Post-SFT runner for `ft-gemma` (`google/gemma-4-E4B-it`) with per-subconfig `attn_implementation={"text_config": "sdpa", "vision_config": "sdpa", "audio_config": "eager"}`, strict `BOS=2` contract guard on every sequence, language-model-only LoRA (`0` vision/audio params), built-in frugal time guard, and plain-JSON RPC return.
2. **`infra/modal_ft_train.py`** — Fixed live Modal mount path bug caught in CPU preflight (`/cache` -> `/wc_cache`, `.entrypoint([])`, runtime-only cache env vars to prevent Modal bootstrap from populating volume mount paths).
3. **`src/wc_spec/eval/model_eval.py` & `src/wc_spec/eval/score_modal_day1.py`** — Identical SFT/eval prompt builder, anti-cheat-preserving Lean proof extractor (never strips `sorry`/`Classical`/`native_decide`/prompt injections), unbiased & empirical `pass@k` evaluator live against local CPU Lean `4.36.0` + `AletheiaPureInitAdapter`, separation of genuine `R1` static cheats / compiled forbidden axioms from Lean `R4` compile-error `sorryAx` recovery, behavioral telemetry, and Markdown report generator.
4. **`results/day1_modal_ft_metrics.json` & `results/DAY1_MODAL_FT_SMOKE.md`** — Full verified Zero-Shot vs 1-Seed LoRA SFT metrics across all `120` fresh Pure-`Init` Lean `4.36.0` tasks (`3` seeds × `4` tiers × `4` candidates = `960` live Lean `4.36.0` kernel verifications).
5. **`tests/test_spec_v1.py`** — Extended to `6/6` deterministic test suites covering `model_eval.py` prompt formatting, proof extraction, anti-cheat pass-through, full-declaration `R2` flagging, and unbiased `pass@k`.

## 2. Live Modal `H100` & Live Lean `4.36.0` Kernel Results

- **Base Model:** `google/gemma-4-E4B-it` (`ft-gemma`, ungated HF weights, `14.92 GB`, cached once on `wc-spec-hf-uv-cache`, loaded in `11.5s`).
- **Training Run (`seed=42`, `0`-leak `ground0` corpus):**
  - Uniform LoRA `r=16, alpha=32, dropout=0.05` on `language_model` attn+MLP (`34,881,536 / 7,975,982,368` = `0.437%` trainable, `0` vision/audio params).
  - `2,008` clean `<=1024`-tok tactic examples (`0` AST & `0` 13-gram overlap vs all `120` eval tasks); `70` optimizer steps (`eff_batch=16`, `1,120` pairs, `lr=1e-4` cosine, assistant-only loss); loss **`1.3939 -> 0.6361`** (min `0.3596`); **`2,912 / 2,912` `BOS=2` checks PASS (`0` violations)**; peak VRAM **`32.52 GB` allocated / `74.05 GB` reserved**.
  - Wall-time: Load `11.5s` + Zero-Shot `120x4` gen `243.4s` + SFT `239.9s` + Post-SFT `120x4` gen `240.4s` = **`749.2s`** (**`$0.82`** @ `$3.95/hr`).
- **Live Lean `4.36.0` Kernel + `R1–R5` Oracle Verification (`960` attempts, `0` local GPU, `14/14` R5 attacks + `3/3` kernel tripwires CAUGHT):**
  - **Zero-Shot Base:** `pass@1` = **`0/120` (`0.0%`)**, `pass@4` = **`0/120` (`0.0%`)** (`T1–T4` all `0/30`; seeds `42/1337/2026` all `0/40`; `4` `R1` `sorry` cheats, `2` `R2` `def`/`end` rejects, `46` Mathlib tactic hallucinations, `199` prose comment leaks, `0` `omega` uses).
  - **Post-1-Seed LoRA SFT (`seed=42`):** `pass@1` = **`0/120` (`0.0%`)**, `pass@4` = **`1/120` (`0.8%`)** (`T1` `1/30` `3.3%`, seed `2026` `1/40` `2.5%`, verified `fresh_s2026_T1_00`, observed axioms `{'propext': 1, 'Quot.sound': 1}`, **`0` forbidden axioms**; `R1` explicit cheats **`4 -> 0`**, `R2` decl rejects **`2 -> 0`**, Mathlib hallucinations **`46 -> 0`**, prose leaks **`199 -> 0`**, `omega` adoption **`0 -> 86`**, mean chars **`508.3 -> 332.5`**).
  - **Honest Scientific Takeaway:** Confirms contamination-proof difficulty (`0/120` zero-shot even at `pass@4`) and shows 70-step SFT locks in Pure-`Init` format/purity (`0` cheats/Mathlib/prose) while motivating **Stage-2 Offline GRPO / Lean-kernel RLVR**, **multi-turn REPL error-repair**, `enable_thinking=True`, and Day-2 `Gemma-4-26B-A4B-it` / `Inkling-2-Mini` + `SpectralLoRAPlan` ablations.

## 3. Verification Gates & GitHub Updates

- **`tests/test_spec_v1.py` (`6/6` suites):** **5/5 bit-identical PASS** across `3x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (report digest `5775d37f42317a843e6f37c64559f1b29b1b3b99345c9ded63da7ef19fa3cb41`).
- **`aletheia audit-check --safety-scan --include-host-hygiene`:** **`PASS`** (`34` files, `17` `.py`, `3` `.json`, `0` leaks, `0` safety findings, `0` bare asserts, `0` pycache, `0` path findings, `0` symlinks).
- **Issue #1 (Track/Model & Modal Findings):** `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7369953498`
- **Issue #3 (Live Zero-Shot vs 1-Seed SFT Eval Results):** `https://github.com/Foundation-0/wc-spec/issues/3#issuecomment-7369954150`
