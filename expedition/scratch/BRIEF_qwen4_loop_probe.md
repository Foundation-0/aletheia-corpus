# Brief: PI Insight Cave-Expedition (`SOP-12` Auto-Dispatch) — `SiliLoop` Adaptive Looping on `Qwen4-35B-A3B` (`256E` MoE + `GDN` + `8 GiB` Quant-Recovery!)

## PI Hypothesis
*"qwen4 has same active params as inkling 2 mini so i think we can do it. plus inkling mini had looping on top of those params (would that add value to qwen4??)"*

## Hard Guardrails (`SOP-12`, `Law 2`, `Law 2b`, `Law 3`, `Law 4`, `Law 5`, `H4`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **HARD `H4` ZERO-CLAUDE RULE:** Zero Claude anywhere (model arch / quantization / inference)!
- **STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO bare `assert`s, `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`).**
- **STRICT ZERO-PEEKING SELECTION:** Select any hyperparams/loop-gates ONLY on primary seeds (`0..4`), evaluate ONCE on held-out blind (`10..14`) and fresh blind (`20..24`). Report ALL honest kills, failures, and trade-offs!
- **SOP-12 Disk Capture:** Append preregistered card `EXP-SILIQWEN4-LOOP-MOE` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log Preregistration Amendment + SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`!

## Exact Research & Experimental Plan
1. **Audit Our Existing `Moissanite-Labs/sililoop` Codebase & `Inkling-2-Mini` / `Qwen4-35B-A3B` Architecture Parity:**
   - Inspect `$HOME/Projects/sililoop` (or via `gh api` / local checkouts; bounded `<=120L` slices, `0` weight downloads!) to extract our already-verified `SiliLoop` primitives (`SlicedLoRALinear`, `Loop-C/D` buffers, `sync_loop_cd_buffers`, adaptive halting, memory overhead).
   - Verify exact active-parameter & architecture comparison between `Inkling-2-Mini` (check `scratch/`/`cartography/` or `tools/tavily_client.py` if needed, `0` guessing!) and `Qwen/Qwen4-35B-A3B` (`~2.8–3.3B` active, `30L` GDN + `10L` QSA, `256E` top-8 MoE, `4`-stream GatedResidual, `MTP`, `PLE`).
   - Identify exact **architectural obstructions** to looping a pretrained `Qwen4-35B-A3B`:
     (a) `GDN` recurrent state `S_l` corruption if looped naively vs **Shadow-`GDN` (read-only inner loops `1..K-1`, commit `S_l` ONLY on final pass `K`)**!
     (b) `QSA` KV-cache bloat/mismatch across loops vs **final-pass KV commit** (or MoE-only / middle-block looping)!
     (c) Pretrained depth-distribution shift (zero-shot looping degrades unadapted weights) vs **`SiliLoop` `<1%` Sliced-LoRA + residual alpha gate (`alpha_0 = 0` identity init — guaranteed zero degradation at step 0!)**!
     (d) Exact `int`/`fractions.Fraction` VRAM overhead of adding `SiliLoop` (`r=16/32` Sliced-LoRA on looped block) to an `8 GiB` `Qwen4-35B-A3B` (`<25–60 MB` = `<0.8%` of `8 GiB` VRAM!).

2. **Live `$0` CPU Falsifiable Benchmark (`scratch/probe_qwen4_sililoop.py`, `15` seeds: `0..4` primary -> `10..14` & `20..24` blind):**
   Build a faithful micro-architecture matching `Qwen4-35B-A3B`'s exact structural primitives (`3:1` linear-recurrent GDN state + full-attn QSA + `4`-stream residual + sparse `top-k` routed MoE with `E=32..64` experts) pretrained at `K=1` (standard single-pass), THEN freeze base weights and test **6 arms** on (i) multi-step algorithmic/compositional reasoning (`easy` + `hard` mixed tokens) AND (ii) **heavy `2.0 bpw` (`D₄`/`E₈` + `H64`) quantization-recovery**:
   - **Arm L0 (`K=1` Base BF16 & `2.0 bpw` Quantized):** Single-pass baselines (reference ceiling & compressed baseline).
   - **Arm L1 (Naive Zero-Shot Loop `K=2`, mutating GDN state):** Honest kill gate — measure exact state corruption & distribution-shift degradation!
   - **Arm L2 (Shadow-GDN Zero-Shot Loop `K=2`, no adapter):** Isolate whether shadow-`GDN` alone helps or still fails due to pretrained depth shift!
   - **Arm L3 (`SiliLoop` Identity-Init `Sliced-LoRA` + Shadow-`GDN`, `K=2, 3` on BF16 Base):** Test whether `<=1%` adapter params + `K=2,3` looping:
     - Beats `L0` single-pass on multi-step reasoning (`iso-VRAM`!), AND
     - **Recruits distinct experts across loops** (measure exact `novel_expert_fraction` & `effective_active_experts > top-k`!).
   - **Arm L4 (`SiliLoop` + `D³` / `M₃` Adaptive Early-Exit Gate):** Easy tokens exit at `K=1`, hard tokens loop to `K=2..3` — measure exact **quality-vs-average-loops Pareto gain** (`avg_loops` vs fixed `K=2,3`)!
   - **Arm L5 (THE 8GB BANKAI KILLER TEST — `2.0 bpw` Quantized Base + Frozen `D₄`/`E₈` Weights + `SiliLoop` `K=2` `Sliced-LoRA`):** Compare `2.0 bpw` `K=1` vs **`2.0 bpw` `K=1` + `Sliced-LoRA` (iso-param control!)** vs **`2.0 bpw` `K=2` `SiliLoop` (exact same adapter params, adding looping!)**! Does looping on top of heavily quantized `2.0 bpw` MoE weights genuinely recover MORE quantization loss than an iso-parameter `K=1` LoRA adapter?! (That isolates the EXACT pure value of looping vs adapter params!)

3. **Deliverables & Hygiene Gate:**
   - Script: `$HOME/Projects/expedition/scratch/probe_qwen4_sililoop.py` (`3x -I` bit-exact, `0` bare `assert`s, `15` seeds).
   - Report: `$HOME/Projects/expedition/scratch/QWEN4_SILILOOP_VALUE_PROBE.md` (honest `GO`/`CONDITIONAL`/`KILL` recommendation for adding `SiliLoop` to `SiliQwen-4` BANKAI, exact Brev `sm_120` training time/cost estimate for `Sliced-LoRA` loop adaptation if `GO`!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/QWEN4_SILILOOP_VALUE_PROBE.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths, `PYCACHE=0`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report/script paths, SHA-256s, exact `L0..L5` blind verdicts (esp. iso-param `L5` quant-recovery & novel-expert recruitment!), and honest `GO`/`KILL` verdict, then call `swarm_wait`.
