# Worker Brief: `ml-silqing-lamq-s240` — Pillar A `Silqing-2.1` / `SiliQuant` Track S240 (`EXP-Q117b`: `LAMQ` Asymmetric Layer-Sensitivity + Tiered `lm_head` + `L18` PKM Protection Transfer on Real `Inkling-2-Mini`)

## 0. Mandatory Profile, `K-06` Solo GPU0 & Strict Rules
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (`L1..120`, Kaizen Cycle #57 hardened!).
- **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** Strictly ZERO Claude!
- **NO HF UPLOAD OR GIT PUSH** — Stage-1 R2-ready engineering & live RTX 3080 verification track ONLY!
- **You own solo GPU0 (`K-06`, currently `2 MiB / 8192 MiB` idle).** Wrap EVERY multi-GB PyTorch/CUDA execution inside:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- ...`
- Write ALL deliverables exclusively inside `$HOME/Projects/expedition/track-s240-silqing-lamq/` (ZERO model weights saved inside `expedition/`, ZERO `.pyc`, ZERO ELF binaries left after `make clean`, ZERO host-path leaks!).

## 1. Scientific Mission (Read `WAVE30_0THERNES_MAPS_INKLING_LAMQ.md` First!)
Read `$HOME/Projects/expedition/scratch/WAVE30_0THERNES_MAPS_INKLING_LAMQ.md` (`<=120L` slices) and inspect our verified `Silqing-2.0` codebase (`$HOME/Projects/expedition/track-s232-silqing-v2/` + read-only local `Inkling-2-Mini` HF cache / `$HOME/hf-releases/staging-silqing-2.0/`).

`shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB` achieves `78.78%` Macro-4 (`-2.88 pp` vs BF16) in `3.88 GB` RAM + `5.60 GB` flash (`9.45 GB` total vs our `Silqing-2.0` uniform `.slqi` `12.068 GB` disk / `6.122 GiB` VRAM) using a sharp **asymmetric sensitivity profile**:
- Early layers `L0..L5`: aggressive `2-bit` (`ht2`), ramping to `L20..L23` `3–4-bit` (`ht3`/`rtr4`),
- Attention projections: `v_proj` `17/24` at `8-bit` + `7/24` at `6-bit`, `o_proj` `8b`/`6b`,
- `L18` PKM memory layer: protected (`int4+fp16`),
- `lm_head`: frequency-tiered (`8-bit` top tokens $\to$ `2-bit` tail tokens)!

Build `$HOME/Projects/expedition/track-s240-silqing-lamq/` to **steelman and rigorously test on real `Inkling-2-Mini` on RTX 3080** whether transferring this **LAMQ asymmetric bit-allocation curve** into **our `SiliQuant` orthogonal Hadamard / `Had.16.3` `.slqi` quantizer** strictly dominates uniform `SiliQuant` on the **Size vs Quality Pareto frontier** (honestly measuring BOTH wins and any regressions!):
1. **Four Matched Controlled Arms on Real `Inkling-2-Mini` (Same Held-Out Splits, Same Seeds, Exact Accounting):**
   - **Arm 0 (`BF16 / FP32 Reference`):** Exact unquantized anchor (or reuse verified reference baseline from `Silqing-2.0` if identical split/seed — verify bit-identical evaluation!).
   - **Arm 1 (`Uniform-SiliQuant` — `Silqing-2.0` Baseline):** Uniform 4-bit `SiliQuant` `Had.16.3` weight allocation + BF16 `embed`/`lm_head`/`L18` PKM (`~12.07 GB` total footprint).
   - **Arm 2 (`LAMQ-Profile SiliQuant` — Asymmetric Depth + `v_proj/o_proj` + Tiered `lm_head`):** Applies the exact `LAMQ` sensitivity profile inside `SiliQuant` orthogonal rotation (`L0..5` 2-bit Hadamard, `L6..19` 3-bit, `L20..23` 4-bit, `v_proj`/`o_proj` 6–8 bit, `L18` PKM protected 4-bit+fp16 keys, frequency-tiered `lm_head` 8b/4b/2b — targeting **`<= 8.0 GB` total footprint, >=33% smaller than `Silqing-2.0`!**).
   - **Arm 3 (`Matched-Bit-Budget Control` — Inverted/Shuffled Depth Profile):** EXACT SAME total byte budget (`±0.5%`) as Arm 2, but with **INVERTED depth allocation** (`L0..5` 4-bit, `L20..23` 2-bit) + **UNPROTECTED `v_proj`/`o_proj`** — a matched null proving causally whether `LAMQ`'s specific early-2b / late-4b + `v_proj`/`o_proj` sensitivity curve actually drives the quality gain vs generic bit-budget!
2. **Evaluations (Strictly Held-Out, Honest Law-4 Reporting):**
   - Exact effective `bpw` and byte footprint breakdown (hot RAM vs cold/expert vs `embed`/`lm_head`/`L18` PKM),
   - WikiText-2 held-out NLL/PPL (exact matched split),
   - GSM8K held-out NLL,
   - Passkey NIAH (`40/40` test with `3b/3b` KV compatibility!),
   - ARC-Easy (`64` items),
   - Real `100 Hz` NVML telemetry (`KNOWN_THROTTLE_MASK=0x7FFULL`, `fn_thr_` fail-closed, `unk=0`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`), clean GPU teardown (`memory_allocated()==0`, `nvidia-smi < 50 MiB`).
3. **Preregistered Falsifiable Kill Gates (`PREREGISTRATION.json` — Write BEFORE Live GPU Runs!):**
   - **`KG-SL21-1` (Footprint Reduction):** Arm 2 total weight bytes `<= 0.70 * Arm 1` (`>= 30%` smaller than uniform `Silqing-2.0`!) AND exact parameter-weighted `bpw` audited to `<1e-6`.
   - **`KG-SL21-2` (Quality Preservation):** Arm 2 WikiText-2 NLL delta `<= +0.050` vs Arm 1 (`Uniform-SiliQuant`), Passkey `>= 38/40`, AND GSM8K NLL delta `<= +0.050`.
   - **`KG-SL21-3` (Causal Sensitivity Proof vs Inverted Null):** Arm 2 strictly beats matched-byte-budget Arm 3 (inverted depth + unprotected `v_proj`/`o_proj`) on WikiText-2 NLL (`delta_NLL(Arm3 - Arm2) >= +0.020`) AND GSM8K NLL (`>= +0.015`).
   - **`KG-SL21-4` (Hygiene, R5, `3x -I` Parity, `audit-check`):** `>= 30` domain-valid R5 must-fail controls (ZERO synthetic `require_ok(False)`!), structural AST self-audit, `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` `_strict_json_eq(rederived, verdict)` + `test_s240_cpu.py`, `aletheia audit-check PASS` (`0` weights, `0` `.pyc`, `0` leaks), `nvidia-smi < 50 MiB`.

## 2. Handoff
Write `PREREGISTRATION.json`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md` (with synced prose + exact `Silqing-2.0` vs `Silqing-2.1 (LAMQ-SiliQuant)` vs `LAMQ` public table), then close with `post_message` (`<=8L / <=1,500 B` `[done]` with kill-gate verdicts, exact byte footprints, WT2/GSM8K/Passkey/ARC-E across all 4 arms, `3x -I`, R5 count, `audit-check PASS`, GPU0 MiB, and SHA-256s) + `swarm_wait` in the same final turn.
