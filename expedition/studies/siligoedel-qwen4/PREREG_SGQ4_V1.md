# Preregistration: `EXP-SGQ4-V1` — `SiliGoedel-Qwen4` Clean-Room Apache-2.0 Pure-`Init` Lean `4.36.0` Theorem Prover & 8 GiB `.slqw v4` Compiled Prover

- **Study ID:** `EXP-SGQ4-V1`
- **Project:** `SiliGoedel-Qwen4`
- **Workspace:** `$HOME/Projects/expedition/studies/siligoedel-qwen4/`
- **Timestamp (UTC):** `2026-12-06T10:55:00Z`
- **Status:** `PREREGISTERED_STAGE0_ZERO_SPEND` (locked prior to any live cloud execution; `$0.00` live spend, `0` Modal deployments until blinded H4 pre-spend audit issues `CLEAR_FOR_LIVE_SPEND 0|0`)
- **Base Model:** `Qwen/Qwen4-35B-A3B` (BF16 `105.84 GiB`, Apache-2.0) & `Qwen/Qwen4-35B-A3B-FP8` (`56.02 GiB`, Apache-2.0): `56.82B` total = `35B` MoE (`~3.0-3.8B` active, `256` routed + `1` shared, top-8, `40L` = `10x(3 GDN + 1 QSA)`, `H=2048`, `I_exp=512`, `hc=4`) + `20.48B` `layers.1.ple` (`38.15 GiB` BF16, CPU-offloaded/frozen) + `2B` MTP (`1L`) + ViT (`1M` native ctx).

---

## 1. Hard Safety, License, and Budget Invariants

### 1.1 Modal Profile & Zero-Spend Staging Invariant
- **Modal Profile (FAIL-CLOSED):** Every cloud runner entrypoint, CLI invocation, and subprocess MUST strictly enforce `--profile ahraz-arifuddin` and fail closed (`sys.exit(2)`) if `--profile`, `MODAL_PROFILE`, or `modal profile current` is `mlabs` or anything other than `ahraz-arifuddin`.
- **Credential Hygiene:** Zero reads, opens, or prints of `chabi/*` or `credentials.toml`.
- **Stage-0 Staging Spend:** Strictly **`$0.00` live spend** and **`0` Modal deployments** during Stage-0 staging and local testing.

### 1.2 Strict ToS & License Quarantine (Zero Taint)
- **STRICTLY EXCLUDED (`HARD_REJECT` in `sgq4_dataset.py`):**
  1. All `HOLD_PRIVATE_TOS` Meta Model API outputs (`staged_phase2*`, `ahrazzle/verified-reasoning-lean4-v1`, any file/dir with Meta provenance or `0600`/`0700` private-quarantine permissions).
  2. All `CC BY-SA 4.0` datasets (`PrincetonPLI/Goedel-Prover-V3-train`, `nvidia/Nemotron-Math-Proofs-v1`).
  3. Custom/other-licensed datasets (`deepseek-ai/DeepSeek-Prover-V1`, `license:other`).
  4. Ambiguous `license:None` HF API repos (`Goedel-LM/Goedel-Pset-v1`, `Goedel-LM/Lean-workbook-proofs`).
  5. Any credential or secret path (`chabi`, `credentials.toml`, `.env`).
- **EXCLUSIVELY ALLOWED (Clean Apache-2.0 / MIT Only):**
  1. **Local Pure-`Init` Lean `4.36.0` Track (0 Mathlib):**
     - `$HOME/Projects/ground0` (Apache-2.0)
     - `$HOME/Projects/math0` (Apache-2.0, filtered strictly to Pure-`Init` zero-Mathlib / zero-`FormalConjectures` files)
     - `$HOME/Projects/bayt-al-hikma` (Apache-2.0)
     - `$HOME/Projects/incentre-lattices` (MIT)
     - `$HOME/Projects/expedition/studies/pc-wsc-seq` (Apache-2.0, blinded-audited)
     - `$HOME/Projects/expedition/studies/pc-wsc-v1` (Apache-2.0, local study)
     - `$HOME/Projects/expedition/studies/ground0-para-polytr` (Apache-2.0, `BLINDED_PASS 0|0`, `audit-check PASS`)
  2. **Public Mathlib Formal Math Track (Apache-2.0, Stage-1/2):**
     - `project-numina/NuminaMath-LEAN` (`104,155` rows, Apache-2.0)
     - `internlm/Lean-Workbook` (`25,214` HF rows, Apache-2.0)

### 1.3 Hard Stage Budgets (Modal H200 `ahraz-arifuddin`, `$212.00` Balance @ `$4.54/hr` / `$5.00/hr` Conservative)
| Stage | Scope | Hard Cap (USD) | Container Timeout Cap | Mandatory Gate |
|---|---|---:|---:|---|
| **Stage 0 (Staging)** | Local prereg, corpus/split builder, anti-hack Lean `4.36.0` verifier, Modal runner dry-run/selftest | **`$0.00`** | N/A (CPU-only local) | `3x -I`, live `leanchecker --fresh RC=0`, `>=12` R5, `SHA256SUMS`, `audit-check PASS` |
| **Stage 0 (Live Baseline)** | `Qwen/Qwen4-35B-A3B` FP8/BF16 zero-shot & 3-turn compiler-repair baseline (~30-45 min, `1x H200`) | **`$4.00`** | `2700s` (45m, worst-case `$3.75`) | Blinded H4 `CLEAR_FOR_LIVE_SPEND 0|0` |
| **Stage 1 (SFT)** | Dual-Track Adaptive Rejection-SFT (`<=6/8`) + Router-Aware CPU-PLE-Frozen MoE LoRA + Dual-Gram `G_dual` | **`$18.00`** | `10800s` (3h/run, budget-checked) | Stage 0 baseline completed & verified |
| **Stage 2 (GRPO)** | Closed-Loop Pure-`Init` Lean `4.36.0` Verifier GRPO (`TRL AsyncGRPOTrainer` + `vLLM`) | **`$65.00`** | `14400s` (4h/run, budget-checked) | **Strictly gated on Stage-1 clearing Pass@8 lift kill gate (`KG-SGQ4-3`)** |
| **Stage 3 (Quant/Deploy)** | `.slqw v4` + `PC-WSC` Dual-Gram + `Had163` + `B1` MoE 8 GiB compile + `2B` MTP + RTX 3080 NVML eval | **`$20.00`** (or Brev `$10.00`) | `10800s` (3h/run) | Stage 1 or Stage 2 verified checkpoint |
| **Total Ceiling** | Full 4-stage ladder | **`$107.00`** | `<= $107.00 / $212.00` | Reserves `>= $105.00` |

---

## 2. Five-Technique Research Braid

1. **Clean Apache-2.0/MIT Dual-Track Curriculum:** Pure-`Init` Lean `4.36.0` (zero Mathlib, zero external deps, instant kernel verification) braided with Apache-2.0 Mathlib (`NuminaMath-LEAN` + `Lean-Workbook`), strictly deduplicated by normalized statement SHA-256 across all splits.
2. **Multi-Turn Compiler-Feedback Self-Repair & `<=6/8` Adaptive Difficulty Filtering:** Clean-room implementation of iterative `draft -> lean error -> targeted patch` trajectories with `<=6/8` pass-rate filtering (retaining non-trivial solvable theorems while avoiding trivial memorization or dead problems).
3. **Router-Aware + CPU-PLE-Frozen MoE LoRA + Dual-Gram `G_dual` Anti-Forgetting:** Train `Qwen4-35B-A3B` on `1x H200` (`141 GiB`) with `20.48B` `layers.1.ple` frozen/CPU-offloaded (`~67.7 GiB` active BF16 footprint) plus Dual-Gram `G_dual` (`PC-WSC`/`W8`) anti-forgetting regularization protecting general reasoning and router balance.
4. **Closed-Loop Pure-`Init` Lean `4.36.0` Verifier GRPO:** `TRL AsyncGRPOTrainer` + `vLLM` driven by the exact identical hardened `sgq4_lean_verifier.py` reward server (`lean` + `leanchecker --fresh`, exact integer basis points `0..10000`, theorem-statement immutability, zero `sorry`/`axiom`/`native_decide`/`unsafe`/`set_option`/`macro` smuggling).
5. **`.slqw v4` + `PC-WSC` Dual-Gram + `Had163` + `B1` MoE 8 GiB Compression + `2B` MTP Speculative Proof Drafting:** Deploy compiled prover at `<= 7.5 GiB` peak VRAM on consumer 8 GiB RTX 3080 (`sm_86` kernel) with real `NvmlEnergyMonitor` telemetry (`J/tok`, `tok/s`, `Wh`) and Pure-`Init` Lean-certified quantization perturbation bounds.

---

## 3. Target Evaluation Ladder (Honest Law-4 Benchmarks) & Matched Controls

### 3.1 Three Benchmark Tiers
1. **Tier A — Pure-`Init` Lean `4.36.0` Held-Out Suite (`test_pure_init`):**
   - Zero Mathlib, strict module-level disjoint split (`train` / `val` / `test_pure_init`), `0` cross-split normalized-statement SHA-256 overlap.
   - Every candidate proof verified identically by `sgq4_lean_verifier.py`: statement-immutability check + comment/string-aware static anti-hack filter + isolated `lean` compile + live `$HOME/.local/bin/leanchecker --fresh RC=0` + live `#print axioms` restricted strictly to Pure-`Init` `[]` (or explicitly configured `[propext, Quot.sound]` for quotient theorems when allowlisted; default strict `[]` / `Pure-Init` zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
   - **Matched Anchors:** Base `Qwen/Qwen4-35B-A3B` (zero-shot & 3-turn repair) and `SiliGoedel-V3` (`3/6` zero-think on 6-thm Pure-`Init` probe).
2. **Tier B — Mathlib Formal Math Held-Out Slice:**
   - `project-numina/NuminaMath-LEAN` held-out eval split + clean `MiniF2F-test`, strictly deduplicated against all training rows by normalized statement SHA-256 (`0` leaks).
   - Verified under Mathlib axiom allowlist `[propext, Classical.choice, Quot.sound]` (strictly `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).
   - **Matched Anchors:** Base `Qwen/Qwen4-35B-A3B`, `SiliGoedel-V3` (`NuminaMath-LEAN` `PPL 2.8848`), and original `Goedel-Prover-SFT-7B` (`57.6%` MiniF2F Pass@32).
3. **Tier C — 8 GiB Consumer-GPU Compiled Deployment (RTX 3080, `7.71 GiB` usable):**
   - `.slqw v4` + `PC-WSC` Dual-Gram `G_dual` + `Had163` + `B1` MoE precision + CPU-mmap `20.48B` PLE + `K=1` LoRA + `sm_86` kernel + `2B` MTP speculative drafting.
   - Real measured `NvmlEnergyMonitor` telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_vram_gib <= 7.5`, `decode_tok_per_s`) with mandatory disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
   - Pure-`Init` Lean-certified quantization perturbation bound (`leanchecker --fresh RC=0`).

### 3.2 Matched Experimental Arms
- **`A0_base_zero`:** Base `Qwen/Qwen4-35B-A3B` zero-shot (`T=1` turn).
- **`A1_base_repair3`:** Base `Qwen/Qwen4-35B-A3B` 3-turn compiler-feedback self-repair (`draft -> lean err -> patch`).
- **`A2_sft_plain`:** Standard LoRA SFT ablation (no `<=6/8` adaptive difficulty filter, no Dual-Gram `G_dual` anti-forgetting).
- **`A3_sft_braid`:** Stage-1 Dual-Track Adaptive Rejection-SFT (`<=6/8`) + Router-Aware CPU-PLE-Frozen MoE LoRA + Dual-Gram `G_dual`.
- **`A4_grpo_braid`:** Stage-2 Closed-Loop Pure-`Init` Lean `4.36.0` Verifier GRPO initialized from `A3_sft_braid` (strictly gated on `KG-SGQ4-3`).
- **`A5_slqw4_8gb`:** Stage-3 `.slqw v4` + `PC-WSC` Dual-Gram + `Had163` + `B1` MoE 8 GiB compiled artifact + `2B` MTP speculative proof drafting.

---

## 4. Explicit Falsifiable Hypotheses & Nulls

1. **`H-SGQ4-1` (Stage-0 Anti-Hack & Clean-Room Determinism) vs `H0-SGQ4-1`:**
   - The Pure-`Init` corpus builder (`sgq4_dataset.py`) and anti-hack verifier (`sgq4_lean_verifier.py`) achieve `0` Meta/private contamination, `0` cross-split statement leaks, `3x -I` bit-exact manifests, `100%` catch rate across `>=12` R5 reward-hacking/quarantine/profile negative controls, and live `lean` + `leanchecker --fresh RC=0` verification of real corpus theorems.
   - *Null `H0-SGQ4-1`:* Any R5 bypass, cross-split leak, Meta/0600 admission, or `3x -I` non-determinism blocks all downstream live spend (`HOLD`).
2. **`H-SGQ4-2` (Stage-1 Adaptive Dual-Track LoRA + `G_dual` Lift) vs `H0-SGQ4-2`:**
   - On held-out `test_pure_init`, `A3_sft_braid` beats `A0_base_zero` by `>= +10.0 pp` Pass@8 AND beats `A1_base_repair3` by `>= +5.0 pp` Pass@8 (with `A3_sft_braid >= A2_sft_plain` on held-out general/Mathlib retention via Dual-Gram `G_dual`), while preserving `0` disallowed axioms and beating `SiliGoedel-V3` (`3/6`) on the 6-thm zero-think Pure-`Init` probe.
   - *Null `H0-SGQ4-2`:* If `A3_sft_braid` fails `< +10.0 pp` Pass@8 lift over `A0_base_zero`, **KILL Stage 2 GRPO** (`$65.00` saved) and report honest `PARTIAL` or `FALSIFIED`.
3. **`H-SGQ4-3` (Stage-2 Closed-Loop Pure-`Init` Verifier GRPO Lift) vs `H0-SGQ4-3`:**
   - Gated strictly on `H-SGQ4-2` passing: `A4_grpo_braid` improves `test_pure_init` Pass@1 by `>= +5.0 pp` and Pass@8 by `>= +4.0 pp` over `A3_sft_braid` with `0` reward-hacking escapes (`100%` of accepted proofs passing `leanchecker --fresh RC=0` and exact statement-immutability checks) and without regressing Mathlib held-out accuracy by `> 1.5 pp`.
   - *Null `H0-SGQ4-3`:* If GRPO yields `< +4.0 pp` Pass@8 lift or any verifier-escape discrepancy between training reward and `leanchecker --fresh`, halt GRPO and retain `A3_sft_braid`.
4. **`H-SGQ4-4` (Stage-3 8 GiB Consumer-GPU Deployment Parity) vs `H0-SGQ4-4`:**
   - `A5_slqw4_8gb` executes on an 8 GiB RTX 3080 at peak VRAM `<= 7.5 GiB` with `telemetry_complete=True` real NVML energy readings, retains within `<= 3.0 pp` Pass@8 of its unquantized BF16 parent (`A4_grpo_braid` or `A3_sft_braid`), beats `SiliGoedel-V3` on Pure-`Init` and `NuminaMath-LEAN` PPL (`< 2.8848`), and carries a `leanchecker --fresh RC=0` quantization perturbation certificate.
   - *Null `H0-SGQ4-4`:* If peak VRAM `> 7.5 GiB` or Pass@8 drops `> 3.0 pp`, disclose the exact bottleneck honestly under Law 4.

---

## 5. Pre-Registered Kill Gates

| Gate ID | Stage Scope | Exact Falsifiable Criterion |
|---|---|---|
| `KG-SGQ4-0` | Stage 0 (Local `$0.00`) | Clean Apache-2.0/MIT Pure-`Init` dataset (`0` Meta/private taint, `0` non-Apache/MIT, `0` cross-split statement overlap, `3x -I` bit-exact SHA-256). |
| `KG-SGQ4-1` | Stage 0 (Local `$0.00`) | Hardened `sgq4_lean_verifier.py` passes live `lean` + `leanchecker --fresh RC=0` on real corpus theorems AND catches `100%` of `>=12` R5 negative controls (including `sorry`, `admit`, `axiom`/`sorryAx`, `native_decide`, statement tamper `P -> True`, comment/string-wrapped `sorry` vs real `sorry`, `set_option`/`unsafe`/`implemented_by`/`extern`/`macro`, timeout guard, `mlabs` profile reject, Meta `HOLD_PRIVATE_TOS` file reject, cross-split leak reject). |
| `KG-SGQ4-2` | Stage 0 (Local + Live `<= $4.00`) | Modal runner strictly pinned to `--profile ahraz-arifuddin` (`RC=2` on `mlabs`/other), hard budget & timeout enforced, `$0.00` live spend & `0` deployments during staging; live Stage-0 baseline completes `<= $4.00` with `telemetry_complete=True` NVML & clean teardown. |
| `KG-SGQ4-3` | Stage 1 (Live `<= $18.00`) | **Mandatory Gate for Stage 2:** `A3_sft_braid` achieves `>= +10.0 pp` Pass@8 over `A0_base_zero` on `test_pure_init` (`leanchecker --fresh RC=0`, `0` axiom violations) AND `<= $18.00` spend. Failure **HALTS Stage 2**. |
| `KG-SGQ4-4` | Stage 2 (Live `<= $65.00`) | `A4_grpo_braid` achieves `>= +5.0 pp` Pass@1 and `>= +4.0 pp` Pass@8 over `A3_sft_braid` on `test_pure_init` with `0` reward-hack escapes (`leanchecker --fresh` agreement `100%`) AND `<= $65.00` spend. |
| `KG-SGQ4-5` | Stage 3 (Live `<= $20.00` + Local RTX 3080) | `A5_slqw4_8gb` peaks `<= 7.5 GiB` VRAM on 8 GiB RTX 3080, retains within `<= 3.0 pp` Pass@8 of BF16 parent, beats `SiliGoedel-V3` (`PPL < 2.8848` & Pure-`Init` `> 3/6`), passes real NVML `telemetry_complete=True`, and passes Lean quantization-bound `leanchecker --fresh RC=0`. |
| `KG-SGQ4-6` | All Stages | Hygiene & audit closure: `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `BARE_ASSERT=0`, `0` unix home-path literals, `SHA256SUMS` `sha256sum -c` OK, `aletheia audit-check PASS`. |
