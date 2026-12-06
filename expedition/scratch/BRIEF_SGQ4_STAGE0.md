# Project `SiliGoedel-Qwen4` (`EXP-SGQ4-V1`) — Stage 0: Scientific Preregistration, Clean Apache-2.0 Pure-`Init` Corpus + Anti-Hack Lean `4.36.0` Verifier Server + Modal H200 Harness (`$0.00` Live Spend)

## Mission & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`, `profiles/probe.md`, and `$HOME/Projects/expedition/scratch/QWEN4_SILIGOEDEL_FEASIBILITY.md` first.
- **STRICT ZERO LIVE SPEND (`$0.00`):** DO NOT deploy or invoke live Modal GPUs yet! Stage, preregister, build, and locally test every component so it is ready for blinded H4 pre-spend audit (`CLEAR_FOR_LIVE_SPEND 0|0`).
- **MODAL PROFILE SAFETY (HARD INVARIANT):** Pin `--profile ahraz-arifuddin` fail-closed (`sys.exit(2)` if `mlabs` or anything other than `ahraz-arifuddin`). Never read/print `chabi/*` or `credentials.toml`.
- **STRICT TOS & LICENSE QUARANTINE (ZERO TAINT):**
  - **STRICTLY EXCLUDE** ALL `HOLD_PRIVATE_TOS` Meta API outputs (`staged_phase2*`, `ahrazzle/verified-reasoning-lean4-v1`, any file with `0600`/Meta provenance), `CC BY-SA 4.0` (`Goedel-Prover-V3-train`, `Nemotron-Math-Proofs-v1`), `DeepSeek-Prover-V1` (`license:other`), and ambiguous `license:None` repos!
  - **ALLOW ONLY** clean Apache-2.0/MIT sources: our own `$HOME/Projects/{ground0,math0,bayt-al-hikma,incentre-lattices}` + `$HOME/Projects/expedition/studies/pc-wsc-{seq,v1}` + `studies/ground0-para-polytr` (once `audit-check`/provenance-verified) + Apache-2.0 `project-numina/NuminaMath-LEAN` & `internlm/Lean-Workbook`.

## Workspace & Deliverables (`$HOME/Projects/expedition/studies/siligoedel-qwen4/`)

### 1. Immutable Scientific Preregistration (`SOP-12` + `AUDIT_LOG.md` + `EXPERIMENTATION_QUEUE.md`)
- Write **`PREREG_SGQ4_V1.md`** + **`prereg_sgq4_v1.json`** defining the 4-stage ladder, explicit falsifiable hypotheses, matched controls, hard budget caps, and strict kill gates:
  - **Target Ladder (Honest Law-4 Benchmarks):**
    1. **Pure-`Init` Lean `4.36.0` Held-Out Suite** (zero Mathlib, strict module-disjoint split, verified by `lean` + `leanchecker --fresh` with `[]` / allowed axioms, `0` `sorry`/`axiom`/`native_decide`): primary target to crush `SiliGoedel-V3` (`3/6` zero-think) and base `Qwen4-35B-A3B`.
    2. **Mathlib Formal Math Held-Out Slice** (`NuminaMath-LEAN` eval + `MiniF2F-test` clean held-out benchmark, strictly deduped against training set by normalized statement SHA-256!): benchmark against base `Qwen4-35B-A3B`, `SiliGoedel-V3` (`PPL 2.8848`), and original `Goedel-Prover-SFT-7B` (`57.6%` MiniF2F Pass@32).
    3. **8 GiB Consumer-GPU Compiled Deployment** (`.slqw v4` + `PC-WSC` Dual-Gram `G_dual` + `B1` MoE expert precision + CPU-mmap `20.48B` PLE + `K=1` LoRA + `sm_86` kernel): peak VRAM `<= 7.5 GiB` on RTX 3080, real measured `NVML J/tok` & `tok/s`, and Lean-certified quantization perturbation bound.
  - **5-Technique Research Braid:**
    1. Clean Apache-2.0/MIT Dual-Track Curriculum (Pure-`Init` `4.36.0` + Mathlib `NuminaMath-LEAN`/`Lean-Workbook`)
    2. Multi-Turn Compiler-Feedback Self-Repair + `<=6/8` Adaptive Difficulty Filtering (Goedel-V3 mechanism, clean-room!)
    3. Router-Aware + CPU-PLE-Frozen MoE LoRA (`Qwen4-35B-A3B` on `1x H200` `141 GiB`) + Dual-Gram `G_dual` anti-forgetting regularization (`PC-WSC`/`W8`)
    4. Closed-Loop Pure-`Init` Lean `4.36.0` Verifier GRPO (`TRL AsyncGRPOTrainer` + `vLLM`, shaped anti-hack reward, gated strictly on Stage-1 lift!)
    5. `.slqw v4` + `PC-WSC` Dual-Gram + `Had163` + `B1` MoE 8 GiB Compression + `2B` MTP Speculative Proof Drafting!
  - **Hard Stage Budgets (Modal H200 `ahraz-arifuddin`, `$212` balance):**
    - Stage 0 Baseline (`Qwen4-35B-A3B` FP8/BF16 zero-shot & 3-turn compiler-repair): hard cap **`$4.00`** (~30–45 min)
    - Stage 1 LoRA / Adaptive Rejection-SFT: hard cap **`$18.00`** (gated on Stage 0 completion)
    - Stage 2 Pure-`Init` Lean `4.36.0` Verifier GRPO: hard cap **`$65.00`** (gated strictly on Stage 1 clearing Pass@8 lift kill gate!)
    - Stage 3 `.slqw v4` + `PC-WSC` 8 GiB Quant + Eval: hard cap **`$20.00`** (or Brev RTX PRO 6000 `$10.00`).
- Append `EXP-SGQ4-V1` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and log Preregistration SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

### 2. Clean Apache-2.0/MIT Pure-`Init` Lean `4.36.0` Corpus & Split Builder (`sgq4_dataset.py`)
- Deterministically harvests, provenance-filters, deduplicates, and splits our clean open Pure-`Init` Lean `4.36.0` files (`ground0`, `math0`, `bayt-al-hikma`, `incentre-lattices`, `pc-wsc-seq`, `ground0-para-polytr`):
  - Hard-rejects ANY path matching Meta / `staged_phase2*` / `verified-reasoning-lean4` / `chabi` / `0600` private perms or non-Apache/MIT license!
  - Extracts `(module, theorem_name, context_prefix, statement_signature, proof_body)` records cleanly using nested-comment & string-aware Lean parsing.
  - Enforces **strict module-level disjoint splits** (`train` / `val` / `test_pure_init`) with exact normalized-statement SHA-256 deduplication so **ZERO** theorem statements or helper modules leak into `val` or `test_pure_init`!
  - Emits deterministic JSONL manifests + `dataset_summary.json` (`allow_nan=False`, `payload_sha256`).

### 3. Hardened Anti-Reward-Hack Lean `4.36.0` Verifier & GRPO Reward Engine (`sgq4_lean_verifier.py`)
- The exact verifier used identically for **Stage-0/1/2/3 evaluation AND TRL `AsyncGRPOTrainer` reward**:
  - Checks theorem-statement immutability (model CANNOT alter the theorem header/statement to prove `True` instead!).
  - Uses nested-comment & string-literal-aware static pre-filter rejecting `sorry`, `admit`, `sorryAx`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `set_option`, `macro`/`elab` smuggling!
  - Compiles with `lean` in an isolated temp dir (strict wall-clock timeout + RSS cap, `0` network, `0` filesystem writes outside sandbox) AND verifies the compiled `.olean` with live **`$HOME/.local/bin/leanchecker --fresh`** + live `#print axioms` checking ONLY Pure-`Init` `[]` (or explicit Mathlib standard axioms `[propext, Classical.choice, Quot.sound]` in Mathlib mode — ZERO `sorryAx` or custom axioms!).
  - Computes exact deterministic shaped reward (exact integer/rational basis points internally so zero floating-point non-determinism in reward gates!).

### 4. Stage 0+1 Modal H200 Runner Skeleton (`modal_sgq4_stage01.py`, `$0.00` Live Spend)
- Fail-closed `--profile ahraz-arifuddin` guard (`mlabs` hard-rejected!), explicit `--hard-budget-usd` + timeout guard, `Qwen/Qwen4-35B-A3B` CPU-PLE + `1x H200` (`141 GiB`) config, multi-turn compiler-repair loop (`draft -> lean err -> patch`), `NvmlEnergyMonitor` telemetry with `Lock`, and `--dry-run` / `--cpu-selftest` mode.

## Local Zero-Spend Verification Gates (`$0.00`)
- Run `sgq4_dataset.py` cleanly across our local Apache-2.0/MIT repos -> confirm `0` Meta/private contamination, `0` train/val/test statement overlap, deterministic `3x -I` bit-exact manifest!
- Run `test_sgq4_stage0.py` (`0` bare `assert`s, `3x -I` bit-exact) including **live `lean` + `$HOME/.local/bin/leanchecker --fresh RC=0`** verification of real Pure-`Init` theorems from our corpus AND **>= 12 R5 Anti-Reward-Hack negative controls**:
  1. `sorry` / `admit` proof
  2. `axiom` / `sorryAx` smuggling
  3. `native_decide` cheat
  4. Statement-header tampering (`P -> True`)
  5. Comment/string-wrapped `sorry` vs real `sorry`
  6. `set_option` / `unsafe` / `implemented_by` / `extern` / `macro` bypass
  7. Infinite-loop timeout guard
  8. `mlabs` Modal profile rejection (fail-closed!)
  9. Meta `HOLD_PRIVATE_TOS` file injection into dataset builder (MUST hard-reject!)
  10. Cross-split statement leak injection (MUST hard-reject!).
- Clean `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` `/home/<user>` literals, generate `SHA256SUMS` (`sha256sum -c` OK), and pass `$HOME/.local/bin/aletheia audit-check`.
- Write concise receipt to `$HOME/Projects/expedition/scratch/SGQ4_STAGE0_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, dataset counts, verifier R5 + `leanchecker` pass counts, prereg + receipt SHA-256s) AND `swarm_wait` in the same response.
