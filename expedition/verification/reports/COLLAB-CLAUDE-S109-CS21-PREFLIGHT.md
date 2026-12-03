# COLLAB-CLAUDE-S109-CS21-PREFLIGHT — `PREREG-S109` `CS-21`, `CS-08`, & Swappability Audit

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S109_MINIMAL_MEDIUM_CORE_AND_TRANSLATOR.md` (75 lines)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** Claude Code CLI `2.1.332` (`claude -p`, `--effort medium`, `--tools "Read,Grep,Glob"`, read-only, zero model/harness identity in prompt)
- **Verdict:** **`AMEND_BEFORE_GPU`** *(question is sound and testable; becomes `BLOCK_INVALID_DESIGN` only if `B2` modular contract is rejected; applying `B1–B5`, `H1–H3`, and `H5` reaches `CLEAN_TO_RUN`!)*

---

## Executive Summary

`PREREG-S109` enforces `CS-21` only via a parameter count (`:11`) and promise (`:13`), lacking converter-only/ablated-Core controls, training/inference FLOP accounting, non-parametric script bit accounting, a zero-retrain swap test, and a modularity contract stopping Arm D's encoder from solving tasks inside its `~1,500–6,900`-bit continuous residual. As written, positive `H9b`/`H9c` results could not be credited to the Core.

---

## 1. Blocking Findings (`B1–B5`, All With Concrete Drop-In Amendments)

### `B1` — Missing Converter-Only & Ablated-Core Controls (`:9-13, :43-47`)
- **Defect:** In Regime II, Arm C's `4M` translator (`:46`) and Arm D's `4M` bridge (`:47`) read raw text and can solve arithmetic/tasks themselves (constant-folded IR or answer-in-residual), turning the `11M` Core into a pass-through. `:12` promises DPI-vs-Core decomposition without defining a method.
- **Required Amendment (`§CS21-CTRL`):** Mandate `CB-1` Converter-Only (Core = identity), `CB-2` Frozen-Random-Core, `CB-3` Core-Lesion at eval (batch-shuffled & dataset-mean states), `CB-4` Arm D channel ablations (residual=0 / skeleton=0), and `CB-5` Oracle-IR (`DPI_loss := acc(oracle-IR) - acc(learned translator)`, `Core_error := 1 - acc(oracle-IR)`). **Gate:** credit to Core ONLY if `acc(arm) - max(CB-1, CB-2) >= 10 pp` AND `CB-3 <= CB-1 + 2 pp`; else `CS21_CONVERTER_DOMINATED`.

### `B2` — `H9c` Has No Modularity Contract (`:8, :31-32, :47, :64-66, :74`)
- **Defect:** No rule specifies freezing the Core, staged training, `stop_gradient`, absence of encoder->decoder skip paths, which module emits the scored answer, or residual bit cap (`~1,500–6,900 bits/vector` at `:31` easily encodes full GSM answers). Joint training collapses Arm D into a monolithic 15M encoder-decoder LM.
- **Required Amendment (`§H9c-CONTRACT`):** (1) Freeze interface pre-training: `r ∈ S^{k-1}`, `k <= 32`, `3 bpw`, total **`B_res <= 96 bits/problem`**, zero encoder->decoder skip path enforced by graph assertion; (2) Two-stage training: Stage-1 train Core + `(E_A, D_A)`, freeze & SHA-256 hash Core, Stage-2 train all reported converters with `stop_gradient` into frozen Core; (3) Scored answer strictly from Core discrete `M` via deterministic renderer (learned decoder prose/audit only, never scored for accuracy); (4) `<= 50k`-param MLP residual-leak probe before Core (**kill** if probe `>= 25%` of Arm D accuracy -> `CS21_RESIDUAL_LEAK`); (5) Fresh random init for all weights (`:74` harness reuse = code only).

### `B3` — Zero-Retrain Swappability Claim (`:5, :8`) Never Tested
- **Required Amendment (`§SWAP`):** (1) Within-system swap on SHA-verified frozen Core with new seed + altered converter depth (`×0.5`/`×2` equal params) -> gate `drop <= 3 pp`; (2) Surface/paraphrase or second-language swap (new converter only, frozen Core) -> gate `drop <= 5 pp`; (3) Cross-Core sanity `E_A(seed42) -> Core(seed137)` (report only). Failing forbids swappable-Core claims (`:5-8, :73`).

### `B4` — `CS-08` Counts Params Only; Training/Inference FLOPs & Supervision Unaccounted (`:11, :38, :47, :67`)
- **Defect:** Looping `11M` Core `R=6` uses `~4.4×` per-token Core FLOPs vs single-pass `15M` Arm A; `R ∈ {1..6}` selection rule is undefined (test-set tuning risk); translator pretraining compute & privileged IR/derivation supervision vs Arm A are unspecified; audit-decoder params ambiguous.
- **Required Amendment:** Match `P_total`, `F_train_total` (all stages/translators), and `F_infer/problem = F_ext_in + R·F_core + F_ext_out + F_audit_dec` within `±5%` (or give Arm A iso-FLOP CoT/best-of-k); fix `R=3` globally or lock on dev split pre-test; enforce identical solver-derived supervision across Arm A (English CoT), Arm C (IR), Arm D (IR + trace); charge audit-decoder params inside `P_total`.

### `B5` — Deterministic Regime-I Scripts (`P_ext = 0`) Can Smuggle Unlimited Solver Priors (`:10, :46`)
- **Required Amendment:** Restrict Regime-I scripts strictly to syntactic transducers (no evaluation, SymPy simplification, constant-folding, or SAT search), verified by source audit + `IR_len >= 0.8 * input_len` + **`CB-6 Script+Trivial-Core <= chance + 5 pp`**; hash/freeze scripts before data generation; explicitly fix Arm C Core on Regime I at `11M`.

---

## 2. High & Medium Findings (`H1–H5`, `M1–M6`)

- **`H1` (Evaluation Gauge, `:54-68`):** Primary cross-arm metric MUST be **exact-match accuracy only** (rendered to raw UTF-8, single shared normalizer, unparsable/failed-decompress = wrong, `0` retries). Forbid cross-arm `BPB` comparisons; within-arm `BPB` uses raw original UTF-8 bytes and includes Arm B framing/checksums; ban preset `zdict` (else charge in `C_ext_bits`).
- **`H2` (`H9a` Strawman & Gap, `:29, :45, :54-55`):** Per-example `zlib` headers handicap short inputs; use raw-deflate or static non-learned order-0 arithmetic coder, drop unsupported "exponentially" (`:29`), and use 3-valued gates (`CONFIRMED >= 15 pp` both regimes, `FALSIFIED <= 5 pp` either, else `INCONCLUSIVE`).
- **`H3` (Kill Gates Weaker Than Hypotheses, `:60-61, :66-68`):** Align 3-valued thresholds; fix `H9b.2` ("drop OR >=30% errors" was unfalsifiable); define explicit `Gap_C := acc_RII(A) - acc_RII(C)` and `Repair := (acc_RII(D) - acc_RII(C)) / Gap_C` (`INCONCLUSIVE` if `Gap_C < 3 pp`).
- **`H4` (Causal Intervention Audit Fidelity, `:67`):** Audit decoder must read ONLY Core state `h^{(r)}`; verify causal faithfulness via counterfactual `h^{(r)}` patching (`>= 85%` consistent trace change); report gold-derivation match separately as plausibility.
- **`H5` (Arm A Embedding Handicap, `:30, :44`):** Unspecified 32k BPE × `d=256` eats `8.4M` of `15M` budget; mandate tied byte-level or `<= 4k` BPE for Arm A + report embedding/non-embedding split + add **`Arm A'`** (15M direct-answer no-CoT floor) and **`Arm D-mono`** (unconstrained end-to-end Arm D quantifying modularity cost).
- **`M1–M6`:** Add `C_ext_bits` (gzipped script/grammar/vocab bytes); specify CPU/GPU wall-clock + KV-cache parity; add paired bootstrap within seeds alongside 3 seeds; drop false "lossless continuous nuance" claim (`:32`, DPI still applies); log versioned `AMENDMENT-1` SHA-256 pre-launch; preregister generator seeds & template-disjoint splits.

**Verdict: `AMEND_BEFORE_GPU`** (apply `B1–B5`, `H1–H3`, `H5` -> `CLEAN_TO_RUN`).
