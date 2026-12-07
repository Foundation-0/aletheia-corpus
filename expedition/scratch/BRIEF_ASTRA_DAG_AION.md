# Brief: Devin `fusion` Wave-5 Sprint — Clean-Room Multi-Agent DAG/Ownership Guard (`W9`) & Hybrid SWA/YaRN + QK-Norm Quantization Stability (`W10`) (`astra-dag-aion`)

## Mission (Pre-Reset Devin `fusion` Quota Burn — Resets ~2026-12-06 02:03 CST)
Execute two remaining high-EV Dec-05 tracks (`EXP-MNM-EOS-ALETHEIA-DAG-GUARD-BRAID` `EV=21/1` & `EXP-AION-23B-SILIQUANT-QAT-TARGET`) by driving **Devin `fusion`** (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`), unlimited **`swe-2-1-xhigh`**, and free **`swe-2-flash-medium`** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (STRICT `H4` 0-Claude, `$0.00` GPU/API spend, `<300 MiB` local RSS, NO PyTorch, NO GPU, NO weight downloads!).

## License, Clean-Room & Host Hygiene Guardrails (MANDATORY)
- **`eos` `AGPL-3.0` Clean-Room Wall:** `novaspivack/eos` is `AGPL-3.0` — NEVER copy any `eos` code! Read ONLY our architectural summary in `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_SYS.md` (`cb63304b`, bounded `<=120L` slices) and `PORTAL_DOSSIER_DEC05_MS.md` (`0890b36a`); write **100% original clean-room mathematics, Pure-`Init` Lean `4.36.0` proofs, and Python stdlib/NumPy oracles**!
- **Workspace:** Work strictly inside `$HOME/Projects/expedition/studies/astra-dag-aion/` (`w9_dag_ownership_guard/`, `w10_swa_yarn_qknorm/`). Do NOT touch any other worker's directory.
- **NEVER run unbounded `grep -R` over `Projects/`, `/tmp`, or `expedition/`!** (Scope all searches strictly to your study directory.)

## Track `W9` (`EV=21/1` — Clean-Room Multi-Agent Path-Ownership Disjointness, CAS Commit Commutativity & Phase-Funnel Budget Bound)
1. **Exact Theorem (`DAGGuardCert.lean` — Pure-`Init` Lean `4.36.0`, `0` `Mathlib`/`sorry`/`native_decide`/`Classical.choice`, `leanchecker --fresh RC=0`):**
   - Formalize a finite multi-agent repository state `S : Path -> Val`, worker patches with declared ownership sets `owns(w)`, dependency DAG edges `E`, and Compare-And-Swap (`CAS(expected_head, patch)`) commits + phase-funnel escalation gate (`1x -> 8x <= 9x` cumulative ceiling).
   - Prove:
     - (a) **Exact Disjoint-Ownership Commutativity:** if `owns(w1) ∩ owns(w2) = ∅` and each worker reads/writes strictly inside `owns(w)`, then applying `w1` then `w2` yields the **exact identical repository state** as applying `w2` then `w1` (zero merge-order dependence!).
     - (b) **Overlap Collision Witness:** if `owns(w1) ∩ owns(w2) != ∅`, construct an explicit counterexample where commit order breaks determinism (proving why `plan.ts` missing overlap/dedup is a real P1 defect!).
     - (c) **Acyclic Topological Execution & CAS Serializability:** prove `Pause > Resume` priority dominance & stale-`headHash` rejection prevents lost updates, plus exact `1x + 8x <= 9x` phase-funnel retry budget ceiling!
2. **Zero-Shared-Code Exact Oracle (`verify_w9_dag_guard.py`):**
   - Pure Python stdlib (`<150 MiB` RSS) exhaustive small-state + multi-seed concurrency trace verifier testing disjointness commutativity, overlap rejection, cycle detection, stale-CAS rejection, `Pause > Resume` arbitration, and `1x -> 8x <= 9x` budget enforcement + `>= 5` domain-valid R5 adversarial controls!

## Track `W10` (Hybrid `7` YaRN / `21` SWA + QK-Norm Attention Quantization Stability — `Aion-2.3B` × `SiliQuant 3bK2bV`)
1. **Exact Theorem (`SWAYaRNQKNormCert.lean` — Pure-`Init` Lean `4.36.0`, `0` `Mathlib`/`sorry`/`native_decide`/`Classical.choice`, `leanchecker --fresh RC=0`):**
   - Formalize exact rational/integer attention logit bounds for RMS/L2 QK-normalized queries/keys (`||q||_2^2 <= B_q, ||k||_2^2 <= B_k`) vs unnormalized heavy-tailed outlier queries/keys, and hybrid `7` global YaRN / `21` sliding-window (`W`) layers with asymmetric `3bK2bV` KV quantization:
   - Prove:
     - (a) **QK-Norm Logit Ceiling & Quantization Perturbation Bound:** prove exact Cauchy-Schwarz logit ceiling `(|q^T k|)^2 <= B_q B_k` and exact quantized logit perturbation bound `|q_hat^T k_hat - q^T k|` strictly independent of pre-norm activation outlier scale `M -> infty`!
     - (b) **Hybrid SWA/YaRN Exact KV Memory & Error Separation:** prove exact KV footprint ratio `(7 * L + 21 * min(L, W)) / (28 * L)` (approaching **`1/4` (`75%` reduction)** as `L >> W`!) AND exact layer-wise attention-output sensitivity separating global YaRN layers (which dominate long-range retrieval error under 2b/3b KV quantization -> higher precision priority!) from bounded-window SWA layers!
2. **Zero-Shared-Code Exact Oracle (`verify_w10_swa_yarn.py`):**
   - Exact `Fraction` + small-matrix multi-seed benchmark (`28`-layer `7` YaRN / `21` SWA synthetic proxy, `<250 MiB` RSS, 0 PyTorch) comparing:
     - Unnormalized vs QK-normed attention under `2b/3b/4b` KV & weight quantization (heavy-tail outlier regime vs Gaussian null)
     - Uniform `3b` KV vs mixed (`4b` on `7` YaRN + `2b` on `21` SWA — strictly lower total KV bits AND better long-range needle retrieval!)
     - Destructive-interference check (`SOP-22b`: short-context `L <= W` regime where SWA saves zero memory!) + `>= 5` domain-valid R5 adversarial controls!

## Verification & Exit (SOP-17, SOP-20)
- Both Lean modules: `0` warnings, `VerifyAxioms.lean` confirms literal `[]` (or max `[propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`), **`leanchecker --fresh RC=0`** + programmatic 100% theorem coverage gate.
- Both Python oracles: `3x python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `0 B` stderr, bit-exact determinism, `PYCACHE=0`, `0 .lake/` left behind.
- `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors PASS`.
- Receipt: `$HOME/Projects/expedition/scratch/ASTRA_DAG_AION_RECEIPT.md` + tail-update `AUDIT_LOG.md` & `EXPERIMENTATION_QUEUE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdicts for `W9/W10`, Lean theorem counts + `leanchecker --fresh RC`, key metrics, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
