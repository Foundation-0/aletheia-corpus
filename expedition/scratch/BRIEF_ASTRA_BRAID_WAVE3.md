# Brief: Devin `fusion` Wave-3 Weight-Space Braid — `Chantless` MoE Pruning vs `Had.16.3` Feistel-Trellis Crossover (`B1`) & `OrthNull-SVD` × `deleting-weights` Gate Mask × `W_white` (`B2`) (`astra-braid-wave3`)

## Mission (Pre-Reset Devin `fusion` Quota Burn — Resets ~2026-12-06 02:03 CST)
Execute two high-EV Wave-3 weight-space braids (`EV=27/1` `EXP-CHANTLESS-SILIQUANT-FEISTEL-BRAID` & `EV=24/1` `EXP-ORTHNULL-SVD-DELETING-WEIGHTS-GATE`) surfaced by Dec-05 Wave-2 portals (`PORTAL_DOSSIER_DEC05_WT.md` `3f050900`, `PORTAL_DOSSIER_DEC05_MS.md` `0890b36a`, `CONVERGENCE_WEAVES.md` `W2-B1`/`W2-B2`).
Drive **Devin `fusion`** (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`), unlimited **`swe-2-1-xhigh`**, and free **`swe-2-flash-medium`** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (STRICT `H4` 0-Claude, `$0.00` GPU/API spend, `<400 MiB` local RSS, NO PyTorch, NO GPU, NO weight downloads!).

## Host Hygiene & Isolation Guardrails (MANDATORY)
- **Workspace:** Work strictly inside `$HOME/Projects/expedition/studies/astra-braid-wave3/` (`b1_chantless_feistel/`, `b2_orthnull_gate_white/`). Do NOT touch `wc-opti`, `meta_wave2_synth`, `astra-ws-wave2`, or `dec05-sum-or-gap-lean`.
- **NEVER run unbounded `grep -R` over `Projects/`, `/tmp`, or `expedition/`!** (Always scope `rg -n` to your own study dir or read bounded `<=120L` slices of specific receipt/dossier files!)
- **Licenses:** `Chantless` (`Apache-2.0`), `deleting-weights` (`MIT`, `2611.10866`), `uzu` (`MIT`), `HistoConceptBench` (`arXiv:2612.02224`); author 100% original clean-room derivations, Lean `4.36.0` proofs, and Python stdlib/NumPy exact oracles!

## Track `B1` (`EV=27/1` — MoE Compression Crossover: Expert Pruning vs Full-Expert `Had.16.3 + ActGram-EF + Feistel Trellis`)
1. **Exact Theorem (`ChantlessFeistelCert.lean` — Pure-`Init` Lean `4.36.0`, `0` `Mathlib`/`sorry`/`native_decide`/`Classical.choice`, `leanchecker --fresh RC=0`):**
   - Formalize a routed MoE layer `Y = sum_{e in S} g_e (W_e x)` with `E` experts and total bit-budget `B = E_kept * b_w * d_out * d_in`.
   - Prove the exact algebraic error decomposition separating **expert-pruning truncation error** (`||sum_{e in Pruned} g_e W_e x||^2`) from **quantization distortion** (`||sum_{e in Kept} g_e (W_e - Q(W_e)) x||^2`) plus the exact cross-term bound (`Cauchy-Schwarz` / exact orthogonality when router supports are disjoint or activation-whitened!).
   - Prove the **Exact Bit-Budget Crossover Theorem**: characterize the exact closed-form ratio `rho* = (tail_expert_energy / kept_expert_energy)` above which **keeping all `E` experts at lower bpw (`b/2`, e.g. `2b` `Had.16.3 + ActGram-EF + Feistel Trellis`) strictly beats pruning `50%` of experts (`E/2`) at `2x` bpw (`4b` RTN)** — directly resolving the `Chantless 256->128` (`2.50 bpw`, `-8.3..-15.9 pp` BFCL switch drop!) vs `SiliQuant/MiraiS` trade-off!
2. **Zero-Shared-Code Stage-1 Multi-Seed Oracle (`verify_b1_crossover.py`):**
   - Pure Python stdlib (`int`, `fractions.Fraction`, `math`, `random`) + optional small-matrix NumPy (`<300 MiB` RSS, 0 PyTorch).
   - Sweep realistic Zipfian / heavy-tailed MoE expert routing distributions (including rare specialist "switch" experts mimicking BFCL tool-calling!) across `4` matched-total-bit-budget arms:
     - Arm A: `50%` `imatrix` expert pruning + `4b` scalar RTN (`Chantless`-style baseline)
     - Arm B: `50%` `imatrix` expert pruning + `4b` `Had.16.3 + Feistel`
     - Arm C: `100%` experts kept + `2b` scalar RTN (matched total bits!)
     - Arm D (**BRAID**): `100%` experts kept + `2b` `Had.16.3 + ActGram-EF + Feistel Trellis` (matched total bits!)
   - Report BOTH aggregate MSE/SQNR AND **tail-specialist ("BFCL switch") worst-decile SQNR**, plus matched uniform-routing null, destructive-interference check (`SOP-22b`: when expert tail is truly dead/zero, pruning wins — log exact crossover `rho*` honestly!), and `>= 4` domain-valid R5 adversarial controls!

## Track `B2` (`EV=24/1` — `W2 OrthNull-SVD` × `deleting-weights` `<0.05%` Gate Mask × `W_white` Whitening Braid)
1. **Exact Theorem (`OrthGateWhiteCert.lean` — Pure-`Init` Lean `4.36.0`, `0` `Mathlib`/`sorry`/`native_decide`/`Classical.choice`, `leanchecker --fresh RC=0`):**
   - Formalize exact composition of:
     - (i) `W2 OrthNull-SVD` nullspace projection `P_null = I - U_allow U_allow^T` (exact zero perturbation on benign ALLOW/concept subspace),
     - (ii) `deleting-weights` coordinate/neuron binary gate mask `M_g = diag(m)` (`m_i in {0, 1}`, sparsity `<= 0.05%` mutated), and
     - (iii) `W_white` isotropic whitening (`PR` restoration for collapsed `PR < 6` concept vectors from `HistoConceptBench` / `transverse-interp`).
   - Prove the **Exact Commutation / Interference Obstruction Theorem**: prove exact conditions under which coordinate masking `M_g` **breaks** `OrthNull` invariance (`U_allow^T M_g ΔW != 0` unless `M_g` commutes with `P_allow`, i.e. `U_allow` is supported on mask-invariant blocks!) AND prove the **Exact Repaired Order (`P_null ∘ (M_g ⊙ ΔW)`)** that guarantees **exact zero benign ALLOW leakage (`0` in `Fraction`)** while retaining sparse surgical selectivity!
2. **Zero-Shared-Code Stage-1 Multi-Seed Oracle (`verify_b2_orthgate.py`):**
   - Exact `Fraction` + small-matrix multi-seed test comparing:
     - Raw `deleting-weights` mask (`M_g ⊙ ΔW`)
     - Naive `UnanchoredSum-SVD` (`Latent Merger` baseline)
     - Pure `OrthNull-SVD` (`W2`)
     - Naive order `M_g ⊙ (P_null ΔW)` (MUST demonstrate non-zero benign leakage — Law 5 obstruction!)
     - **Repaired Braid** `P_null (M_g ⊙ ΔW)` + `W_white` pre-whitened concept bank (`PR=3 -> PR=d`)!
   - Include matched random-mask null, `SOP-22b` destructive-interference check (excessive masking killing safety rank!), and `>= 4` domain-valid R5 adversarial controls!

## Verification & Exit (SOP-17, SOP-20)
- Both Lean modules: `0` warnings, `VerifyAxioms.lean` confirms literal `[]` (or `[propext, Quot.sound]` max, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`), **`leanchecker --fresh RC=0`**.
- Both Python oracles: `3x python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `0 B` stderr, bit-exact determinism, `PYCACHE=0`.
- `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors PASS`.
- Receipt: `$HOME/Projects/expedition/scratch/ASTRA_BRAID_WAVE3_RECEIPT.md` + tail-update `AUDIT_LOG.md` & `EXPERIMENTATION_QUEUE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdicts for `B1/B2`, Lean theorem counts + `leanchecker --fresh RC`, key crossover/leakage numbers, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
