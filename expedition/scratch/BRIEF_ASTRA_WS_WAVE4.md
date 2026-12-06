# Brief: Devin `fusion` Wave-4 Sprint — Clean-Room Zero-Draft-KV MLA vs Recurrent SSM Speculative Obstruction (`W7`) & `W_white` Centroid `PR`-Collapse / Margin Recovery Theorem (`W8`) (`astra-ws-wave4`)

## Mission (Pre-Reset Devin `fusion` Quota Burn — Resets ~2026-12-06 02:03 CST)
Execute two clean-room Dec-05 Wave-2 high-EV tracks (`EXP-DSTREAMER-CLEANROOM-MLA-ADAPTER` `EV=20/1` & `EXP-HISTOCONCEPTBENCH-PR-CONVERGENCE`) by driving **Devin `fusion`** (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`), unlimited **`swe-2-1-xhigh`**, and free **`swe-2-flash-medium`** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (STRICT `H4` 0-Claude, `$0.00` GPU/API spend, `<350 MiB` local RSS, NO PyTorch, NO GPU, NO weight downloads!).

## License, Clean-Room & Host Hygiene Guardrails (MANDATORY)
- **Apple ZERO-COPY Clean-Room Wall:** `apple/dStreamer` is Apple ZERO-COPY — read ONLY our summary in `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_WT.md` (`3f050900`, bounded `<=120L` slices) + standard speculative decoding / MLA / SSM math; author **100% original clean-room derivations, Lean `4.36.0` proofs, and Python stdlib/NumPy oracles** (ZERO code copying!).
- **Workspace:** Work strictly inside `$HOME/Projects/expedition/studies/astra-ws-wave4/` (`w7_mla_spec_obstruction/`, `w8_pr_collapse_wwhite/`). Do NOT touch any other worker's directory.
- **NEVER run unbounded `grep -R` over `Projects/`, `/tmp`, or `expedition/`!** (Scope all searches strictly to your study directory.)

## Track `W7` (`EV=20/1` — Clean-Room Zero-Draft-KV MLA Speculative Decoding & Recurrent-State Obstruction)
1. **Exact Theorem (`MLASpecObstructionCert.lean` — Pure-`Init` Lean `4.36.0`, `0` `Mathlib`/`sorry`/`native_decide`/`Classical.choice`, `leanchecker --fresh RC=0`):**
   - Formalize exact Leviathan/Chen rejection-sampling speculative verification over rational distributions `p, q : Fin V -> Q` (`sum p = sum q = 1`), proving:
     - (a) Exact unbiasedness (`P_out(x) = p(x)`) including boundary token-0 (`tok-0`) CDF & EOS termination invariance (no off-by-one CDF bug or EOS crash!).
     - (b) **Compressed-Latent MLA Cache Invariance:** for MLA layers storing only rank-`r` latent `c_t = W_DKV h_t`, exact prefix-truncation rollback after `k <= gamma` accepted draft tokens requires `O(r)` slice truncation with ZERO recomputation of accepted prefix latents!
     - (c) **Recurrent GDN/Mamba State Obstruction:** prove that for a non-invertible / rank-deficient or decaying recurrent update `S_t = A_t S_{t-1} + B_t x_t` where intermediate checkpoints `S_{t_0..t_k}` are NOT retained (0-cache streaming), arbitrary rollback from `S_{t+gamma}` to `S_{t+k}` is **information-theoretically impossible** (`exists S != S'` collapsing to identical `S_{t+gamma}`), whereas retaining a `gamma`-step ring buffer OR restricting zero-KV streaming strictly to MLA layers recovers exactness!
2. **Zero-Shared-Code Exact Oracle (`verify_w7_mla_spec.py`):**
   - Pure Python stdlib (`fractions.Fraction`, `int`, `random`, `<200 MiB` RSS) verifying exact distribution preservation across `tok-0`, mid-token, and EOS boundary cases, exact MLA rollback equivalence (`0` `Fraction` drift), explicit non-invertible recurrent rollback counterexample witnessing the obstruction, + hybrid `EKA-1` (MLA + selective checkpointed SSM) memory-vs-speedup trade-off table + `>= 4` domain-valid R5 adversarial controls!

## Track `W8` (Centroid `PR`-Collapse, `Margin@10 < 0`, `W_white` Recovery & Law-5 `S102` Krein Obstruction)
1. **Exact Theorem (`PRCollapseWhiteningCert.lean` — Pure-`Init` Lean `4.36.0`, `0` `Mathlib`/`sorry`/`native_decide`/`Classical.choice`, `leanchecker --fresh RC=0`):**
   - Formalize Participation Ratio `PR(lambda) = (sum lambda_i)^2 / (sum lambda_i^2)` over positive rational spectrum `lambda_i > 0` (`d` dimensions).
   - Prove:
     - (a) Exact bounds `1 <= PR(lambda) <= d`, with `PR = d` **iff** spectrum is isotropic (`lambda_i = c`), and exact collapse upper bound under a `k`-spike covariance anisotropy (`lambda_1 = ... = lambda_k = alpha`, rest `= 1` -> `PR <= k + O(d / alpha^2)` — explaining BOTH `transverse-interp` `PR = 3.02` AND `HistoConceptBench` `PR < 6`!).
     - (b) Exact **Negative Margin Obstruction**: construct an explicit exact `Fraction` witness where isotropic concepts have strictly positive cosine margin `> 0`, yet adding a shared low-rank background spike drives `PR < 6` AND flips `Margin < 0`!
     - (c) Exact **`W_white` Recovery Theorem**: applying exact inverse square-root / diagonal-orthogonal whitening `W_white` restores `PR = d` and strictly positive cosine margin (`> 0`)!
     - (d) **Law-5 Sharp Obstruction (`S102` Indefinite / Krein Wall):** prove an explicit exact `Fraction` counterexample showing that an indefinite (signed/Krein) bilinear form `x^T J y` (`J = diag(+1, -1)`) admits non-zero isotropic null vectors (`x^T J x = 0`) where SPD `W_white` whitening does NOT exist (`det`/`signature` invariant obstruction -> zero vocabulary smuggling into `S102`!).
2. **Zero-Shared-Code Exact Oracle (`verify_w8_pr_wwhite.py`):**
   - Exact `Fraction` + multi-seed small-matrix (`d=64`, `K=32` concepts) benchmark verifying `PR` collapse (`PR < 6`, `Margin@10 < 0`), `W_white` recovery (`PR -> d`, `Margin@10 > 0`), matched isotropic null, destructive-interference check (`SOP-22b`: finite-sample noise amplification when `N_cal < d` requires shrinkage `W_white(reg)`!), and `>= 4` domain-valid R5 controls!

## Verification & Exit (SOP-17, SOP-20)
- Both Lean modules: `0` warnings, `VerifyAxioms.lean` confirms literal `[]` (or max `[propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`), **`leanchecker --fresh RC=0`** + programmatic 100% theorem coverage gate.
- Both Python oracles: `3x python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `0 B` stderr, bit-exact determinism, `PYCACHE=0`.
- `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors PASS`.
- Receipt: `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE4_RECEIPT.md` + tail-update `AUDIT_LOG.md` & `EXPERIMENTATION_QUEUE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdicts for `W7/W8`, Lean theorem counts + `leanchecker --fresh RC`, key numbers, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
