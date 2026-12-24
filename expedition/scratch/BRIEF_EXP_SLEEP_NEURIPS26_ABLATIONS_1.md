# BRIEF: `EXP-SLEEP-NEURIPS26-ABLATIONS-1` — NeurIPS 2026 Head-to-Head Sleep/Durability/NS5 Ablations + Lean `4.36.0` (`Moissanite-Labs/transverse-interp`)

- **Target Repo:** `Moissanite-Labs/transverse-interp` (strictly add-only subdirectory `studies/sleep_neurips26_ablations/`, ZERO overlap with open PR `#14` or `#17`!).
- **Budget & Guards:** `$0.00` cloud (local CPU Python/NumPy + `Fraction` exact oracle + Pure-`Init` Lean `4.36.0`), strictly **`H4` (`0` Claude)**, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, use `/var/tmp/exp_sleep_neurips26/` (NEVER `/tmp`), serialize Lean via `flock /tmp/lean_build.lock` + `lake build -j 1` (confirm `MemAvailable >= 1500 MiB` before `lake build`), run `leanchecker --fresh RC=0`, pass `tests/test_repo_hygiene.py`, `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit`, and blinded European `vibe` (`mistral-large-4-0`) RO audit (`PASS`), with `apros` (`SOP-24`) prose and zero internal IDs/host paths/AI mentions.

## Purpose (Closes Every NeurIPS 2026 Literature Gap for Held AlphaXiv Paper `#14`!)
Directly tests the 3 highest-signal NeurIPS 2026 convergences (`Portals 635–637, 646`) against our sleep-phase spectral consolidation + Wilkinson-tube framework, producing exact, publication-grade ablation tables + formal Lean `4.36.0` certs ready to weave into `transverse-interp#14`:

### Arm 1 — `CONV-NEURIPS26-01`: Unweighted Euclidean OGD (`Muon-OGD`, `arXiv:2605.08949`) vs Closed-Form Woodbury–Tikhonov Resolvent & $H$-Orthogonal `REM` Consolidation
- Construct realistic anisotropic retention Hessians $H_{\mathrm{ret}} \succ 0$ ($\kappa(H_{\mathrm{ret}}) \in \{10, 10^2, 10^3, 10^4\}$) with overlapping new-task gradient / Hessian $H_{\mathrm{new}}$ across `24` seeds ($d=128$, `K=16` retained constraints / replay subspaces).
- Compare:
  1. `naive_sgd_replay` (unprojected new-task update / black-box replay baseline mimicking `llm-sleep` single-pass vs multi-pass),
  2. `euclidean_ogd_dual` (`Muon-OGD` unweighted Euclidean orthogonal projection $\langle C_i, \Delta \rangle = 0$ via dual ascent),
  3. **`woodbury_tikhonov_resolvent`** (our closed-form $(H_{\mathrm{ret}}+\lambda I)^{-1} H_{\mathrm{new}}$ operator, 0 dual-ascent iterations),
  4. **`rem_H_orthogonal`** (our exact $H_{\mathrm{ret}}$-orthogonal `REM` subspace projection $\langle u, H_{\mathrm{ret}} v \rangle = 0$),
  5. Matched random-projection null.
- **Preregistered `KG-1`:** Under anisotropic curvature ($\kappa \ge 10^2$), `rem_H_orthogonal` and `woodbury_tikhonov_resolvent` cut retention-loss inflation $\Delta \mathcal{L}_{\mathrm{ret}} = \frac{1}{2}\Delta^\top H_{\mathrm{ret}}\Delta$ by `>= 10×` vs unweighted Euclidean OGD at matched new-task gain (`p_holm < 1e-3`, exact/seeded sign-flip), while explicitly documenting the honest isotropic boundary ($\kappa = 1$, where Euclidean OGD and $H$-OGD coincide identically!).

### Arm 2 — `CONV-NEURIPS26-02`: `DurableUn` `INT4`/`NVFP4` Quantization-Recovery Attack (`arXiv:2605.02196`) vs `REM` Nullspace Erasure + `Pion` Isospectral Lock ($\sigma(W_t)\equiv\sigma(W_0)$) + `TubeGuard`
- Model a multi-task linear/MLP feature head with retained manifold $\mathcal{S}_{\mathrm{ret}}$ and forget target $\mathcal{S}_{\mathrm{fgt}}$ across `24` seeds, evaluated in FP32 AND after `INT4` symmetric per-channel & `NVFP4` (E2M1) post-unlearning quantization (Quantization Recovery Attack, QRA!).
- Compare:
  1. `graddiff_unlearn` (naive gradient-ascent unlearning — drives forget logits barely across decision boundary, inside the quantized Wilkinson tube!),
  2. `npo_clip_unlearn` (clipped negative-preference baseline),
  3. **`rem_nullspace_erasure`** (exact orthogonal spectral erasure of forget singular directions while preserving $\mathcal{S}_{\mathrm{ret}}$),
  4. **`rem_plus_isospectral_lock`** (`REM` erasure + orthogonal Procrustes / `Pion`-style spectrum preservation $\sigma(W_t) \equiv \sigma(W_0)$ + `FWHT` peak-to-RMS flattening),
  5. Matched random-perturbation null.
- **Preregistered `KG-2`:** Under `INT4` & `NVFP4` QRA, `graddiff_unlearn` suffers massive forget-accuracy rebound (`>= 5×` rebound ratio, reproducing the `DurableUn` Wilkinson-tube effect!), whereas `rem_nullspace_erasure` and `rem_plus_isospectral_lock` keep post-`INT4`/post-`NVFP4` forget rebound near zero (`<= 1.2×` / `>= 5×` lower QRA rebound than `graddiff`, `p_holm < 1e-3`) WITHOUT hurting retained accuracy (`RA` drop `< 1.0 pp`)! Also report honest boundary when forget & retain subspaces have high cosine overlap ($\cos\theta \to 1$, quantifying the exact FA–RA–Q-INT4 Pareto frontier!).

### Arm 3 — `P646` (`arXiv:2612.08388`): `BF16` 5-Step Newton–Schulz Small-Block Runaway vs Mantissa-Guarded `FP32`/`FP16` NS5
- Reproduce the exact `BF16` 5-step Newton–Schulz (`NS5`: $X_{k+1} = a X_k + b (X_k X_k^\top) X_k + c (X_k X_k^\top)^2 X_k$, Muon quintic coefficients `a=3.4445, b=-4.7750, c=2.0315`) instability across `200` matrices spanning small blocks ($m \in \{8, 16, 32, 64, 128\}$) and condition numbers ($\kappa \in [1, 10^4]$) in real PyTorch (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES=""`) comparing `bfloat16` (raw) vs `float16` vs `float32` vs `fp32_accum_ns5` (cast inner loop to `float32`, return `bfloat16`) vs `scaled_guard_ns5`.
- **Preregistered `KG-3`:** Quantify exact `BF16` NS5 divergence / spectral-norm runaway & orthogonality defect $\|X_5^\top X_5 - I\|_2$ vs `fp32_accum_ns5` (`>= 10×` reduction in orthogonality defect & `0` runaways, exact Holm $p < 10^{-10}$), and report exact wall-clock overhead on CPU (confirming why casting the tiny NS5 loop to `fp32` is an almost-free surgical fix!).

### Arm 4 — Exact `Fraction` Oracles, R4 Parity, Mutations & Pure-`Init` Lean `4.36.0` Certificates (`KG-4`)
- Exact `fractions.Fraction` verification of (a) Euclidean vs $H$-orthogonal projection identity, (b) `QRA` Lipschitz perturbation bound, (c) quintic Newton–Schulz polynomial fixed-point derivative & exact rational witness of small-step overshoot.
- 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert`s, `>= 18` mutations (`100%` killed).
- **`>= 20` Pure-`Init` Lean `4.36.0` theorems** (`0` Mathlib/`sorry`/`axiom`/`omega`/`native_decide`, axioms $\subseteq \{\texttt{propext}\}$ — aim for ZERO axioms `[]`!), `leanchecker --fresh RC=0`, proving:
  1. Exact Euclidean-vs-$H$-inner-product retention-loss separation identity ($\kappa > 1 \implies \Delta_{\mathrm{Euc}}^\top H \Delta_{\mathrm{Euc}} > 0$ even when $\langle C, \Delta_{\mathrm{Euc}} \rangle = 0$),
  2. Exact Quantization-Recovery Attack bound & spectral nullspace invariance ($W_{\mathrm{REM}} v_f = 0 \implies \| (W_{\mathrm{REM}} + \Delta_q) v_f \| \le \|\Delta_q\| \|v_f\|$, eliminating amplified residual drift),
  3. Exact isospectral orthogonal invariance ($\|Q W\|_F^2 = \|W\|_F^2$ and $(Q^\top Q = I \implies \|Q x\|^2 = \|x\|^2)$),
  4. Exact Newton–Schulz cubic/quintic fixed-point algebra ($p(1)=1$ exact rational identities & non-amplification intervals).

## Shipping & Reporting
1. Open clean add-only PR to `Moissanite-Labs/transverse-interp` (`apros` prose, `0` internal IDs/host paths/AI names, `SHA256SUMS`, `tests/test_repo_hygiene.py PASS`).
2. Wait for GitHub Actions CI GREEN (`9/9`), run blinded European `vibe` (`mistral-large-4-0`) RO audit (`PASS`), fix any minors & re-verify CI GREEN, purge snapshot & `/var/tmp`.
3. Append receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` & write compact `<= 30L` digest `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SLEEP_NEURIPS26_ABLATIONS_DEC14.md`.
4. Return a compact `<= 12L` `[done]` message with PR URL, head SHA, CI count, Lean theorem count, exact `KG-1..4` tables, and blinded EU audit verdict.
