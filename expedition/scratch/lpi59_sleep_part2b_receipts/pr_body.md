This add-only PR lands `studies/sleep-consolidation-nanbeige43-part2b/` and its standalone verification workflow (`.github/workflows/sleep-consolidation-part2b-ci.yml`), closing every preregistered live-GPU gate left unrun when the single-container Part 2 run (`#165`) hit its container timeout after Stage `P1b`.

By replacing ten per-config Cholesky factorisations with a single three-ridge cached resolvent pass (`a_rel in {1e-2, 5e-2, 1.5e-1}`, reusing `Z(a) = a W (H + aI)^{-1}` across all `gamma` via `W - (1 - gamma) Z(a)`) and splitting execution across two cryptographically linked `1x NVIDIA L4` containers under one locked pre-execution preregistration (`locked_preregistration_sha256 = 3e209837f179b0275282bdb4546073791541707b28f487e26640c0559ef3fd99`), all five sealed receipts (`P0`, `P2`, `P1c-rtn`, `P1c-pcwsc`, `P3`) completed on `Nanbeige/Nanbeige4.3-3B`.

### Main Result

The live measurements separate the two sleep-inspired weight operators cleanly:

1. **Rank-64 orthogonalised REM anti-Hebbian damping (`P2a` VERIFIED, `P2b` VERIFIED) works as a low-cost spectral regulariser with a sharp overdose cliff.** At the automatically selected dose `eps* = 0.30`, `W(I - eps V_REM V_REM^T)` lowers held-out WikiText-2 BF16 perplexity (`31.7334 -> 31.2269`) at `KLD = 0.022246`, keeps `9/16` exact prompts, and cuts synthetic dream and perturbation amplification by `-9.58%` and `-10.71%` (`-10.14%` mean), beating both matched `H`-orthogonal (`DreamAmp +3.7%`) and unconstrained (`KLD 0.0735`, `DreamAmp +7.8%`) rank-64 random frames. Past `eps = 1.0`, KLD jumps `11.01x` (`0.1391 -> 0.3686 -> 0.6864 -> 1.5312`), PPL rises to `92.88`, prompts fall to `2/16`, and `AdvAmp` flips from `-46.1%` to `+363.5%`, matching the sign-flip cliff in `Foundation-0/bi0#4` Theorem 2.
2. **Pre-quantisation smooth `WT-NREM` helps uncompensated RTN (`P1b` PARTIAL, `torpor_freeze` PARTIAL) but is strictly dominated and harmful ahead of `PC-WSC+DRQ` (`P1c_4b` FALSIFIED, `P1c_3b` FALSIFIED).** Uncapped `WT-NREM` stays Gibbs-free (`global_max_abs = 1.4219 <= 1.45`), finds an interior 3-bit RTN minimum at `(5e-2, 0.35)` (`KLD 2.2396`, `PPL 120.91` vs base `3.5907 / 467.26`), and beats Frobenius-matched passive global scaling `torpor_freeze_3b` (`3.9491 / 660.66`) and per-matrix `null_unif` (`4.7758 / 1605.82`). Ahead of `PC-WSC+DRQ`, however, `WT-NREM` injects irreversible pre-quantisation BF16 drift that `PC-WSC+DRQ` faithfully tracks instead of the unmodified weights (`4b`: `0.2011` vs `0.1945` base; `3b`: `1.6641` vs `1.1570` base).
3. **The bidirectional `WT-NREM x REM` braid commutes to `0.158%` relative Frobenius norm across all 154 decoder matrices, yet fails `P3` (`P3` FALSIFIED).** Combined BF16 KLD (`0.0703`) exceeds the `0.06` gate and 4-bit `PC-WSC+DRQ` braid KLD (`0.2100`) inherits `wt_safe_1`'s penalty over base (`0.1945`). By contrast, dropping `WT-NREM` and pairing standalone `rem_only(eps*=0.30)` directly with `4b PC-WSC+DRQ` costs `+0.0028` KLD (`0.1974` vs `0.1945`) while reducing `DreamAmp` by `-10.0%` (`0.5963 -> 0.5368`) and `AdvAmp` by `-3.6%` (`0.2661 -> 0.2564`).

### Gate Summary (4 VERIFIED, 2 PARTIAL, 3 FALSIFIED)

| Gate | Verdict | Evidence |
| --- | --- | --- |
| `P0_parity` | **VERIFIED** | `0.0` abs diff (`WT2 PPL=31.7334`, `9/16`, `Hol=5.3415`, `DreamAmp=0.5714`, `AdvAmp=0.3667`), `orth_leak=4.10e-8`, `5/5` AM-GM pass (`max_r=0.8173`). |
| `P2a_therapeutic_window` | **VERIFIED** | `eps*=0.30`: `PPL=31.2269`, `KLD=0.022246 <= 0.05`, `9/16`, `DreamAmp -9.58%`, `AdvAmp -10.71%`; beats both rank-64 nulls. |
| `P2b_live_overdose_cliff` | **VERIFIED** | `eps=1.00 -> 2.50`: KLD `0.1391 -> 1.5312` (`11.01x`), PPL `31.03 -> 92.88`, prompts `7/16 -> 2/16`, `AdvAmp -46.1% -> +363.5%`. |
| `P1b_uncapped_3b_vs_hard_shy` | **PARTIAL** | Gibbs-free (`max_abs=1.4219`); `wt_a5e-2_g0.35` (`2.2396 / 120.91`) beats base (`3.5907`) and capped Part 2 (`2.3375`) but not Part-1 Hard-SHY (`1.6794 / 76.45`). |
| `torpor_freeze_anti_example` | **PARTIAL** | 3-bit passes decisively (`2.2396` vs `3.9491` and `2.4781` vs `4.7758`); 4-bit fails only BF16 KLD (`0.0305` vs `0.0503` via RMSNorm absorption of a `2%` scalar) while active `wt_safe_1` still beats `torpor_4b` on 4b RTN (`0.4583` vs `0.4748`). |
| `P1c_4b_pcwsc_drq` | **FALSIFIED** | `base` (`0.19454, PPL 31.76`) beats `wt_safe_1` (`0.20114, 32.51`) and `torpor_4b` (`0.19651, 32.84`). |
| `P1c_3b_pcwsc_drq` | **FALSIFIED** | `base` (`1.15698, PPL 58.66`) beats `best_wt_3b` (`1.66406, 93.50`) and `torpor_3b` (`1.45222, 83.59`). |
| `P3_braid` | **FALSIFIED** | Tiny commutator (`rel_frob=0.001580`), non-destructive 4b PC-WSC+DRQ interaction (`+0.006062`), strong 3b RTN synergy (`-0.318973`), but BF16 KLD `0.0703 > 0.06` and 4b PC-WSC+DRQ braid `0.2100 > 0.1945`. |
| `zero_drift` | **VERIFIED** | `weights_sha256_after == weights_sha256_before == f013136a0fda9f48c63d45ecdc6e61347b1858802b11134c03b19ed9d1fdc415`. |

### Compute Spend, Telemetry, and Offline Verification

- **Compute (`1x NVIDIA L4`, `$0.80/hr`):** Stage 1 (`1,312s` lower bound, `compute_spend_usd = 0.291556`) + Stage 2 (`1,269s` HF API exact, `compute_spend_usd = 0.282000`) = **`$0.573556`** productive (`$0.837556` across all runs including the cancelled pre-redesign `v1` container).
- **NVML Telemetry (`10 Hz` board-level GPU power only, excluding host CPU/DRAM/NIC/storage/PUE):** Stage 1 `61.44 W` avg (`15.97 Wh`, `0.0807 J/tok`); Stage 2 `63.17 W` avg (`21.79 Wh`, `0.1685 J/tok`); peak NVML VRAM `20.49 GiB`.
- **Offline Verification (`studies/sleep-consolidation-nanbeige43-part2b/check.sh`):**
  - `0` bare `assert` statements across all 3 Python files.
  - `15/15` `SHA256SUMS` pass.
  - 3-mode isolated verifier parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical `PASS`.
  - Adversarial mutation suite: **`23/23` receipt-tamper mutants killed (`100%`)** + **`215/215` single-site AST mutants killed (`100%`)**.
  - `python3 -I -B site/build_hub.py --check` passes (`docs/` untouched).
- **Next-Scale Guidance:** For larger H200-scale follow-on work (`Qwen4-35B-A3B`), omit pre-quantisation `WT-NREM` ahead of `PC-WSC+DRQ` and test standalone orthogonalised `REM(eps in [0.15, 0.30], k=64)` paired directly with `PC-WSC+DRQ`.
