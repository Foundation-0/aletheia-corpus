# CrystalSpinor v2 and E1 Stein-shrinkage receipt

- Weft worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_crystalspinor_v2_wt`
- Branch `feat/crystalspinor-v2-a3-causal-quant-fploss`, original local commit `790aef0490ace047358975e4017dad0cde067bec`, base `5ac9e218a405a7e1d0beba6e22433e21be760d7e` (current `origin/main` base `070fdef5`).
- Superseded SHA chain (`weft#556`): `790aef0490` (HTTP 422 on GitHub) -> `466c648c` (pushed; DCO RED) -> `03746e68b6471be83656193af0b1b766a44c0810` (new DCO-signed HEAD, tree identical to `466c648c`, awaiting coordinator force-with-lease push).
- CPU causality at cut 6, row/global changed logits W8A8 0/1,536 and Q1.15 0/892. Both row future VJPs are 0.0. Exact rational checks 333/333. Weft tests 64/64.
- Historical bounded LLG + fixed-point loss reduced depth 6→8 drift in 3/3 seeds, with local log gain −1.138732 to −0.902796 and kick recovery 97.298–98.948%. Both historical paired arms used the two-sided write. The CPU port uses delta.
- Weft diff and public draft hygiene passed. Zero private home paths, internal IDs, model/CLI/vendor names and secret findings. `git diff --cached --check` passed.
- [PR body](crystalspinor_v2_probe/WEFT_CRYSTALSPINOR_V2_PR_BODY.md) and experiment note passed `verify_apros_gate.py --dupes` (exit 0, zero warnings).
- Both verifiers exited 0 with empty stderr and byte-identical stdout in 3× `-I -B`, `-I -O -B` and `-I -B -W error`.
- Weft stdout SHA-256 `b3391fe019b39dcd1f1644ebd65b70de981dceb2bfce544b18e7cbc4ed3f6e7d` in the requested interpreter with accelerators hidden.
- E1 stdout SHA-256 `b12791ab6b7e7894e335e85e3053931c70b31a95dc5c3aab8454e08bde8a159d` on the pinned CPU package (2.12.1+cpu).
- CPU only. Zero GPU, Claude, pushes or PR creation. Weft's original checkout and SiliQuant stayed clean.

## E1 · PARTIAL/HOLD

- [Verifier](siliquant_e1_ridge_probe/verify_e1_stein_shrinkage.py) replays the pinned H64/native E8 PC-WSC fixtures (six pack hashes, nine cells, 17,273 rational checks). All gains use calibration only. Stein uses delete-one variance of the mean. Pooling uses the calibration scalar sign, and two-fold CV uses a 0.01 shrinkage grid.
- Prior replay cleared 10/12 magnitude comparisons and 6/6 prior rival budgets with held-out oracle C. For seed 101 anti, unshrunk spectral spent 38.251700225 vs a 15.084914657 budget (×10⁻⁶ MSE). Stein spent 28.056467243.
- Below is candidate loss minus the strongest rival, in ×10⁻⁶ MSE. Rivals include the original set, the unshrunk signed fits, no damping and matched scrambled-sign and magnitude shrinkage fits.

| Seed / pole | Stein scalar | Stein spectral | Pooled scalar | Pooled spectral | CV scalar | CV spectral |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 101 anti | +4.477160666 | +12.971552586 | +3.690293736 | +4.637683587 | +3.690293736 | +22.076219000 |
| 101 mixed | +0.419843582 | +8.025403794 | +0.419843582 | +0.419843582 | +0.419843582 | +17.629591122 |
| 202 anti | +22.790192549 | -4.512079782 | +22.790192549 | +22.790192549 | +22.790192549 | +0.307015284 |
| 202 mixed | +7.528446368 | +1.467675993 | +7.528446368 | +7.528446368 | +7.528446368 | -1.319068226 |
| 303 anti | +4.055602246 | +0.448096966 | +4.055602246 | +4.055602246 | +4.055602246 | +1.776592772 |
| 303 mixed | +0.276034659 | -0.107195352 | +0.276034659 | +0.276034659 | +0.276034659 | +0.276034659 |

Strict wins (scalar/spectral) were Stein 0/6 and 2/6, pooling 0/6 and 0/6, CV 0/6 and 1/6. Scrambled spectral Stein beat the prior rival in 1/6 and the signed variant in 3/6.
