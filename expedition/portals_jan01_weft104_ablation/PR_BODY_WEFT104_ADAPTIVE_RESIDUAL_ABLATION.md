Adds an 8-arm by 8-seed (`64` matched PyTorch models on `SM_86`) empirical ablation and a standalone 65-theorem `import Init` Lean 4.37.1 proof study under `studies/weft104-adaptive-residual-ablation/`, addressing `#104`.

## Summary of Changes

- `Weft104AdaptiveResidualCore.lean`: proves 65 pure-`Init` Lean 4.37.1 theorems (zero Mathlib, `Std`, `sorry`, `native_decide`, or `ofReduceBool`) on quotient fiber risk floors and Rényi-2 (`C_2`) jumps (`M1`), 2-hop output-only residual ceilings `<= 1/2` versus `24/24` core recovery (`M2`), and 4-chunk Split-Stream RoPE-GDN sign flips (`-7/4 < 0`) plus FLOP crossovers `L* = 6, 7, 10` (`M3`).

- `Weft104AdaptiveResidualCore.lean` (Section 4) and `check_axioms.lean`: prove symmetric bag-latent role collapse (`M4`) and `n = 5` versus `n = 8` Holm-Bonferroni sign-test power laws, and print kernel axioms across all 65 public theorems.

- `verify_weft104_mechanisms.py`: deterministic standard-library Python exact rational (`fractions.Fraction` and `int`) verifier executing `860` checks with zero floats and zero bare `assert` statements.

- `run_weft104_ablation_sm86.py` and `RECEIPT_WEFT104_SM86_64MODELS.json`: parameter-matched (`86,196` to `86,307` params, `0.13%` spread) PyTorch GPU benchmark and sealed 64-model JSON receipt (`TF32` disabled, `0` checkpoints on disk, `0 B` VRAM leak, live metadata-poison zero-leakage check).

- `README.md` and `SHA256SUMS.txt`: verification instructions, empirical tables, negative results, and SHA-256 manifest.

## Empirical Findings and Negative Boundaries

- **Adaptive impurity gating (`arm_c_adaptive_residual`):** fetches top-6 residuals on `14.76% +- 0.21%` of unseen-world inputs via Stage-1 impurity (`1 - C_2`), entropy, quote masks, and unknown density, hitting `99.75% +- 0.29%` accuracy at `696,622` FLOPs/correct (`8.39x` below token transformer `5,847,172`/`95.12%`; `8/8` wins, `p_Holm = 0.01953`) and `7.26x` less VRAM (`158.4` vs `1,149.9 MiB`).

- **Graph topology and negation deletion:** permuting parent clauses across dispersed filler (`n = 64`) drops the token transformer to `28.91% +- 10.53%`, flat latents (`arm_e_nongraph_latent`) to `29.69% +- 7.28%`, and deranged graphs (`ctrl_shuffled_graph`) to `42.19% +- 11.45%`, versus `65.62%` to `82.03%` on directed graphs (`p_Holm <= 0.03125`), with `100.0%` negation-deletion flip on graph arms.

- **Preserved negative results:** scratch character-hash embeddings face a `7.5 : 1` `taught` versus `by` imbalance and bifurcate across seeds on the unseen compound `taughtby` (`43.75% +- 32.73%` on `arm_c_adaptive_residual` versus `60.94% +- 40.88%` on `arm_b_output_residual` in 2-hop passive tests, `p_Holm = 1.0`; `34.38%` lead for `arm_f_token_transformer` on 1-hop unseen passive).

- **Latency and zero-shot lexical scope:** short-sequence eager-PyTorch kernel launches (`30.11 ms` versus `27.46 ms`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, theoretical FLOP crossover `L*(1/5) = 7`) and zero-shot Swahili lexical gaps (`69.81%` versus `99.75%` on seen languages) remain explicit in the study record.

## Validation

| Check | Command | Result |
|---|---|---|
| Pure-`Init` Lean 4.37.1 compile | `lean -DwarningAsError=true -M 2048 -j 1 Weft104AdaptiveResidualCore.lean` | `RC=0` (`65` theorems, `0` warnings) |
| Fresh kernel replay | `leanchecker --fresh Weft104AdaptiveResidualCore` | `RC=0` |
| Uncached transitive axiom audit | `uncached_axiom_audit.lean Weft104AdaptiveResidualCore --all --compare-lean-cache --fail-on-cache-bug` | `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Exact rational Python verifier (3 modes) | `python3 -I -B` / `-I -O -B` / `-I -B -W error verify_weft104_mechanisms.py` | Byte-identical stdout `69eb1ceffa09...` (`860` checks) |
| Reproducible `SM_86` 64-model receipt | `RECEIPT_WEFT104_SM86_64MODELS.json` | `vram_leak_bytes=0`, `weights_written_to_disk=0`, `e1770f010496...` |

> Automated posting by agentic team with human oversight.
