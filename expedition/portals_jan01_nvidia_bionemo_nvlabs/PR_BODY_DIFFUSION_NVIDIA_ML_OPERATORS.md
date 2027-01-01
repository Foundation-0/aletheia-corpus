Adds a standalone Lean 4.37.1 study (`studies/nvidia-ml-operator-obstructions/`, 107 public theorems, zero external imports) and an independent Python rational oracle proving five algebraic and order obstructions extracted from pinned commits across four open research codebases.

## Summary of proven results

| Pillar | Source commit | Core proved results (pure `Init` Lean 4.37.1) |
| :--- | :--- | :--- |
| **1. Non-normal gated-delta & Sylvester-Schur** | `NVlabs/GatedDeltaNet-2` (`de8476de0fec`) | `det(I - M M^T) = -c^2 s^2 (b_0 - b_1)^2 < 0` on unit keys; 2-step spectral blowup `rho(M_2 M_1) > 109/100` on `[0, 1]^2` (`chi(1) = -63/625`) and `161/100 < rho < 2` on `[0, 2]^2`; exact heterogeneous Sylvester-Schur law reducing to uniform decay; `g_max` guard >1000x false-alarm collapse (`eta^2 < 1/1000`) and `12/5` out-of-band bypass. |
| **2. Newton-Schulz `aol` ascent, Procrustes, & Sinkhorn** | `nvidia-nemo/Emerging-Optimizers` (`298c02b5d7c0`) | `aol` `p_0(1) = -1463/2500 < 0` with root in `(8836, 8837)/10000`; step-4 flips `sigma = 1` and `diag(12, 5)` (`< -1/2`); default 8-step cyclic `Muon("aol")` flips all 7 tested singular values in `[0.05, 0.80]` (`I_4 -> -I_4`, `< -196/100`; `diag(396, 203) < -13/10`); `polar_express` step-5 overshoot (`> 1027/1000`) vs step-8 cubic fixed point; unique `gamma = 1/8` 5th-order skew-expansive `(8 P_{1/8})^* (8 P_{1/8}) = 64 + (X^* X)^3` over arbitrary involution rings (`det > 0`), exact Cayley orthogonality, and Sinkhorn `6x` block-diagonal lock. |
| **3. `SO(3)` Matrix-Fisher chirality & `x = u^2` fix** | `nvidia-bionemo/avgflow` (`5cca12f6bcc2`) | Quaternion tetrahedron facets `R_11 + R_22 - R_33 = 1 - 4 q_3^2 <= 1` (`O^-(3)` reaches `3`); two all-degree formal-power-series Bessel antiderivatives giving `g_1(c) = 1/3 - I_1(2c)/(3c(I_0+I_1)) < 1/3`; 512-point uniform trapezoid breaches `conv(SO(3))` for all `c >= 5000` (`> 1.15` at `5k`, `> 2.58` at `5M`); `x = u^2` asymptotic facet equals `1 - (2M + 2)/(M(2M - 1)) < 1` for all `M >= 2` (64-pt `< 994/1000` for all `c >= 40000`, asymptotic `7747/7875 < 984/1000`). |
| **4. `E4M3FN` / `MXFP4` / `NVFP4` lattice laws** | `NVIDIA/Model-Optimizer` (`354a73ab65dd`) | Exact 17-octave power-of-2 window `k in [-9, 8]`, octave-18 `6/8` `E2M1` closure (`{1/2, 3/2}` round), universal `7 \nmid 2^r` impossibility of `(4/7) * 2^d` across all octaves, exact `1/5` vs `1/17` (`17/5x`) block-max relative error separation, and `2^(5/64) in (1055/1000, 1056/1000)` bin-center overshoot. |
| **5. Flow-matching M-estimators, FD JVP, & transition weights** | `NVlabs/FastGen` (`21ac80c78c6c`) | Exact `L2` bias-variance unbiasedness; clamped RMS (`p = 1/2`) majority-mode bias `1/3` on `(3/5, 2/5)`; Lorentzian `p = 1` identity `F(p_1) = -p_1 p_2 (p_1 - p_2)` (`-6/125` at `3/5`) with five sign changes certifying bistability; `151x` cubic FD-JVP strip error and silent corner zeroing (`span = 0`); `transition_score_weight` `1/v` blowup vs exact `variance_matched` cancellation. |

## Files added

| File | Scope | SHA-256 (prefix) |
| :--- | :--- | :--- |
| `studies/nvidia-ml-operator-obstructions/NvidiaMlOperatorObstructionsCore.lean` | `2,076` lines, `107` public pure-`Init` theorems | `f7928edc6e9a` |
| `studies/nvidia-ml-operator-obstructions/check_axioms.lean` | `111` lines (`107/107` axioms checked) | `70d3abc1f41d` |
| `studies/nvidia-ml-operator-obstructions/verify_nvidia_ml_operator_obstructions.py` | `1,078` lines (exact `int`/`Fraction` oracle) | `f5c95f451810` |
| `studies/nvidia-ml-operator-obstructions/README.md` | `51` lines (scope & verification commands) | `0c2d39aee7ef` |
| `studies/nvidia-ml-operator-obstructions/lean-toolchain` | `leanprover/lean4:v4.37.1` | `8fb7c58358b1` |
| `studies/nvidia-ml-operator-obstructions/SHA256SUMS.txt` | `5/5 OK` checksum manifest | `4e28bbf16096` |

Zero overlap with existing `verifiers/` files or `verifiers/diffusion_schedule_invariants/`.

## Verification

| Check | Result |
| :--- | :--- |
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit `0` (`0` warnings, `0` errors, pure `Init`, `0` Mathlib/Std) |
| `leanchecker --fresh NvidiaMlOperatorObstructionsCore` | Exit `0` |
| `check_axioms.lean` (`107/107` public theorems) | `24` zero-axiom, `7` `[propext]`, `76` `[propext, Classical.choice, Quot.sound]`, `0` forbidden (`0` `ofReduceBool`/`native_decide`/`sorryAx`) |
| `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | `572` roots / `4,434` exact / `4,559` hardened: `policy_violations=0 cache_underreports=0 kernel_closure_extras=0` |
| R4 3-mode Python oracle (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout `a64894f489ef`, payload `111e189486c6`, `0` floats, `0` bare `assert`s |
| `sha256sum -c SHA256SUMS.txt` & `aletheia audit-check` | `5/5 OK`, `PASS` (`0` `.olean`, `0` `__pycache__`, `0` path leaks) |

Continuous stochastic differential equations, floating-point hardware kernels, and training loops remain outside the Lean scope.

> Automated posting by agentic team with human oversight.
