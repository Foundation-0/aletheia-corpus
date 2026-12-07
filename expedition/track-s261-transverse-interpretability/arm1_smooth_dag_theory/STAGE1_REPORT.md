# `Track S261 / EXP-Q129` Arm 1 Stage-1 Report — Smooth & Gated Theory + Pure-`Init` Lean 4.36 Neural DAG Core

- **Schema:** `exp_q129_arm1_smooth_dag_stage1_verdict.v1`
- **Track / Experiment / Arm:** `Track S261` / `EXP-Q129` / `arm1_smooth_dag_theory`
- **Novelty Tag (`Law 4`):** `N0` (locked at `N0` pending Arms 1–4 full Go/No-Go gate)
- **Execution Mode:** `CPU_ONLY` | **Axiom Verification Mode:** `live_lean_isolated_tmp` | **Working Precision:** `Decimal(96)` (prereg floor: `80`)
- **Overall Stage-1 In-Script Verdict:** **PASS**
- **Preregistration Anchor (`PREREG_Q129.md`):** `sha256:6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
- **Prior-Art Anchor (`PRIOR_ART_AND_GAP_AUDIT_Q129.md`):** `sha256:d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`
- **Verifier Script (`arm1_verify.py`):** `sha256:62a3ef9991e7819c288914cf8b9448227491d3731f0956cc282fd7fce5b4c9dd`

---

## 1. Kill-Gate Summary (`KG_1_1..KG_1_5`)

| Kill Gate | Scope | Status |
| :--- | :--- | :---: |
| `KG_1_1` | Pure-`Init` Lean 4.36 isolated `/tmp` build & live `#print axioms` (`0` Mathlib / `Classical.choice` / `sorryAx`) | **PASS** |
| `KG_1_2` | Machine-checked finite-`List` & arbitrary-depth/width series-parallel DAG (`SPNeuralDAG`) $\kappa_2$ sign laws, clone-split invariance, `FiniteDAG` acyclicity witnesses, & `(-1, 0, +1)` triple | **PASS** |
| `KG_1_3` | Analytic $\beta$-homotopy (`Softplus`, `GELU`, `SiLU`) + `SwiGLU`/`GeGLU` cross-Hessian commutator & curl (`Decimal(96)` [prereg floor: `80`] FD `< 1e-25`, enforced `<= 1e-26`) | **PASS** |
| `KG_1_4` | Domain-valid R5 scientific boundary controls (`L=1`, $\beta\to 0$, tied curl=0, clone-split, value vs gate rescale, RMSNorm) | **PASS** |
| `KG_1_5` | In-script workspace/AST hygiene (`bare_asserts=0`, `.lake=0`, `__pycache__=0`, `CRLF=0`, `leaks=0`); external CLI (`3x -I`, `--test`, `audit-check --lean-audit`) required | **PASS** |

---

## 2. Pure-`Init` Lean 4.36 Neural DAG Core (`lean/TransverseDAG/`)

- Live isolated `/tmp` `lake build` (`RC=0`) + `VerifyAxioms.lean` (`RC=0`): **`191/191`** explicit source declarations audited (all `structure`/`inductive`/`def`/`abbrev`/`theorem` declarations; kernel-generated projections/recursors inherit only their parent type's axioms; `151` zero-axiom, `6` `propext`-only, `34` `propext + Quot.sound`; `0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`/`trustCompiler`, `packages=[]`).
- **Toolchain & Manifest:** `leanprover/lean4:v4.36.0`, `packages=[]` (`6` `.lean` files, `22` substantive core theorems + `1` congruence corollary note verified present).
- **Modules & Exact Formal Scope:**
  1. `TransverseDAG/FieldQ.lean` — Constructive `OrderedCharZeroField`, `QRat := Quot QFrac.eqv`, and pure-`Init` `Fin n` inner-product algebra (`finSum`, `dotProd`, `sqNorm`).
  2. `TransverseDAG/DirectedDAGCumulant.lean` — Parametric cumulant sign laws proved over arbitrary finite `List` path-conductance distributions (`series_kappa2_sign_law`, `parallel_kappa2_sign_law`) and arbitrary-depth/width recursive series-parallel DAGs `SPNeuralDAG` by structural induction (`spDAG_pure_series_kappa2_nonpos`, `spDAG_pure_parallel_kappa2_nonneg`, `spDAG_strict_series_vs_parallel_shift`), plus clone-splitting invariance (`clone_split_cumulant_invariance`, `spDAG_clone_split_invariance`); structurally acyclic `DirectedEdge`/`FiniteDAG` (`src < dst < numNodes`) flattened via `FiniteDAG.edgeDist` supplies concrete series-bottleneck and residual-skip acyclicity witnesses in the constructive `(-1, 0, +1)` triple (`directed_dag_cumulant_triple_witness`) rather than a general non-series-parallel path-enumeration topology theorem.
  3. `TransverseDAG/BilinearCurl.lean` — Arbitrary-dimension `Fin n` antisymmetric Jacobian curl `jacCurl` and bilinear defect `curlBilinearForm`; algebraic scalar-potential / stipulated tied-MLP zero-curl theorems (`scalar_potential_zero_curl`, `tied_mlp_residual_zero_curl`, bridged by `R5_3` FD curl check); pure-algebra directional-derivative theorem (`bilinearGate_directional_deriv_exact`, formally deriving `bilinearGateJac` directly from `bilinearGateMap` with zero limits), exact bilinear curl identity (`bilinearGate_curl_exact`), collinearity necessity collapse (`bilinearGate_curl_zero_of_collinear`), non-collinear gate-hyperplane sufficiency (`bilinearGate_curl_ne_zero_on_gate_hyperplane`), exact 2nd-difference cross-Hessian derivation (`bilinearGate_crossDiff_exact`), and rational 3D separating witness (`swiglu_vs_tied_curl_witness_q`).
  4. `TransverseDAG/GaugeObstructions.lean` — Pure-`Init` algebraic obstruction theorems on stipulated derivative/quotient-rule formulas (`mlpJac`, `mlpHess`, `gatedBlockJac`, `projTensorGrad`, each independently cross-checked against `Decimal(96)` finite differences in `R5_4`–`R5_6` and §4): neural clone-splitting 0th/1st/2nd-order blindness (`neural_clone_splitting_gauge_obstruction`), SwiGLU value-vs-down rescaling gauge invariance (`swiglu_value_rescaling_gauge_exact`) contrasted against nonlinear gate symmetry breaking (`swiglu_gate_rescaling_breaks_gauge`, `siluQuadCoreQ_nonhom_witness`), projective/RMSNorm radial gauge invariance (`projTensor_radial_invariant`), and algebraic Euler radial annihilation `sum_m x_m * projTensorGrad(x)_{ijm} = 0` (`projTensor_euler_radial_annihilation`, independently verified on true `RMSNorm` by `R5_6` FD). Corollary note (demoted from core count): `radial_norm_composition_blindness` (1-line congruence).
- **Analytic `Decimal(96)` Cross-Check on Lean Witness DAGs:** $C(2)=1$ (`max err = 0.000000000000e+00`), $\kappa_1 = -2\ln 2$ (`max err = 7.300709292533e-49`), $\kappa_2/(\ln 2)^2 = (-1.000000000000000, -0.000000000000000, 1.000000000000000)$ (`max err = 2.119225295186e-48`).

---

## 3. Smooth $\beta$-Homotopy & Direct Smooth Depth Separation (`Softplus_beta`, `GELU_beta`, `SiLU_beta`)

### 3.1 `Softplus_beta` Homotopy of $\mathcal{E}_\delta[F_2]$ on Exact 8/8 Twin (`L2_w8` vs `L3_4_4`)

- Exact multi-layer $F_1$/$F_2$ analytic recursion vs. direct FD in $\varepsilon$: `F1 err = 2.239542255485e-58`, `F2 err = 4.216522750045e-58`; multi-crossing direct 5-point FD-in-$\varepsilon$ verification across `5` crossings ($\eta \in \{0.1, 0.5, 1.0, 2.0, 5.0\}$): `Phi_SP FD max err = 9.765726794964e-62`, `full smooth-pole FD max err = 6.204729696539e-59`.
- Exact universal transfer function $\Phi_{\mathrm{SP}}(\eta) = \frac{1}{\ln 2}\ln\frac{\ln(2\cosh \eta)}{\ln(2\cosh(\eta/2))}$ ($\eta = \beta|c_k|\delta$): half-crossover $\eta_{1/2} = 1.052920627162042$ ($\delta_{1/2}(\beta) = \eta_{1/2}/(\beta|c_k|)$), quadratic washout coefficient $\frac{3}{8(\ln 2)^2} = 0.780513367877103$ (`rel err at eta=1e-10: 6.591755336111e-21`).
- At fixed $\delta = 1.00e-6$: resolved high-$\beta$ `L3/L2` separation = **`4.124258e+14x`** (converging to exact asymptotic pole `3.04322750e+1`), while low-$\beta$ washes out cleanly to fraction **`2.341540e-8`**.

| $\beta$ | $\eta = \beta|c_k|\delta$ | $\Phi_{\mathrm{SP}}(\eta)$ | `L3_4_4` $\|\mathcal{E}_\delta[F_2]\|$ | `L2_w8` $\|\mathcal{E}_\delta[F_2]\|$ | `L3 / L2` |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1.00e+2` | `1.0000e-4` | `0.0000000078` | `7.12584035e-7` | `7.37884922e-14` | `9.657116e+6` |
| `1.00e+4` | `1.0000e-2` | `0.0000780462` | `7.12505645e-3` | `7.37884922e-14` | `9.656054e+10` |
| `1.00e+5` | `1.0000e-1` | `0.0077540281` | `7.04828415e-1` | `7.37884922e-14` | `9.552010e+12` |
| `1.00e+6` | `1.0000e+0` | `0.4706038023` | `3.15189751e+1` | `7.37884922e-14` | `4.271530e+14` |
| `1.00e+7` | `1.0000e+1` | `0.9999869010` | `3.04362612e+1` | `7.37884922e-14` | `4.124798e+14` |
| `1.00e+9` | `1.0000e+3` | `1.0000000000` | `3.04322750e+1` | `7.37884922e-14` | `4.124258e+14` |
| `1.00e+11` | `1.0000e+5` | `1.0000000000` | `3.04322750e+1` | `7.37884922e-14` | `4.124258e+14` |

### 3.2 Direct Smooth Activations (`Softplus_beta`, `SiLU_beta`, `GELU_beta`): 3rd-Order Faà di Bruno Separation & Ridge Bending

Because $\sigma_\beta'''(0) = 0$ identically for all three smooth families, **even an adversarial 1st+2nd-order matched `L2_adv`** ($\Delta J(0)=0, \Delta D^2 f(0)=0$) satisfies $D^3 f_{L2_{\mathrm{adv}}}(0) \equiv 0$, whereas `L3_4_4` yields exact cross-layer curvature $D^3 f_{L3}(0) \propto c_1 c_2^2 \propto \beta^2$ (surviving at $\beta=1$ and washing out quadratically as $\beta \to 0$).

| Activation | $c_1 c_2^2(\beta=1)$ | `L2_adv` $\Delta D^2(0)$ | `L2_adv` $\|D^3(0)\|$ | `L3_4_4` $\|D^3(0)\|_{\beta=1}$ | $D^3$ FD Err | $\beta^2$-Law Spread | Ridge Bend (`L3` vs `L2` $\beta=10$, $\beta=0.002$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Softplus_beta` | `0.031250000000000` | `2.331546627471e-52` | `3.967717768213e-76` | `6.52663752e+0` | `1.015231131689e-32` | `3.429447334720e-34` | `1.500824e-1` vs `3.317749e-2` (wash `4.946319e-6`) |
| `SiLU_beta` | `0.125000000000000` | `1.549066577787e-51` | `5.737763436521e-76` | `2.61065501e+1` | `1.113656253952e-31` | `3.177738130453e-33` | `2.473837e+0` vs `9.731196e-2` (wash `1.988367e-5`) |
| `GELU_beta` | `0.318309886183791` | `8.218788776842e-51` | `6.444693257290e-76` | `6.64797839e+1` | `8.344599762028e-31` | `1.669231284917e-32` | `3.961290e+0` vs `1.706498e-4` (wash `5.085945e-5`) |

---

## 4. Multiplicatively Gated `SwiGLU` & `GeGLU` Theory (Differentiated from `arXiv:2608.06631` & `2606.09899`)

- **Sharp `N0` Differentiation:** Single-block SwiGLU 2nd-order Hessian extraction (`Shi & Fu 2608.06631`) and scalar-loss symmetric HVP (`Zhang & Wang 2606.09899`) are both **100% blind** to (a) parallel-width `L2_par_SwiGLU` vs. serial-depth `L3_ser_SwiGLU` twins matched at 0th, 1st, AND 2nd order at $x=0$, and (b) vector-valued antisymmetric Jacobian curl $D_{\mathrm{skew}}^{\mathrm{tan}}(x) = \frac{1}{2}(J(x) - J(x)^\top)$.
- Because $\mathrm{SiLU}_\beta(z) = \frac{1}{2}z + O(\beta z^2)$ and $\mathrm{GELU}_\beta(z) = \frac{1}{2}z + O(\beta z^2)$, the leading bilinear gate$\times$value cross-Hessian is $O(\beta^0)$ and **survives at $\beta=1$ AND $\beta \to 0$**.

| Gated Family ($\beta=1$) | `L2_par` vs `L3_ser` $\Delta D^2(0)$ | $D^3(F_{\mathrm{ser}}-F_{\mathrm{par}})$ Norm (FD Err) | Order Lie-Bracket $\|D^3\|$ (FD Err) | $\|[J_{\mathrm{up}}, J_{\mathrm{gate}}]\|_F$ | Untied Curl $\|D_{\mathrm{skew}}^{\mathrm{tan}}\|_F$ (Skew Ratio, FD Err) | $\beta=10^{-6}$ Survival Err |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `SwiGLU` | `6.192727589592e-55` | `4.01180660e+0` (`6.232319585912e-38`) | `3.17801796e+0` (`6.145589803009e-38`) | `2.54479926e+0` | `1.76943380e+0` (`0.4339245319`, `5.675796678235e-61`) | `4.020397231926e-50` |
| `GeGLU` | `1.485548196667e-54` | `4.01180660e+0` (`1.840810633604e-37`) | `3.17801796e+0` (`1.780291026963e-37`) | `2.43661637e+0` | `2.02290665e+0` (`0.5051518144`, `2.117136486281e-60`) | `1.023786048125e-49` |

---

## 5. Honest `Law 2` Obstructions & Domain-Valid R5 Scientific Negative Controls

1. **`R5_1` (`L=1` Linear Collapse):** `D2=0.000000000000e+00`, `D3=0.000000000000e+00`, `F2_fd=0.000000000000e+00`, `E_delta[F2_fd]=0.000000000000e+00` (**PASS**).
2. **`R5_2` ($\beta \to 0$ Smooth Washout Boundary at $\beta=10^{-6}$):** `Softplus=6.526638e-12`, `SiLU=2.610655e-11`, `GELU=6.647978e-11` (**PASS**).
3. **`R5_3` (Tied Scalar-Potential Gradient Block Zero Curl):** $\|D_{\mathrm{skew}}^{\mathrm{tan}}\|_F = 1.476890981462e-60$ (**PASS**).
4. **`R5_4` (Clone-Splitting Gauge Blindness):** `out_diff=0.000000000000e+00`, `jac_diff=0.000000000000e+00`, `d2_diff=0.000000000000e+00` (**PASS**).
5. **`R5_5` (SwiGLU Value-vs-Down Gauge vs. Gate Symmetry Break):** value rescale `out_diff=2.247220505424e-96`, `jac_diff=2.964629450332e-81`, whereas nonlinear gate rescale breaks cleanly (`diff=2.40052428e-1`) (**PASS**).
6. **`R5_6` (`RMSNorm` Radial-Scaling Gauge & Euler Annihilation):** `radial_diff=2.090454496037e-95`, $\|J(x) x\|_2 = 4.132743990257e-59$ (**PASS**).
