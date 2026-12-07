# Stage-1 Verification Report: `EXP-AERO-MARITIME-OPERATORS-V1`

- **Verdict:** `CONFIRMED` (`overall_pass=True`)
- **Portal / Novelty Tier:** Portal `531` | `Law-4: N0` | `CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS`
- **Preregistration SHA-256:** `28047c88d832fcb4461e2c9ff5766eef9f5c2d30a16d8185623a69905acfe8c5`
- **Payload SHA-256:** `986f09744fe481a1e02c4303ac3937a8ec958a2fc4c32f2b2d6bb9fa8f9330e5`
- **Axiom Verification Mode:** `LIVE_LEAN_LITERAL_EMPTY`
- **Pure-Q Oracle Audited:** `True` | **Workspace Hygiene:** `True`

## 1. Kill-Gate Summary

| Gate | Status |
| --- | --- |
| `KG-AM-1` | `PASS` |
| `KG-AM-2` | `PASS` |
| `KG-AM-3` | `PASS` |
| `KG-AM-4` | `PASS` |
| `KG-AM-5` | `PASS` |
| `KG-AM-6` | `PASS` |

## 2. Pure-`Init` Lean `4.36.0` Formalization (`AeroMaritimeOperators.lean`)

- Live `lake build` (`RC=0`, `0` warnings), `leanchecker --fresh` (`RC=0`), `265/265` literal `[]` axioms (`153` domain theorems in Sections 1-6).
- External packages: `0` | Static findings: `0`.

## 3. Benchmarks `S1`-`S4` Quantitative Results & Honest Obstructions

### Bench S1: AC75 Two-Medium Coupling + Wave-Drag Escape + Oswatitsch `1/N^2` + Whitcomb Curvature
- **AC75 Amplification (`d1*d2 < 1`):** `subcritical_all_amp=True`, trig/alg max rel err `2.384e-16`.
- **Regime Gap Witness `(3/5, 3/5)`:** `gap_witness_ok=True`, exact `M_opt^2 = 289/225` (>1) while linearized `5/6 < 1` and beam-reach `8/15 < 1`.
- **Impossibility Wall (`d1*d2 >= 1`):** `0` exact violations, `0` sweep violations (`max v_c/v_w = 0.999879 < 1`).
- **Hydrofoil Wave-Drag Escape:** Sub-takeoff penalty at `v=1` (`True`), `v=10` drag drop `102000/809` (`126.08x`).
- **Oswatitsch & Whitcomb:** Exact `0/1` cubic/quadratic residuals (`True`), skew `(3/4,1/4)` penalty `7/4` (`7/16` vs `1/4`), overhead degradation `C(16)=1049/6400 > C(6)=79/900`, nonlinear multistage gain `17.35x` (`N=4`) and `69.67x` (`N=8`), Whitcomb curvature `46/1 -> 0/1`.

### Bench S2: Coprime Rotor-Stator + 2-Stage `1/w^4` Raft + Impedance Matching + Planform / `PC-WSC` Twin
- **Coprime Anti-Resonance `(7,11)` vs `(8,8)`:** `8/1` peak-amp drop (`64/1` power), low-band tonal suppression `1.494e+20x`, crest ratio `10.444 -> 1.139`.
- **2-Stage Raft Isolation:** At `w=10`, cascaded gain `99/1` and coupled 2-DOF gain `9701/99`; coupled 2-DOF upper-resonance obstruction at `w=8/5` degrades by `975/79` (`12.34x` worse than 1-stage).
- **Impedance Matching & Quarter-Wave:** `impedance_all_ok=True`, quarter-wave null `0/1`, detuned (`t=1/5`) `2/13`, even-harmonic `4/1`.
- **Planform / `PC-WSC` Dual-Gram Twin:** Exact protected leakage `0/1` vs `14/1` isotropic (`8/1` spike conservation trade-off); empirical benign leakage `1.290e-16` vs isotropic `0.6034`, Parseval err `0.000e+00`.

### Bench S3: Fly-By-Wire RSS Trim Drag + Bode Waterbed + Actuator-Lag & Discrete Cliffs
- **RSS Aft-CG Trim Drag:** `rss_dominance_all=True`, `r=1/5` drag ratio `9/4` (`2.25x`), over-relaxation obstruction (`alpha=5, r=3/5`) `D_i = 35/32 > 1`.
- **Closed-Loop Stabilization & Bode Waterbed:** Stabilized RSS tail `1.194e-07` (`T=4.0s`); Bode integral `6.279185` vs exact `2*pi=6.283185` (`rel_err=0.000637`), waterbed peak `1.6589`.
- **Hard Cliffs:** Bandwidth cliff (`wa=3/2, K=40`) peak `19.08x`; low-gain cliff (`K=3/2`) peak `1254.77x`; discrete over-gain witness `a_cl=-3/2` (`a_cl^6=729/64`).

### Bench S4: Single-Crystal Yield + AESA Coherent `N^2` + Nyquist Grating-Lobe Aliasing + `R5` Null
- **Single-Crystal Yield (`p=99/100`):** `g=0` is `1/1`, `g=100 < 37%` (`True`), `g=500 < 1%` (`True`).
- **AESA Coherent & Nulling:** Exact `N/1` ratio across `N in {4,8,16,32}` (`True`), exact alternating null `0/1`, DFT null max `6.173e-15`.
- **Nyquist Bound vs Aliasing:** Safe `d=0.5*lam` max sidelobe `0.04845 <= 0.06`; aliased `d=0.75*lam` phantom lobe at `sin(theta)=-2/3` hits `1.000000`; broadside `d=1.5*lam` hits `1.000000` / `1.000000`.
- **`R5` Random-Phase Null (`256` trials, `N=16`):** Mean power `16.0845` (`rel_err=0.0053` vs `N=16`, `15.92x` collapse vs coherent `N^2=256`).
