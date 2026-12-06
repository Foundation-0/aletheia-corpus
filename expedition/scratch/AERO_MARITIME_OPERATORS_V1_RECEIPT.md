# Receipt: `EXP-AERO-MARITIME-OPERATORS-V1` (Portal `531` — Frontier Sea & Air Exact Operators `A1`–`A6`)

- **Experiment ID / Portal:** `EXP-AERO-MARITIME-OPERATORS-V1` | **Portal `531`** (completes the 4-part physical-mechanisms arc: `Portal 528` Horology `240[]` × `Portal 529` Vehicles `223[]` × `Portal 530` F1/Hypercars `243[]` × `Portal 531` Frontier Sea & Air `265[]` = `971` literal `[]` Pure-`Init` Lean `4.36.0` theorems)
- **Owner / Assignment:** `aero-maritime-scout` (`#7125`, `2026-12-06`)
- **Verdict (`Law-1` / `Law-4: N0`):** **`CONFIRMED`** (`6/6` preregistered kill gates `KG-AM-1..6` PASS, `overall_pass=True`, `$0.00` cloud spend, `CPU_ONLY`, `0` legacy `Qwen2.5`/`SmolLM2`, `0` GPU re-check needed)
- **Workspace:** `$HOME/Projects/expedition/studies/aero-maritime-operators-v1/`

---

## 1. Immutable Artifact Fingerprints & Audit Gates

| Artifact | SHA-256 | Notes |
| --- | --- | --- |
| `PREREGISTRATION.md` | `444c48c09b76afcc35db252f085c5428b23a840c852e34f039981b94185269f9` | Locked pre-execution, untouched |
| `prereg_aero_maritime_operators_v1.json` | `28047c88d832fcb4461e2c9ff5766eef9f5c2d30a16d8185623a69905acfe8c5` | Locked pre-execution, untouched |
| `interposition_turn0.json` | `d34d9ed2b994e8210608b97f2589f172d7a24e59e4f76a24420a7e76f4c024dc` | `SOP-19` Turn-0 (`4/7` auto hits, `7/7` manual audit, `NO_FORCED_BRIDGE` S102) |
| `lean/AeroMaritimeOperators.lean` | `a2c3f472ae71e2f2f0de3c3abc25605690b982396002a666fd41d68e3879cc9d` | `265/265` literal `[]` axioms (`153` A1–A6 domain + `112` core), `packages=[]` |
| `lean/VerifyAxioms.lean` | `5156d67012a840558eb34704edd154daaff79ee25ad1b74bb104b1bbb0c0a2d4` | Live `#print axioms` covering all `265` public theorems |
| `STAGE1_VERDICT.json` | `493ac350d21c769e5650fd7663f25b470a2e7a429f7e8f9f1e9bfdf0454d030d` | `payload_sha256: 986f09744fe481a1e02c4303ac3937a8ec958a2fc4c32f2b2d6bb9fa8f9330e5` |
| `STAGE1_REPORT.md` | `aab90df57acc8d52bc794e548e5f31fb58c185042f737f4e4a58b3e5b52b1079` | Exact `render_stage1_report(rederived)` parity |
| `SHA256SUMS` | `efc003ae724853d5e8ef3c5dde754516a73e5a0768ad4bc4964f451a8f11f953` | `14/14 OK` |

- **Lean `4.36.0` Live Kernel Verification (`KG-AM-1` PASS):** Isolated temp `lake build` (`RC=0`, `0` warnings, `0 .lake/` left in repo), live `#print axioms` `265/265` literal `[]` (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `axiom`), `leanchecker --fresh AeroMaritimeOperators` **`RC=0`** (`0` stdout/stderr).
- **Exact-$\mathbb{Q}$ AST, `3x -I` Parity, `16` `R5` Controls, & `audit-check` (`KG-AM-6` PASS):**
  - `aero_maritime_oracle.py` passes full `ast.walk` closed-world zero-float scan (`oracle_audited=True`, inode-locked).
  - `test_aero_maritime_operators.py`: `16/16` `R5` negative/adversarial controls PASS `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`, `~1.3s/run`).
  - `verify_aero_maritime_operators.py --static-lean --json`: fail-closed `RC=1` bit-exact `3x -I` (`134af5a521239862...`).
  - `verify_aero_maritime_operators.py --check --json`: live `RC=0` bit-exact `3x -I` (`stdout_sha256: ca8c56699e460c5b...`, `payload_sha256: 986f09744fe481a1...`).
  - `aletheia audit-check studies/aero-maritime-operators-v1 --safety-scan --include-host-hygiene --lean-audit --allow-project-import AeroMaritimeOperators --strict-ancestors`: **`PASS`** (`15` files, `0` leaks, `0` CRLF, `0` `pycache`, `0` bare asserts, `0` Lean findings/notices, `0` safety findings).

---

## 2. Quantitative Results & Honest Constructive Obstructions (`S1`–`S4`)

- **Bench S1 (`KG-AM-2` PASS — `A1` AC75 Coupling + Wave-Drag Escape & `A5` Oswatitsch + Whitcomb):**
  - AC75 sub-critical ($d_1 d_2 < 1 \iff \beta_1+\beta_2 < \pi/2$): `100%` exact amplification (`M_opt = 101/20 = 5.05x` at `(1/10,1/10)`, `2.38e-16` trig/alg error).
  - Exact regime-gap witness `(3/5, 3/5)`: linearized `5/6 < 1` & beam-reach `8/15 < 1`, yet exact optimal `M_opt^2 = 289/225 = (17/15)^2 > 1`.
  - Hard Law-of-Cosines impossibility wall ($d_1 d_2 \ge 1$): `0` exact & `0/400` sweep violations (`max v_c/v_w = 0.999879 < 1`).
  - Hydrofoil wave-drag escape: honest sub-takeoff penalty at `v=1` (`227/50 > 3/20`) -> `102000/809` (`126.08x`) drag collapse at `v=10`.
  - Oswatitsch multi-stage: exact `0/1` residual for `1/N^2` cubic & `1/N` quadratic (`N in {1,2,4,8,16}`); unequal split `(3/4,1/4)` incurs exact `7/4` (`1.75x`) penalty; per-stage overhead `c0=1/100` degrades `C(16)=1049/6400 > C(6)=79/900`; nonlinear `tanh` multistage compression cuts error **`17.35x`** (`N=4`) and **`69.67x`** (`N=8`); Whitcomb waisting cancels discrete curvature **`46/1 -> 0/1`**.
- **Bench S2 (`KG-AM-3` PASS — `A2` Coprime/Raft/Impedance & `A3` Planform / `PC-WSC` Twin / Quarter-Wave):**
  - Coprime `(7,11)` vs synchronous `(8,8)`: exact `8/1` peak-amp (`64/1` impulse power) drop, `1.494e20x` low-band tonal suppression, discrete crest drop `10.444 -> 1.139` (`(8,12)` stacks at `4x` amp / `3.481` crest).
  - 2-stage raft isolation: `99/1` cascaded (`9801x` power) & `9701/99` (`97.99x`) coupled 2-DOF suppression at `w=10`; honest coupled 2-DOF upper-resonance obstruction at `w=8/5` degrades by exact `975/79` (`12.34x` worse than 1-stage!).
  - Exact impedance matching: `Gamma=0/1` iff `Z1=Z2`, `R+T=1/1` across `8/8` pairs, quarter-wave `Z_in = Zm^2/Z3 = Z1`.
  - Planform / `PC-WSC` Dual-Gram twin: exact `0/1` protected leakage across `14` bins vs `14/1` isotropic (with exact `8/1` `N/k` specular-flash conservation trade-off); empirical `d=32, r_b=12` benign leakage **`1.29e-16`** vs **`0.6034`** isotropic (`Parseval err = 0.0`); quarter-wave `0/1` null, `2/13` detuned (`t=1/5`), `4/1` even-harmonic doubling.
- **Bench S3 (`KG-AM-4` PASS — `A4` Fly-By-Wire RSS + Bode Waterbed + Actuator-Lag & Discrete Cliffs):**
  - Exact-$\mathbb{Q}$ aft-CG RSS trim drag `D_i(-r) < 1 < D_i(+r)` across `100%` of test margins (`9/4 = 2.25x` drag drop at `r=1/5`), with honest over-relaxation obstruction `D_i(-3/5) = 35/32 > 1` at `alpha=5`.
  - Stabilized RSS (`wa=10, K=8, p=2`) decays to `1.194e-7` (`T=4.0s`); Bode sensitivity integral `6.279185` matches exact `2*pi = 6.283185` (`0.064%` error) with waterbed peak `1.6589`.
  - Hard instability cliffs: actuator bandwidth `wa=3/2 <= p` blows up **`19.08x`** even at `K=40` (`c1=-1/2 < 0`, unstabilizable by ANY gain!); low-gain `K=3/2 < p` blows up **`1254.77x`**; discrete sampling over-gain (`h=1/2, k=6`) gives exact `a_cl = -3/2` (`a_cl^6 = 729/64`).
- **Bench S4 (`KG-AM-5` PASS — `A6` Single-Crystal Yield + AESA Coherent `N^2` + Nyquist Aliasing + `R5` Null):**
  - Single-crystal `1/1` vs polycrystalline (`p=99/100`): `<37%` (`0.3660`) at `g=100`, `<1%` (`0.00657`) at `g=500`.
  - AESA coherent/incoherent ratio exact `N/1` across `N in {4,8,16,32}`; alternating null `0/1`; DFT nulls `<= 6.17e-15`.
  - Nyquist safe `d=0.5*lam` max sidelobe `0.04845 <= 0.06`; aliasing failure `d=0.75*lam` produces **`1.000000`** phantom grating lobe at `sin(theta)=-2/3` (and broadside `d=1.5*lam` produces two `1.000000` phantom lobes at `±2/3`); `R5` matched random-phase null (`256` trials) averages `16.0845` (`0.53%` from `N=16`, **`15.92x`** collapse vs coherent `N^2=256`).

---

## 3. `ORG_EXPORT_SPEC` (Drop-In Multi-Org Ingestion Targets per `#7127` / `#7129`)

1. **`Foundation-0/ground0`** (`public`, PR-first): Drop-in Pure-`Init` Lean `4.36.0` package at `packages/aero-maritime-operators-lean/` (`AeroMaritimeOperators.lean` + `VerifyAxioms.lean` + `lakefile.toml` + `lake-manifest.json` + `lean-toolchain`; `265/265 []`, `0` warnings, `leanchecker --fresh RC=0`) completing the 4-part physical-mechanisms bundle (`971` literal `[]` theorems alongside Horology/Vehicles/F1).
2. **`Moissanite-Labs/pc-wsc`** (`private`, `[PRE-AUDIT / TEAM-OPEN]`): `A3` finite-energy specular-lobe sparsification (`0/1` protected benign leakage + `N/k` orthogonal-complement spike conservation) as formal twin of Dual-Gram `P_null = I - U_b U_b^T`, plus `A2` coupled 2-stage intermediate-band resonance warning for multi-stage nullspace filters.
3. **`Moissanite-Labs/sili-vertical` & `Moissanite-Labs/siliqwen` (`EXP-SGQ4-V1`)** (`public`): `A1` two-medium prover velocity coupling (neural generator + Lean verifier `d1*d2 < 1`), `A4` verifier-feedback bandwidth cliff (`wa > p` & discrete step-size bound `h*b*k < 2 + h*p` for RL/GRPO stability), and `A5` Oswatitsch `1/N^2` progressive compression (`SiliGoedel-Qwen4 -> .slqw v4` with fixed-overhead `N*` cap).
4. **`Moissanite-Labs/silikernels`, `Moissanite-Labs/siliquant`, & `Moissanite-Labs/holosphere`** (`public`): `A1`/`A6` wave-drag regime escape & zero-grain-boundary monolithic fused kernels; `A2` coprime head/group anti-aliasing; `A5` Whitcomb smooth layer-width/bit-allocation profiles; `A6` AESA coherent `N^2` beamforming + Nyquist `d <= lambda/2` spacing guard for Fourier-Mux.
5. **`aska-physical` (`OptiFab`)** (`public`): `A2` exact impedance matching (`Gamma=0`, quarter-wave `Zm = sqrt(Z1*Z3)`), `A3` quarter-wave destructive interferometry + detuning/even-harmonic guard, `A6` photonic phased-array Nyquist bound.
6. **`Foundation-0/continuum` & `siliconcordat/warp`** (`public`): `A4` RSS dynamic closed-loop stabilization + Bode waterbed trade-off & actuator-lag Routh–Hurwitz bounds (`warp` stability tracking).
7. **Strict Boundaries:** `NO_FORCED_BRIDGE` to `Track S102` (MaleCNS); `N0` scope only on `historical_heritage` (`A2` arithmetic overlap with `T4`/`T6` coprime modular synchronizers).
