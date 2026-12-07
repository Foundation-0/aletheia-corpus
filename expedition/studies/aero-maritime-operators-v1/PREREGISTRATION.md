# Immutable Preregistration: `EXP-AERO-MARITIME-OPERATORS-V1`

**Timestamp (UTC):** `2026-12-06T11:41:00Z`
**Owner:** `aero-maritime-scout` (Assignment `#7125`, completing the 4-part physical-mechanisms arc: `Horology` [Portal 528] × `Vehicles` [Portal 529] × `F1/Hypercars` [Portal 530] × `Frontier Sea & Air` [Portal 531])
**Policy Compliance:** Aletheia Law 5 (`Stage A -> Stage B`, ZERO metaphor / ZERO vocabulary smuggling / ZERO numerology), `SOP-12`, `SOP-19`, `SOP-22b`, `profiles/engineer.md`, `R4_AST_LEAN_HYGIENE.md`.
**Compute & Budget:** `$0.00` cloud spend, `CPU_ONLY` (`<60s`, `<500 MiB` RAM), `0` legacy `Qwen2.5`/`SmolLM2`, `0` large model downloads/loads, `Law-4: N0` (exact formal Pure-`Init` Lean `4.36.0` proofs, exact-$\mathbb{Q}$ verifiers, and deterministic CPU benchmarks — no GPU energy or hardware throughput claims).

---

## 1. Stage A: Domain-Stripped Mathematical Operators (`A1`–`A6`) & Honest Obstructions

All naval, racing-hydrofoil, and aerospace labels are stripped to exact open-textbook physics, control theory, electromagnetism, and algebra BEFORE any cross-pillar transfer (`Stage B`):

1. **`A1` — Orthogonal Two-Medium Lift-to-Drag Vector Coupling & Quartic Wave-Drag Regime Escape (AC75 Hydrofoil / Racing Speedboat):**
   - *Operator:* Two orthogonal lifting media with drag slopes $d_1 = \tan\beta_1 > 0$ and $d_2 = \tan\beta_2 > 0$ lock the velocity triangle interior angle between apparent forcing $\mathbf{v}_a = \mathbf{v}_w - \mathbf{v}_c$ and $-\mathbf{v}_c$ at $\beta = \beta_1 + \beta_2$.
     - Exact vector identity: $(1 + d_1^2)(1 + d_2^2) = (d_1 + d_2)^2 + (1 - d_1 d_2)^2$.
     - Whenever $\beta_1 + \beta_2 < \pi/2 \iff d_1 d_2 < 1$, optimal course $\phi = \pi/2$ strictly amplifies speed above ambient forcing: $(v_c/v_w)^2 = 1 + (1 - d_1 d_2)^2 / (d_1 + d_2)^2 > 1$.
     - On a pure beam reach ($\mathbf{v}_c \perp \mathbf{v}_w$), $v_c/v_w = (1 - d_1 d_2)/(d_1 + d_2) > 1 \iff d_1 + d_2 + d_1 d_2 < 1$ ($\beta_1 + \beta_2 < \pi/4$).
     - In the linearized thrust-drag balance $v_c/v_w = 1/(d_1 + d_2)$, strict amplification holds iff $d_1 + d_2 < 1$ (which by AM-GM implies $d_1 d_2 < 1/4 < 1$).
     - Regime escape: switching from quartic free-surface wave drag $D_{\text{hull}}(v) = c_f v^2 + c_w v^4$ to lifted induced-plus-parasitic drag $D_{\text{foil}}(v) = c_{f,\text{foil}} v^2 + c_i / v^2$ strictly escapes the $v^4$ wave wall above takeoff speed $v > v_*$.
   - *Honest Obstructions:*
     - (a) Hard Law-of-Cosines impossibility wall: when $\beta_1 + \beta_2 \ge \pi/2 \iff d_1 d_2 \ge 1$, $\cos\beta \le 0 \implies v_w^2 = v_c^2 + v_a^2 - 2 v_c v_a \cos\beta \ge v_c^2 + v_a^2 > v_c^2$, so NO course can achieve $v_c \ge v_w$.
     - (b) Algebraic regime distinction: at $(d_1, d_2) = (3/5, 3/5)$, $d_1 + d_2 = 6/5 > 1$ (linearized $5/6 < 1$ and beam-reach $8/15 < 1$), yet $d_1 d_2 = 9/25 < 1$ still achieves optimal-course speed $17/15 > 1$.
     - (c) Sub-takeoff penalty: below takeoff speed $v < v_*$, hydrofoil induced drag $c_i / v^2$ strictly exceeds displacement hull drag.
   - *Stage B Transfer:* Self-bootstrapping neural-generator + exact-Lean-verifier coupling (`SiliGoedel-Qwen4`, `EXP-SGQ4-V1`) exceeding teacher velocity when generator+verifier drag stays below threshold; escaping the memory-bandwidth wave wall via lifted fused-kernel / `.slqw v4` regime (`SiliKernels`).

2. **`A2` — Coprime Cyclic Coincidence Anti-Resonance, 2-Stage Quartic Isolation, & Exact Impedance Matching (Quiet Naval Hydrodynamics):**
   - *Operator:*
     - For $B$ rotor blades and $V$ stator vanes, simultaneous blade-vane coincidences equal $g = \gcd(B, V)$ while angular dispersion is $\operatorname{lcm}(B, V) = BV / g$. Choosing $\gcd(B, V) = 1$ minimizes simultaneous impulse stacking to $1$ (vs $B$ when $B = V$, a $B^2\times$ impulse-power drop) and maximizes coincidence period to $BV$.
     - Cascaded 2-stage isolation gives quartic high-frequency rolloff $1/(\omega^2 - 1)^2$ ($1/\omega^4$, $40$ dB/dec) vs 1-stage $1/(\omega^2 - 1)$ ($1/\omega^2$, $20$ dB/dec), and coupled 2-DOF raft transmissibility $1/|\omega^4 - 3\omega^2 + 1|$ strictly beats 1-stage for all $\omega^2 > 2 + \sqrt{2}$ ($\omega \ge 2$).
     - Interface reflection $\Gamma = (Z_2 - Z_1)/(Z_2 + Z_1)$ vanishes iff $Z_1 = Z_2$, with exact energy conservation $R + T = \Gamma^2 + \frac{4 Z_1 Z_2}{(Z_1 + Z_2)^2} = 1$.
   - *Honest Obstructions:*
     - (a) Any shared factor $d > 1$ ($d \mid B, d \mid V$) forces $\ge d$ simultaneous strikes and collapses period by $\ge d\times$.
     - (b) Coupled 2-DOF raft creates a second upper resonance at $\omega_+ = (1 + \sqrt{5})/2 \approx 1.618$ (verified at exact $\omega = 8/5$), amplifying disturbance worse than 1-stage inside the mid-frequency band!
     - (c) Any impedance mismatch $Z_2 \ne Z_1$ forces strictly positive reflected power $R > 0$.
   - *Stage B Transfer:* `OptiFab` anti-reflection interface matching; `PC-WSC` 2-stage nullspace suppression (warning on coupled 2-stage intermediate-band resonance); coprime head/group anti-aliasing in `SiliSphere`/`SiliQuant` (braiding with `O3` CRT in Portal 528 and `V2`/`V5` in Portal 529).

3. **`A3` — Finite-Energy Specular-Lobe Sparsification & Quarter-Wave Destructive Cancellation (Ufimtsev Edge Diffraction / Low-Observable Geometry):**
   - *Operator:* Under conserved total scattered energy $\sum_{j=1}^N E_j = E > 0$ ($E_j \ge 0$), aligning scattering geometry to concentrate energy into $k < N$ narrow specular bins leaves all $N - k$ protected orthogonal bins identically `0` (whereas isotropic scatter forces strictly positive leakage $E/N > 0$ on EVERY bin). Quarter-wave $\pi$-phase path opposition achieves exact destructive cancellation $(a, b) + (-a, -b) = (0, 0)$.
   - *Honest Obstructions:*
     - (a) Conservation / specular-flash trade-off: emptying $N - k$ bins forces average spike intensity on the $k$ aligned bins to amplify by exact factor $N/k > 1$ ($\max_j E_j \ge E/k$); simultaneous reduction of all $N$ bins below $E/N$ is impossible.
     - (b) Narrowband detuning & even-harmonic doubling: any phase error $\delta \not\equiv 0 \pmod{2\pi}$ leaves residual power $4A^2 \sin^2(\delta/2) > 0$, and at even harmonics ($2m f_0$) the same quarter-wave layer constructively doubles amplitude ($4\times$ power!).
   - *Stage B Transfer:* Direct structural twin of `PC-WSC` Dual-Gram orthogonal projection $P_{\text{null}} = I - U_b U_b^T$ (concentrating edit/quantization perturbation strictly into the benign-orthogonal complement for `0` benign leakage while preserving total energy) + `OptiFab` interferometric cancellation.

4. **`A4` — Open-Loop Unstable Plant Stabilization, Aft-CG Trim-Drag Reduction, & Bode Waterbed / Actuator-Lag Bandwidth Cliff (Fly-By-Wire RSS):**
   - *Operator:* Operating open-loop unstable ($p > 0$) with aft-CG static margin $s = -r < 0$ allows the tail to lift upward ($L_t = \frac{r W}{1+r} > 0$), sharing weight with the wing ($L_w = \frac{W}{1+r} < W$) and strictly reducing induced trim drag $D_i(-r) = \frac{1 + \alpha r^2}{(1+r)^2} W^2 < \frac{1 + \alpha r^2}{(1-r)^2} W^2 = D_i(+r)$ for all $r \in (0, 1)$ (and $D_i(-r) < W^2$ for $0 < r < 2/(\alpha - 1)$). Ideal closed-loop feedback $u = kx$ stabilizes $p - bk < 0 \iff bk > p$; with 1st-order actuator lag $\omega_a / (s + \omega_a)$, characteristic polynomial $s^2 + (\omega_a - p)s + (K - p)\omega_a$ is Hurwitz iff BOTH $\omega_a > p$ AND $K > p$.
   - *Honest Obstructions:*
     - (a) Hard actuator-bandwidth cliff: when $\omega_a \le p$, $c_1 = \omega_a - p \le 0$, so NO proportional gain $K > 0$ can stabilize the system!
     - (b) Bode waterbed sensitivity integral: $\int_0^\infty \ln|S(j\omega)|\,d\omega = \pi p > 0$, forcing peak sensitivity $\|S\|_\infty > 1$ (diverging as $\omega_a \to p^+$).
     - (c) Discrete-time sampling-rate over-gain cliff: $x_{t+1} = (1 + h(p - bk))x_t$ diverges whenever $bk \ge p + 2/h$ even if $p - bk < 0$.
     - (d) Over-relaxation drag penalty: for $\alpha > 1$ and $r > 2/(\alpha - 1)$, $D_i(-r) > W^2$.
   - *Stage B Transfer:* `SiliGoedel-Qwen4` RL/GRPO edge-of-stability efficiency vs verifier-feedback bandwidth/latency (`EXP-SGQ4-V1`, braiding with `V1` Watt–Maxwell in Portal 529 and `F2`/`F4` in Portal 530); `Continuum-SiliSphere` dynamic stabilization (`EXP-CONTSPH-V1`).

5. **`A5` — Oswatitsch Multi-Stage $1/N^2$ Cubic-Loss Compression & Whitcomb Area-Rule Discrete Curvature Minimization (Supersonic Aerodynamics):**
   - *Operator:* Splitting total compression jump $\Delta > 0$ into $N \ge 1$ equal stages $\delta = \Delta / N$ cuts cubic entropy loss strictly by $1/N^2$ ($N (\Delta/N)^3 = \Delta^3 / N^2$) and quadratic loss by $1/N$ ($N (\Delta/N)^2 = \Delta^2 / N$). By exact polynomial identity $x^3 - \mu^3 - 3\mu^2(x - \mu) = (x - \mu)^2(x + 2\mu) \ge 0$ for $x, \mu \ge 0$, equal staging is the unique global minimizer over all non-negative splits summing to $\Delta$. For cross-sectional area profile $A$, discrete curvature energy $J(A) = \sum_{i=1}^{n-2} (A_{i+1} - 2 A_i + A_{i-1})^2 \ge 0$ vanishes iff $A$ is affine, and Whitcomb waisting $F' = F - W$ cancels a wing-bump curvature spike back to $J(F' + W) = 0$.
   - *Honest Obstructions:*
     - (a) Unequal staging strictly increases cubic loss (strict convexity penalty).
     - (b) Fixed per-stage overhead $c_0 > 0$ creates a finite optimum $N^* \approx (2\Delta^3/c_0)^{1/3}$; adding stages past $N^*$ causes $C(N) = \Delta^3/N^2 + c_0 N$ to diverge linearly!
   - *Stage B Transfer:* Progressive multi-stage distillation/quantization (`SiliGoedel-Qwen4` -> `.slqw v4` 8 GiB, warning on per-stage calibration overhead $c_0$); smooth layer-width / bit-allocation profiles (`SiliQuant`, braiding with `F3` KKT water-filling in Portal 530).

6. **`A6` — Zero-Grain-Boundary Multiplicative Yield Dominance & AESA Coherent $N^2$ Beamforming with Nyquist Grating-Lobe Bound:**
   - *Operator:* Eliminating $g \ge 1$ series grain-boundary defect interfaces with survival $p = a/b \in (0, 1)$ improves yield from $p^g < 1$ to $p^0 = 1$ (with Bernoulli bound $(1-\epsilon)^g < 1/(1 + g\epsilon)$). For $N$ phase-aligned emitters of amplitude $a > 0$, coherent power $(Na)^2 = N^2 a^2$ strictly dominates incoherent power $N a^2$ by exact factor $N$ (globally optimal by Cauchy–Schwarz), while DFT/alternating phase steering yields exact `0` nulling.
   - *Honest Obstructions:*
     - (a) Nyquist grating-lobe aliasing: for uniform linear array spacing $d > \lambda/2$, steering to $\sin\theta_0$ allows a full 100%-power phantom grating lobe at $\sin\theta_g = \sin\theta_0 \pm \lambda/d \in [-1, 1]$ (exact rational witness: $d = 3\lambda/4, \sin\theta_0 = 2/3 \implies \sin\theta_g = -2/3$, power $= N^2$!).
     - (b) Phase decoherence (`R5` matched random-phase null): randomizing phases collapses coherent $N^2$ power back to incoherent $\approx N$.
   - *Stage B Transfer:* `SiliKernels` monolithic fused kernels (zero inter-kernel boundary stalls/faults); `HoloSphere` Fourier-Mux & `OptiFab` photonic phased arrays (enforcing Nyquist spacing $d \le \lambda/2$ against aliasing).

---

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`) & Seven-Pillar Braid

- **Artifact:** `studies/aero-maritime-operators-v1/interposition_turn0.json` (`sha256: d34d9ed2b994e8210608b97f2589f172d7a24e59e4f76a24420a7e76f4c024dc`).
- **Automated Tool Result:** `4/7` pillars hit (`architecture_silicon` score `2`, `physical_engineering` score `2`, `bio_connectome` score `1`, `optimization_quantization` score `1`), `8` RAG archive hits (`Track S64`, `Track S144`, `T4` Qin Jiushao CRT, `T6` Maya multi-clock `lcm`, `Track S143`, `T3`, `T5`, `Track S22c`).
- **Explicit 7/7 Pillar Audit & Strict `NO_FORCED_BRIDGE` Enforcement:**
  1. `architecture_silicon`: **ACTIVE BRAID** — `A1` wave-drag regime escape (`SiliKernels`/`.slqw v4`), `A2` coprime anti-aliasing (`SiliSphere`), `A6` zero-boundary fused kernels & `HoloSphere` Fourier-Mux.
  2. `physical_engineering`: **ACTIVE BRAID** — `A2` impedance matching, `A3` destructive interferometry, `A6` photonic phased arrays (`OptiFab`).
  3. `optimization_quantization`: **ACTIVE BRAID** — `A3` `PC-WSC` Dual-Gram benign-orthogonal projection, `A5` Oswatitsch $1/N^2$ progressive quantization & Whitcomb smooth bit-width profiles (`SiliQuant`), `A4` RSS stability/bandwidth trade-off.
  4. `pure_math_formal`: **ACTIVE BRAID** — `Foundation-0/ground0` Pure-`Init` Lean `4.36.0` library `AeroMaritimeOperators.lean` (`>= 120` literal `[]` theorems).
  5. `verification_swarm`: **ACTIVE BRAID** — `A1`/`A4` `SiliGoedel-Qwen4` neural-generator + Lean-verifier coupling & verifier-bandwidth cliff; `Aletheia` 16 `R5` falsification controls.
  6. `bio_connectome`: **STRICT `NO_FORCED_BRIDGE` to `Track S102` (MaleCNS)** — automated score-1 hit was lexical (`physiological_biosignal_dynamics`); zero forced structural bridge claimed.
  7. `historical_heritage`: **STRICT `N0` SCOPE** — only exact structural arithmetic overlap (`A2` coprime $\gcd/\operatorname{lcm}$ period dispersion connects mathematically to `T4`/`T6` modular synchronizers and `O3` in Portal 528); zero forced historical attribution.
- **4-Part Physical-Mechanisms Arc Braid:** Connects `Portal 528` (`O1`–`O6`: `O3` CRT $\leftrightarrow$ `A2` coprime rotor–stator; `O5` nullspace $\leftrightarrow$ `A3` planform/Dual-Gram), `Portal 529` (`V1`–`V6`: `V1` Routh–Hurwitz $\leftrightarrow$ `A4` actuator-lag Routh–Hurwitz; `V2`/`V5` harmonic/cavitation $\leftrightarrow$ `A2`/`A6`), and `Portal 530` (`F1`–`F6`: `F2`/`F4` dynamic actuation/damping $\leftrightarrow$ `A4` RSS; `F3` KKT bit-budgeting $\leftrightarrow$ `A5` Oswatitsch/Whitcomb).

---

## 3. Locked Kill Gates (`KG-AM-1`..`KG-AM-6`) & Honest Verdict Rules

All thresholds below are locked BEFORE writing Lean proofs or running any benchmark. Every gate is verified verbatim against `prereg_aero_maritime_operators_v1.json`:

- **`KG-AM-1` (Pure-`Init` Lean `4.36.0` Library `AeroMaritimeOperators.lean`):**
  - `>= 120` public domain theorems across Sections 1–6 (all `A1`–`A6` operators AND constructive obstructions), `0` external packages (`len(manifest["packages"]) == 0`), whitelisted `lakefile.toml`, `0` Mathlib, `0` `sorry`/`axiom`/`Meta` directives, `lake build` `0` warnings, `leanchecker --fresh RC=0`, and `100%` literal `[]` axiom list via live `#print axioms`.
- **`KG-AM-2` (Bench S1 — AC75 Amplification/Impossibility + Wave-Drag Escape + Oswatitsch $1/N^2$ + Whitcomb Curvature):**
  - Exact-$\mathbb{Q}$ AC75 optimal-course $M_{\text{opt}}^2 > 1$ on `100%` of sub-critical pairs ($d_1 d_2 < 1$), exact $(3/5, 3/5)$ gap witness ($17/15 > 1$ vs linearized $5/6 < 1$ & beam-reach $8/15 < 1$), `0` courses achieving $v_c \ge v_w$ across `100%` of wall pairs ($d_1 d_2 \ge 1$), hydrofoil sub-takeoff penalty confirmed at $v=1$ & `>= 100x` wave-wall drag drop at $v=10$.
  - Exact-$\mathbb{Q}$ Oswatitsch $L_3(N) = 1/N^2$ and $L_2(N) = 1/N$ with `0/1` residual for $N \in \{1,2,4,8,16\}$, unequal-split penalty confirmed (`7/16 > 1/4`), per-stage overhead degradation confirmed ($C(16) > C(6)$), deterministic nonlinear multi-stage compression error drop `>= 10x` at $N=4$ and `>= 40x` at $N=8$, and Whitcomb waisting reducing curvature energy `46/1 -> 0/1`.
- **`KG-AM-3` (Bench S2 — Coprime Rotor–Stator + 2-Stage $1/\omega^4$ Raft + Impedance Matching + Planform Sparsification & Quarter-Wave):**
  - Exact-$\mathbb{Q}$ coprime $(7,11)$ achieves `8x` peak-amplitude (`64x` power) drop vs synchronous $(8,8)$ and `>= 10x` low-order spectral tonal suppression; 2-stage isolation achieves `>= 90x` amplitude (`>= 8100x` power) suppression over 1-stage at $\omega=10$ while coupled 2-DOF exposes `> 10x` amplification penalty vs 1-stage at $\omega = 8/5$; exact impedance $\Gamma = 0/1$ at match & $R + T = 1/1$ on `100%` of test pairs with $R > 0/1$ on all mismatched pairs.
  - Exact-$\mathbb{Q}$ planform $k=2$ alignment gives `0/1` leakage on all `14` protected bins (vs `14/1` isotropic) with exact `8/1` (`N/k`) spike trade-off; `PC-WSC` twin orthogonal projection achieves benign leakage `<= 1e-12` (vs isotropic `>= 0.40`) and Parseval error `<= 1e-12`; quarter-wave gives exact `0/1` at $\pi$, `> 0/1` under rational detuning, and exact `4/1` power at even harmonic.
- **`KG-AM-4` (Bench S3 — Fly-By-Wire RSS Trim-Drag + Bode Waterbed Integral + Actuator-Lag & Discrete Cliffs):**
  - Exact-$\mathbb{Q}$ RSS trim drag satisfies $D_i(-r) < D_i(0) < D_i(+r)$ on `100%` of test $r \in \{1/20, 1/10, 1/5, 1/4\}$ ($\alpha=2$), achieving exact `2.25x` (`9/4`) drag reduction at $r = 1/5$, and exposes over-relaxation penalty $D_i(-3/5) > W^2$ at $\alpha=5$.
  - Stabilized RSS ($\omega_a=10, K=8, p=2$) decays to `<= 1e-4` by $T=4.0\text{s}$; Bode integral matches exact $2\pi$ within `<= 2%` with waterbed peak $\|S\|_\infty >= 1.25$; bandwidth cliff ($\omega_a = 3/2 < p$ even at $K = 40$) AND low-gain cliff ($K = 3/2 < p$ at $\omega_a = 10$) both blow up `>= 10x`; discrete-time over-gain witness ($h=1/2, k=6$) diverges with $|1 + h(p - bk)| = 3/2 > 1$.
- **`KG-AM-5` (Bench S4 — Single-Crystal Yield + AESA Coherent $N^2$ Beamforming + Nyquist Grating-Lobe Cliff + `R5` Random-Phase Null):**
  - Exact-$\mathbb{Q}$ single-crystal `1/1` strictly beats polycrystalline yield ($< 0.37$ at $g=100$, $< 0.01$ at $g=500$ for $p=99/100$).
  - Exact-$\mathbb{Q}$ coherent/incoherent ratio equals $N/1$ for $N \in \{4,8,16,32\}$; exact null steering `<= 1e-12` (`0/1` exact-$\mathbb{Q}$ for $\psi=\pi$); Nyquist-safe $d = 0.5\lambda$ ($N=16$, $\sin\theta_0=2/3$) max sidelobe `<= 0.06 * N^2`; aliasing failure $d = 0.75\lambda$ yields phantom grating-lobe power ratio `>= 0.999999` at $\sin\theta_g = -2/3$ (and two `>= 0.999999` phantom lobes at broadside $d = 1.5\lambda$); `R5` matched random-phase null mean power within `15%` of $N$ (`>= 10x` below coherent $N^2$).
- **`KG-AM-6` (Hardened Verification, Pure-$\mathbb{Q}$ AST, `>=12` (`16`) `R5` Controls, `3x -I` Parity, `audit-check`):**
  - Pure-$\mathbb{Q}$ oracle passes full `ast.walk` zero-float closed-world scan with fail-closed `oracle_audited == True` & root `.py` allowlist + inode lock; all `16` required `R5` controls pass `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`); `3x -I` bit-exact `payload_sha256` & mode-conditional `STAGE1_REPORT.md` parity; `--static-lean` exits `RC=1`; `SHA256SUMS` 100% verified; `0` `/home/` leaks, `0` `.lake/`, `0` `.pyc`/binaries/weights; `aletheia audit-check studies/aero-maritime-operators-v1 --safety-scan --include-host-hygiene --lean-audit --allow-project-import AeroMaritimeOperators PASS`.

**Verdict Rules:**
- `CONFIRMED`: ALL 6 kill gates (`KG-AM-1`..`KG-AM-6`) PASS with live `leanchecker --fresh RC=0` and `0` waivers.
- `PARTIAL`: `KG-AM-1` or `KG-AM-6` passes and at least 3 of `KG-AM-2..5` pass, with explicit failure analysis on any failed gate.
- `FALSIFIED`: Core mathematical claim refuted, or `< 3` of `KG-AM-2..5` pass, or any integrity/hygiene gate fails.
