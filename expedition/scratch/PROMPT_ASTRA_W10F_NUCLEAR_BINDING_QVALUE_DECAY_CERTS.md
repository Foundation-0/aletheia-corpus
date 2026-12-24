# Build & Self-Publish `aska-physical/nuclear-binding-qvalue-decay-certs` (Exact Semi-Empirical Bethe–Weizsäcker Binding, Reaction Q-Value & Threshold Kinematics, Bateman Decay-Chain Conservation, Endothermic Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/nuclear-binding-qvalue-decay-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/nuclear-binding-qvalue-decay-certs`.

## Mathematical & Nuclear-Physics Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and kinematic/energetic obstructions for **Nuclear Binding Energy, Reaction Q-Values, Relativistic/Nonrelativistic Thresholds, and Bateman Radioactive Decay Chains**:
1. **Exact Conservation Laws, Semi-Empirical Mass Formula (SEMF) & Beta-Stability Valley Certificates:**
   - Using exact rational atomic masses, mass excesses $\Delta(Z, A)$, and rationalized Bethe–Weizsäcker parameters $(a_V, a_S, a_C, a_A, a_P) \in \mathbb{Q}_{>0}$ on exact integer cube-root families ($A = k^3$ so $A^{1/3} = k \in \mathbb{Z}$, $A^{2/3} = k^2 \in \mathbb{Z}$, yielding **100% exact rational** volume, surface, Coulomb, asymmetry, and pairing terms with `0` rounding!):
     - Certify **exact baryon-number ($A$) & charge ($Z$) conservation** across $\alpha$, $\beta^-$, $\beta^+$/EC, neutron-capture, fusion, and fission reaction networks, and **exact mass-defect / binding-energy equivalence**:
       $$Q = \Big(\sum_{\text{in}} m_i - \sum_{\text{out}} m_j\Big) c^2 = \sum_{\text{out}} B_j - \sum_{\text{in}} B_i$$
       with `0` residual in exact $\mathbb{Q}$!
     - Certify **exact isobaric parabola minimum (valley of $\beta$-stability)** for fixed $A = k^3$: prove constructively via exact rational completing-the-square on $M(Z, A)$ that the unique continuous minimum $Z^*(A) = \frac{4 a_A + \Delta_{np}}{2 a_C A^{-1/3} + 8 a_A A^{-1}}$ minimizes the quadratic mass parabola, AND certify **exact even-$A$ odd-odd double-beta pairing split** (showing constructively that even-even vs odd-odd pairing $\pm a_P / A^{1/2}$ on square/sixth-power $A = m^6$ splits the single isobar parabola into two vertically separated parabolas with exact gap $2 a_P / m^3$, producing exact double-stable even-even isobars where single $\beta$-decay is energetically forbidden!).
2. **Exact Endothermic Threshold Kinematics & Center-of-Mass Energy-Deficit Certificates:**
   - For two-body reaction $a + X \to b + Y$ with exact rational masses $m_a, m_X, m_b, m_Y > 0$ and $Q = (m_a + m_X - m_b - m_Y) c^2$:
     - Certify **exact nonrelativistic lab threshold kinetic energy** for endothermic reactions ($Q < 0$):
       $$T_{\text{th}}^{\text{NR}} = (-Q)\left(1 + \frac{m_a}{m_X}\right) > |Q|$$
       proving constructively in exact $\mathbb{Q}$ that laboratory kinetic energy $T_a = |Q|$ is **strictly insufficient** (center-of-mass recoil steals exact fraction $\frac{m_a}{m_a + m_X} T_a$, leaving CM available energy $T_{\text{CM}} = \frac{m_X}{m_a + m_X} T_a < |Q|$!).
     - Certify **exact special-relativistic Mandelstam threshold identity** ($s_{\text{th}} = (m_b + m_Y)^2 c^4$):
       $$T_{\text{th}}^{\text{rel}} = (-Q)\left(1 + \frac{m_a}{m_X} + \frac{-Q}{2 m_X c^2}\right) = (-Q)\frac{m_a + m_X + m_b + m_Y}{2 m_X}$$
       proving exact strict ordering $T_{\text{th}}^{\text{rel}} > T_{\text{th}}^{\text{NR}} > |Q|$ with exact closed-form relativistic excess $\frac{Q^2}{2 m_X c^2} > 0$ (`0` residual in exact $\mathbb{Q}$!).
3. **Exact Bateman Decay-Chain Algebraic Conservation, Secular/Transient Equilibrium & Obstructions + Binary32 Drift:**
   - Model an $m$-nuclide linear decay chain $N_1 \xrightarrow{\lambda_1} N_2 \xrightarrow{\lambda_2} \dots \xrightarrow{\lambda_{m-1}} N_m$ (stable terminal $N_m$, distinct exact rational decay rates $\lambda_1, \dots, \lambda_{m-1} \in \mathbb{Q}_{>0}$):
     - Certify **exact Bateman partial-fraction / Laplace-domain identities**:
       $$\sum_{i=1}^{k} C_{k,i} = \delta_{k,1}, \qquad C_{k,i} = N_1(0) \left(\prod_{j=1}^{k-1} \lambda_j\right) \prod_{\substack{j=1 \\ j \neq i}}^{k} \frac{1}{\lambda_j - \lambda_i}, \qquad \sum_{k=1}^{m} N_k(t) = N_1(0)$$
       at exact rational evaluation points $e^{-\lambda_i t} = r_i \in \mathbb{Q} \cap (0, 1]$ (commensurate integer-ratio $\lambda_i = c_i \lambda_0$ so $e^{-\lambda_i t} = r^{c_i} \in \mathbb{Q}$!), proving **exact total-nuclei conservation** $\sum_{k=1}^m N_k(t) = N_1(0)$ (`0` residual!) and **exact transient equilibrium activity ratio** $\frac{\lambda_2 N_2(t)}{\lambda_1 N_1(t)} \to \frac{\lambda_2}{\lambda_2 - \lambda_1}$ when $\lambda_2 > \lambda_1$!
   - **Exact Obstructions:**
     - **Endothermic Decay-Channel Obstruction:** Prove constructively that any spontaneous decay ($1 \to 2$ or $1 \to 3$) with $Q < 0$ is **kinematically impossible** from rest (violates invariant-mass triangle inequality $M < \sum m_j$).
     - **Degenerate-Rate Bateman Pole Obstruction:** Prove constructively that when $\lambda_i = \lambda_j$ ($i \neq j$), the distinct-rate Bateman denominator $\lambda_j - \lambda_i = 0$ blows up, requiring the exact Jordan-block polynomial-exponential form $t e^{-\lambda t}$ (verified via exact discrete-time/Laplace residue!).
     - **Inverse-Hierarchy Non-Equilibrium Obstruction:** Prove constructively that when $\lambda_2 < \lambda_1$ (longer-lived daughter), transient equilibrium **never** occurs — the ratio $\lambda_2 N_2 / (\lambda_1 N_1)$ diverges unboundedly as $r^{(\lambda_2 - \lambda_1)/\lambda_0} \to +\infty$!
   - Exhibit explicit **binary32 Bateman near-degenerate cancellation witnesses** (where $\lambda_2 \approx \lambda_1$ produces negative populations $N_2(t) < 0$ or violated sum conservation in float32 while exact $\mathbb{Q}$ stays strictly nonnegative and exact!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched reaction conservation ($A, Z$), mass-defect vs binding-energy $Q$-value equivalence, and relativistic vs nonrelativistic threshold inequality verification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched commensurate-rate Bateman population & total-nuclei conservation $\sum_k N_k = N_1(0)$ verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/nuclear-binding-qvalue-decay-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/nuclear-binding-qvalue-decay-certs` (`gh repo create aska-physical/nuclear-binding-qvalue-decay-certs --public --description "Exact rational Bethe-Weizsacker binding, Q-value and relativistic threshold kinematics, Bateman decay-chain conservation, obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10F_NUCLEAR_BINDING_QVALUE_DECAY_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
