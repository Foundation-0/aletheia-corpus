# Frontier Pure-Mathematics SOP-27 Why-Peel & Unlock Strike (`LPI-454`): Beyond Hume's Clock and the Greedy Metallic Clock (Norm $+1$ Smith-Torus, Degree-3 Tribonacci Rauzy-Torus $q^3$ & Boundary Defect, and Prime-Power Witt-Carry Lifting)

## Authoritative Verified Inputs on Disk (Read First!)
1. Shipped `Foundation-0/math0#549` greedy metallic clock manuscript (norm $-1$, $\beta^2 = m\beta + 1$, $q^2$ periodic states, 2-factor Smith formula $\gcd(q,\delta_1)\gcd(q,\delta_2)$):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/eim1_metallic_clock_smith_factors/MANUSCRIPT.md`
2. EIM-1 Hume's clock Q1/Q2/Q6 & `{1,3,4}` matched control exact derivations:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/clock.part.md`

## Core Frontier Questions (100% Exact Integer Arithmetic, Zero Floats!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra122_hume_metallic_clock_whypeel_bedrock/`.

### Part 1 (Hypothesis H1): Norm $+1$ Quadratic Metallic Clocks ($\beta^2 = m\beta - 1$, $m \ge 3$)
In `clock.part.md`, we proved that for norm $+1$ quadratic units (such as $\beta = \varphi^2$, $m = 3$), NO positive rational $p/q \in (0,1)$ is purely periodic because the conjugate $\bar\beta = +1/\beta \in (0,1)$ keeps the natural-extension attractor strictly on the nonpositive side of the diagonal.
- **TEST & PROVE (or FALSIFY!):** Look at the FULL lattice $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$ under the greedy map $T_+(x) = \beta x - \lfloor \beta x \rfloor$ (digits $d \in \{0, \dots, m-1\}$; note $\beta \in (m-1, m)$!).
  1. What is the **EXACT natural-extension periodic domain $D_m^{(+)}$** in Minkowski coordinates $(x, \bar x)$? (Note: $\beta$ has $\beta$-expansion $d_\beta(1) = (m-1, m-2, m-2, \dots)$ — a non-finite infinite Parry expansion, unlike the finite Parry expansion $d_\beta(1) = (m, 1)$ for norm $-1$!)
  2. **KILL GATE / SHARP QUESTION:** How many purely periodic states exist in $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$? Is it **EXACTLY $q^2$**, OR **$q^2 - q$**, OR **$q^2 - 1$**, OR something else (and WHY — exact residue-class crossing proof, tracking the boundary point $x=0$ / $y=0$ and the Parry tail $1/(m-2)$ / fixed point!)?
  3. Does the exact Smith normal form of $M_+^n - I$ (where $M_+ = \begin{pmatrix}0 & -1 \\ 1 & m\end{pmatrix}$, $\det M_+ = +1$) STILL count the $n$-periodic states — or is there an **exact boundary defect** subtracted from $\gcd(q,\delta_1)\gcd(q,\delta_2)$?! Prove the exact theorem for ALL $m \ge 3, q \ge 1, n \ge 1$ and verify exhaustively on a wide grid of $(m, q, n)$ using 100% exact integer arithmetic (zero floats)!

### Part 2 (Hypothesis H2): Degree-3 Tribonacci Clock ($\beta^3 = \beta^2 + \beta + 1$) — Full $q^{-1}\mathbb{Z}[\beta]$ Periodic Count vs Rauzy Fractal Boundary!
In `clock.part.md`, we proved pure periodicity of *rationals* breaks at $\gamma_3 < 26/27$ because the real slice of the Rauzy fractal opens a gap.
- **TEST & PROVE (or FALSIFY!):** Look at the FULL cubic lattice $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$ under the greedy Tribonacci map $T_3(x) = \beta x - \lfloor \beta x \rfloor$ (binary digits $\{0,1\}$ avoiding $111$)!
  1. Using 100% exact integer arithmetic in $\mathbb{Z}[\beta]$ (using exact sign-decision via norm/Sturm/integer interval enclosure of $\beta$, ZERO floats!), exhaustively compute the EXACT set of purely periodic states in $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$ and their cycle lengths for $q = 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12$ (as large as fast `< 90s` exact verification allows!).
  2. **CRITICAL QUESTION:** Is the total count of purely periodic states in $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$ **EXACTLY $q^3$** for every $q \ge 1$, AND does the count of states returning after $n$ steps equal **EXACTLY** $\prod_{i=1}^3 \gcd(q, \delta_i(C_3^n - I))$ where $C_3$ is the $3\times 3$ Tribonacci companion matrix — **OR** do rational/cubic boundary points on the fractal boundary $\partial\mathcal{R}$ cause an **exact discrepancy from $q^3$**?!
  3. Prove the exact mechanism (either exact $q^3$ bijection via Rauzy fractal fundamental-domain tiling + zero boundary lattice collisions, OR exhibit the minimal exact colliding residue class on $\partial\mathcal{R}$ and prove the exact defect formula!). Also check the general $k$-bonacci pattern ($k=4$ for small $q$)!

### Part 3 (Hypothesis H3): Prime-Power Witt-Carry / Chain-Ring Lifting Obstruction of Metallic Clock Periods!
Connect `math0#549` directly to our prime-power lifting / chain-ring defect framework (`SOL-43`/`SOL-45`):
- For a prime $p$ and metallic companion matrix $M = \begin{pmatrix}0&1\\1&m\end{pmatrix}$ of period $\pi_m(p)$ modulo $p$, write $M^{\pi_m(p)} = I + p W_m(p)$ over $\mathbb{Z}$.
- Prove the exact relationship between the **Witt-carry matrix $W_m(p) \bmod p$**, the Smith factors $(\delta_1(M^{\pi_m(p)} - I), \delta_2(M^{\pi_m(p)} - I))$, and the **chain-ring lifting defect** of $p^2$-periodic orbits from $(\mathbb{Z}/p\mathbb{Z})^2$ to $(\mathbb{Z}/p^2\mathbb{Z})^2$ (specifically: $\operatorname{rk}_{\mathbb{F}_p}(W_m(p)) \in \{0, 1, 2\}$ — can rank `1` occur, or does the symmetry/commutant of $M$ force $\operatorname{rk}_{\mathbb{F}_p}(W_m(p)) \in \{0, 2\}$ ONLY except at ramified primes $p \mid (m^2 + 4)$?!).
- Prove the exact classification across unramified vs ramified primes $p \mid \Delta = m^2 + 4$ (exhibiting exact minimal witnesses of EVERY realizable rank of $W_m(p) \bmod p$, including Wall-Sun-Sun / metallic-Wall-Sun-Sun primes where $W_m(p) \equiv 0 \pmod p$ for small $m$!).

### Part 4: Exact Structural Contrast Against Non-Pisot Scaling Clocks (`Λ_Lock = 3722/2705`) & Zero-Drift Phase Registers
- Prove the crisp exact obstruction separating rational-ratio discrete-scale clocks ($\beta = a/b \in \mathbb{Q} \setminus \mathbb{Z}$, $b \ge 2$) from Pisot unit clocks: under $x \mapsto (a/b)x \bmod 1$, denominators blow up ($b^n$-adic) and NO finite lattice $q^{-1}\mathbb{Z}[\beta]$ exists with bounded conjugate contraction, whereas Pisot units provide exact finite-state reversible bijection on $(\mathbb{Z}/q\mathbb{Z})^d$ with exponential conjugate self-healing $|\bar\beta|^n = \beta^{-n}$.

## Strict Deliverables & Verification
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra122_hume_metallic_clock_whypeel_bedrock/`:
1. `ASTRA122_CLOCK_WHYPEEL_BEDROCK_REPORT.md` (rigorous theorems, complete proofs, exact tables for H1, H2, H3, and Part 4, with honest `N0/N1/N2` prior-art & scope accounting!).
2. `verify_clock_whypeel_bedrock.py` (100% stdlib exact `int` / `Fraction` arithmetic — ZERO floats! Deterministic, fast `< 120s`, verifies every single count, theorem, witness, and counterexample!).
3. Run 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `0B` stderr, `PYCACHE=0`).
4. Write a concise `<=26`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA122_CLOCK_WHYPEEL_BEDROCK_RECEIPT.md`
   summarizing the exact verdicts on H1, H2, H3, and Part 4, 3-mode stdout SHA-256, wall times, and `PYCACHE=0`.
