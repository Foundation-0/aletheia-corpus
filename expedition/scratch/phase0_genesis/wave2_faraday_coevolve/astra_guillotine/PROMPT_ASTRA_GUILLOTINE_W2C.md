# Cross-Family Adversarial Guillotine & Analytic Proof: Neon Wave-2C Co-Evolving / Sign-Sum / Median-Quantizer Miracles

Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_coevolve/NEON_FARADAY_COEVOLVE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_coevolve/miracle_w2c_1_coevolve.c`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_coevolve/miracle_w2c_2_signsum.c`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_coevolve/miracle_w2c_3_medquant.c`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_coevolve/astra_guillotine/`

## Mission (Zero-Shared-Code Cross-Family Referee + Analytic Proof!)
Be RUTHLESS. Write independent exact rational/algebraic/integer probes (ZERO floats for W2C-2 and W2C-3 — remember floating-point precision traps like Miracle 1's $\mathbb{Q}(\sqrt{17})$ escape!). Test EVERY claim on adversarial inputs and either **FALSIFY WITH AN EXACT COUNTEREXAMPLE** or **PROVE ANALYTICALLY WITH SHARP BOUNDARIES**:

1. **Miracle W2C-1 (Gauss-Seidel Co-Evolving Skew-Majority Oriented Graphs -> Universal `++-++---`, `spin_P=8`, full period `{8,16}`):**
   - Wait: test adversarial tie-free weighted graphs (large negative/positive weights, non-symmetric weights, dense/sparse/bipartite/directed/expander graphs, odd vs even vertex counts, different update orders, exact 2-step/4-step/8-step invariants!).
   - Does EVERY vertex REALLY lock onto `++-++---` for EVERY tie-free weight matrix, or is there an adversarial weighted graph counterexample? If it's TRUE for all tie-free graphs, PROVE IT in clean elementary algebra (likely an exact 8-step sign/weight recurrence or Lyapunov/parity mechanism)!

2. **Miracle W2C-2 (Discontinuous Mixed-Orientation Map $x_{t+1} = \operatorname{sgn}(x_t)\sum_{j=0}^{d-1}(-1)^j x_{t-j}$):**
   - THIS IS THE BIGGEST POTENTIAL JEWEL OR TRAP! At $d=3$: $x_{t+1} = \operatorname{sgn}(x_t)(x_t - x_{t-1} + x_{t-2})$.
   - Test with **EXACT symbolic/rational/quadratic-field arithmetic** (NOT floats!):
     - Compute the exact piecewise-linear projective cone partition on $\mathbb{R}^3 \setminus \{0\}$ (the $2^k$ sign itineraries of $A_+ = \begin{pmatrix}1&-1&1\\1&0&0\\0&1&0\end{pmatrix}$ and $A_- = \begin{pmatrix}-1&1&-1\\1&0&0\\0&1&0\end{pmatrix}$)!
     - Does $M_w = I_3$ ACTUALLY hold on ALL of $\mathbb{R}^3$ (finite projective tiling with exact periods `{4, 36, 44, 52}` — check the exact sector boundaries and zero-crossing measure-zero exceptional set!), OR is there a hidden non-periodic / irrational / higher-period sector that random sampling missed?!
     - Check $d=5$ and $d=7$ EXACTLY too! Does EVERY odd $d$ really satisfy `T=0`, `(d+1)|P`, `M_w = I_d`?! Or does odd $d \ge 5$ break on an adversarial cone?! If $d=3$ (or all odd $d$) is a TRUE exact finite projective Coxeter/piecewise-isometry tiling despite hyperbolic $A_-$, **PROVE IT ANALYTICALLY** (explicit matrices $M_w = I_3$ for all 4 itinerary classes + complete sector cover of $\mathbb{R}^3 \setminus \{0\}$)!

3. **Miracle W2C-3 ($x_{t+1} = x_t - \operatorname{med}(x_t, x_{t-1}, x_{t-2}) + \operatorname{sgn}(x_t - x_{t-k})$):**
   - Test with exact rational / quadratic-irrational initial states! Why are irrational fractional parts annihilated? (Notice $x_t - \operatorname{med}(x_t, x_{t-1}, x_{t-2})$ equals $0$ whenever $x_t$ IS the median! That instantly erases the fractional part of $x_t$ and replaces it with $\pm 1$!). Check whether EVERY initial state in $\mathbb{R}^3$ really collapses to $\mathbb{Z}^3$ (or whether tie-cases / irrational plateaus escape) and prove the exact global attractor cycles!

## Deliverables
1. `verify_w2c_guillotine.py`: Pure Python stdlib (exact `int`/`Fraction`, ZERO floats, ZERO bare `assert`s, R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`).
2. `ASTRA_GUILLOTINE_W2C.md` (<=120 lines): Per-miracle verdict (`SURVIVED_SHIP_MATH0`, `SURVIVED_REFINED`, or `FALSIFIED_COUNTEREXAMPLE`), exact proofs or counterexamples, honest novelty (`N0`/`N1`/`N2`), and R4 receipt with SHA-256!
