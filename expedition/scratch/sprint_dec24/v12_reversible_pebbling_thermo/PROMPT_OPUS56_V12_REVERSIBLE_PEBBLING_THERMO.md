Conduct a rigorous pure-mathematics, combinatorics, statistical-physics, and formal-verification study of **the exact space-time-dissipation Pareto wall of reversible and fault-tolerant physical computation** — unifying Bennett reversible DAG pebbling, finite-time adiabatic switching drag, and the irreducible thermodynamic floor of error-correction syndrome erasure.

## Core Scientific Questions & Exact Theorems to Prove
Physical computation faces two opposing folklore claims: (a) "every logical gate costs at least $k_B T \ln 2$," and (b) "reversible adiabatic switching makes computation arbitrarily close to zero energy." Both are incomplete. Formalize the exact mathematical theorems and obstructions separating when dissipation can vanish from when a strict positive floor is mathematically unavoidable:

### 1. Exact Reversible vs Irreversible DAG Pebbling Space-Time Walls (Pure Graph Combinatorics)
- Formalize both the **black (irreversible) pebbling game** and **Bennett's reversible pebbling game** on finite directed acyclic graphs (specifically paths $P_n$, binary trees, and general DAGs) in `Init`-only Lean 4 and exact integer Python verification:
  - Prove exact **irreversible path pebbling sufficiency**: every path $P_n$ ($n \ge 1$) is irreversibly pebbleable with **2 pebbles** in $n$ steps (strictly constant space $O(1)$).
  - Prove exact **Bennett recursive reversible pebbling upper bound**: a path of length $2^k - 1$ (and exact general Fibonacci/binomial recurrence $L(s, t)$ for max pebbleable path length with $s$ pebbles and $t$ steps!) is reversibly pebbleable with $k + 1$ pebbles, with exact step-count recurrence $T(k) = 3^k$ (or exact minimal move count $2 \cdot 3^{k-1} - 1$ / $3^k - 1$ depending on clean uncomputation convention — prove exact formula for your precise rules!).
  - Prove exact **reversible pebbling lower bound (obstruction)**: prove formally in Lean 4 that with $s$ pebbles, NO valid reversible pebbling strategy can reach a path node beyond the exact sharp threshold (e.g., 1 pebble reaches at most node 1; 2 pebbles reach at most node 2; 3 pebbles reach at most node 4 — i.e., **the exact Knill / Li-Vitanyi / Chan reversible path ceiling $2^{s-1}$** or exact bound under your formally defined reversible pebbling transition relation! Prove sharpness by exhibiting the exact witness strategy attaining the bound AND proving by induction/potential argument that no strategy exceeds it!).
  - Prove the **exact Bennett space-time trade-off obstruction**: reducing reversible pebble space strictly forces super-linear recomputation steps (exact rational/integer lower bound on step overhead vs space budget).

### 2. Finite-Time Adiabatic Landauer Escape & Optimal Action-Dissipation Trade-Off (Classical Non-Equilibrium Thermodynamics)
- Formalize an exact discrete/piecewise-linear finite-time charging/switching model (capacitive RC adiabatic ramp and discrete-step quasi-static N-step charging of a capacitor $C$ from $0$ to $V$):
  - **Exact N-Step Adiabatic Escape Theorem:** Charging a capacitor in $N$ equal voltage steps $V/N$ dissipates exactly $E_N = \frac{1}{2N} C V^2$ (exact rational algebraic identity!), proving that step-wise adiabatic charging reduces energy per switch by a factor of $1/N$ relative to abrupt switching $\frac{1}{2} C V^2$ — AND prove via exact Cauchy-Schwarz over $\mathbb{Q}$ that **equal steps uniquely minimize total dissipation** among ALL $N$-step voltage schedules $0 = v_0 \le v_1 \le \dots \le v_N = V$:
    $$\sum_{i=1}^N \frac{1}{2} C (v_i - v_{i-1})^2 \ge \frac{1}{2N} C V^2,$$
    with equality iff every step equals $V/N$!
  - **Continuous / Finite-Time Action-Dissipation Floor:** For finite switching duration $\tau$ with resistance $R$ and fixed charge transfer $Q = CV$, prove the exact algebraic Cauchy-Schwarz thermodynamic-length lower bound $E_{\text{drag}}(\tau) \cdot \tau \ge R Q^2$ (attained uniquely by constant current $I(t) = Q/\tau$).
  - **Combined Reversible-Pebbling + Adiabatic-Ramp Pareto Bound:** Because reversible pebbling of a path of length $L$ with space $s$ multiplies total gate transitions by recomputation factor $M(L, s) \ge 1$, prove the exact combined energy-time-space identity: reducing logical erasures to zero STILL pays adiabatic drag proportional to $M(L, s)^2 / \tau_{\text{wall}}$ at fixed wall-clock latency $\tau_{\text{wall}}$!

### 3. Irreducible Fault-Tolerance / Syndrome-Erasure Floor & Unique Optimal Switching Speed (Coding Theory + Thermodynamics)
- Formalize a clean exact-rational model of noisy physical reversible computation with finite ambient thermal bit-flip rate $\lambda_{\text{err}} > 0$ per unit time and error-correcting syndrome extraction:
  - **Thermodynamic Syndrome-Erasure Floor (No-Free-Lunch Obstruction):** Under noisy operation over switching duration $\tau$, error accumulation scales with exposure time $\tau$ (linearized exact rate $p(\tau) = \lambda_{\text{err}} \tau$ or exact binary-entropy rational lower bound $h_{\text{rat}}(p) \ge 4 p (1-p)$ or exact linear floor $c_H p$ on $[0, 1/2]$). Restoring logical reliability requires irreversibly resetting syndrome ancillas (or consuming fresh zero-entropy ancillas of bounded supply), incurring a strictly positive Landauer reset cost $E_{\text{syn}}(\tau) \ge \alpha \tau$ (for $\alpha > 0$) proportional to exposure time $\tau$!
  - **Exact Dual-Wall Optimization Theorem (AM-GM / Rational Certificate):** Total energy per protected logical operation obeys the exact two-term trade-off:
    $$E_{\text{tot}}(\tau) \ge \frac{A}{\tau} + B \tau \ge 2 \sqrt{A B}$$
    (stated cleanly in exact rational squared form $(E_{\text{tot}}(\tau))^2 \ge 4 A B$ and exact positive-slack form $\tau (E_{\text{tot}}(\tau) - E^*) = (\sqrt{B} \tau - \sqrt{A})^2$ or rationalized $E_{\text{tot}}(\tau) - E(\tau_0) = \frac{B}{\tau}(\tau - \tau_0)^2$ when $A = B \tau_0^2$ over $\mathbb{Q}$!), proving:
    1. **Noise-Free Escape ($B = 0$):** As $\tau \to \infty$, $E_{\text{tot}}(\tau) \to 0$ (arbitrarily small dissipation per operation, bounded only by the reversible pebbling space-time cost!).
    2. **Noisy Irreducible Floor ($A > 0, B > 0$):** NO switching speed $\tau > 0$ can push energy per fault-tolerant gate below $2\sqrt{AB}$, and the unique optimal switching duration $\tau^* = \sqrt{A/B}$ balances adiabatic switching drag EXACTLY equal to syndrome-erasure cost ($A/\tau^* = B \tau^*$)!
    3. **Exact Ancilla-Budget Conservation Obstruction:** If a system claims "zero syndrome erasure" by deferring entropy into fresh ancilla bits without resetting them, prove the exact finite-memory exhaustion bound: an ancilla bank of $K$ bits can defer erasure for at most $\lfloor K / s_{\text{syn}} \rfloor$ cycles before hitting hard memory saturation (no perpetual zero-erasure deferral!).
  - **Exact Algebraic Connection to the Unified Margin Certificate Form:** Show explicitly (without referencing internal project IDs!) that both the Cauchy-Schwarz equal-step slack and the AM-GM optimal-speed slack take the exact sum-of-nonnegative-products certificate form `scale * (cost - floor) = sum(price * slack)`!

### 4. Exact Rational Certificate Checker (`reversible_thermo_checker.py`) + Adversarial Tamper Suite
- Build a zero-dependency stdlib Python (`fractions.Fraction`, `int`, ZERO floating point in proofs/certificates, ZERO bare `assert` statements!) verifier and certificate checker covering:
  - Explicit step-by-step verification of reversible & irreversible DAG pebbling schedules (rejecting illegal moves: placing without predecessors pebbled, unpebbling without predecessors pebbled, exceeding pebble budget, leaving garbage pebbles on non-output nodes, failing to pebble output!).
  - Exact rational verification of $N$-step adiabatic charging schedules, Cauchy-Schwarz optimality, noisy dual-wall energy floors, unique optimal switching duration, and ancilla-bank exhaustion bounds.
  - At least 20 genuine certificates (all accepted) AND at least 24 adversarial tampered certificates (all rejected with exact predicted obstruction tags!).
  - Exact Lean 4 formal soundness theorems for the core pebbling & rational energy-floor checkers!

## Strict Technical & Verification Requirements
- **Deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v12_reversible_pebbling_thermo/deliverable/`
- **Lean 4 (`Init`-ONLY — ZERO Mathlib!):**
  - Place Lean project in `deliverable/lean/` using the exact installed Lean toolchain (`leanprover/lean4:v4.37.1` — check `lean --version` first; match `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/lean/lean-toolchain` and `lakefile.lean`).
  - Import **ONLY `Init`** (ZERO Mathlib so builds and `leanchecker --fresh` finish in seconds!).
  - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
  - Include `lean/check.sh` running `lake build`, `lake env leanchecker --fresh <Module>`, AND explicit `#print axioms` covering EVERY single named theorem (only `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms). Save output to `deliverable/lean_replay.txt`.
  - **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!
- **Exact Python Verification (3-Mode Parity):**
  - `deliverable/reversible_thermo_checker.py` and `deliverable/verify_reversible_thermo.py` using stdlib exact `int` / `fractions.Fraction` only (ZERO bare `assert`!).
  - Verify all 3 modes exit 0 with empty stderr and byte-identical stdout:
    1. `python3 -I -B verify_reversible_thermo.py`
    2. `python3 -I -O -B verify_reversible_thermo.py`
    3. `python3 -I -B -W error verify_reversible_thermo.py`
  - Save byte-reproducible `deliverable/receipt.json`.
- **Honest Novelty, Boundaries, & External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md`, `FINDINGS.md`, and `REVERSIBLE_PEBBLING_THERMO_REPORT.md` inside `deliverable/`.
  - Honest `N0`/`N1` accounting (N0: Landauer 1961, Bennett 1973/1989 reversible pebbling, Knill/Li-Vitanyi/Chan exact path bounds, adiabatic RC charging; N1: unified `Init`-only machine-checked Lean 4 formalization coupling exact reversible pebbling bounds, Cauchy-Schwarz adiabatic optimality, and noisy syndrome-erasure dual-wall floors into one tamper-tested exact rational certificate interface; no N2 claim). State explicitly what physical assumptions (ideal RC drag, linearized error-entropy bound, isothermal bath) are assumed rather than derived from quantum many-body dynamics!
  - Strict hygiene: ZERO internal IDs (`V6`, `V11`, `V12`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names in ANY file inside `deliverable/`.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/REVERSIBLE_PEBBLING_THERMO_REPORT.md --dupes --strict` until `0` failures and `0` warnings!
- **Final Seal:**
  - Clean out all `.lake/`, `__pycache__/`, `.pyc`, and temp files from `deliverable/`.
  - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`) and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes `100% OK`.
  - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) with exact theorem counts, Lean line anchors, witness numbers, honest boundaries, and verification receipts.
