Pure-Math / Discrete Coding Theory Exact-$\mathbb{Q}$ Discovery Probe (`H4`-clean, NO ML/RL): **`P673` (`QEDist` Satisfied-Check Coupling) × `Foundation-0/gfq-codes` — Compact Exact-$\mathbb{Q}$ Farkas Exclusion Certificates & Field-Independent $\mathbb{F}_q$ Lift**!

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/`.

SCOPE & MEMORY DISCIPLINE: Pure Python stdlib (`int`, `fractions.Fraction`, `math` ONLY — ZERO floats, ZERO bare `assert`s, ZERO `lake build` in this probe!). Finish cleanly within 360s.

MATHEMATICAL HYPOTHESIS TO TEST & PROVE/FALSIFY HONESTLY (Laws 2, 3, 5):
1. **Field-Independent Satisfied-Check Coupling Theorem (Exact Algebra):**
   - For ANY linear parity-check matrix $H \in \mathbb{F}_q^{m \times n}$ over ANY field $\mathbb{F}_q$ ($q = 2, 3, 5, 7, \dots$), let $e \in \mathbb{F}_q^n$ have binary support indicator $x_j = \mathbb{1}[e_j \neq 0] \in \{0, 1\}$.
   - If check $c$ is **satisfied** ($(He)_c = 0 \in \mathbb{F}_q$), then $e$ CANNOT be supported on a single coordinate $d \in N(c) := \{j : H_{cj} \neq 0\}$ (because $H_{cd} e_d \neq 0$ in a field!). Therefore, **independent of $q$**:
     $$x_d \le \sum_{a \in N(c)\setminus\{d\}} x_a \qquad \forall d \in N(c).$$
   - Conversely, if check $c$ is **unsatisfied** ($(He)_c \neq 0$), then $\sum_{a \in N(c)} x_a \ge 1$.
   - **Check the 2-way sharp obstruction (`Law 2/3`):** Over $\mathbb{F}_2$, the stronger odd-parity / even-parity inequalities (e.g. for a weight-3 check, $x_1 + x_2 + x_3 \le 2$ holds over $\mathbb{F}_2$ because $1+1+1 = 1 \neq 0 \pmod 2$!) **FAIL over $\mathbb{F}_q$ for $q \ge 3$** (e.g. $1 + 1 + 1 \equiv 0 \pmod 3$, or $1 + 1 + (q-2) \equiv 0 \pmod q$ has weight 3!). Construct explicit minimal counterexamples over $\mathbb{F}_3$ and $\mathbb{F}_5$ showing EXACTLY which $\mathbb{F}_2$ parity cuts survive to all $\mathbb{F}_q$ (the satisfied-check no-weight-1 inequalities $x_d \le \sum_{a \neq d} x_a$) and which binary cuts break at $q \ge 3$!

2. **Exact-$\mathbb{Q}$ Branch-and-Bound + Farkas Dual Distance Certification Benchmark (`QEDist` Ablation):**
   - Construct concrete, explicitly verified CSS stabilizer codes over BOTH $\mathbb{F}_2$ AND $\mathbb{F}_3 / \mathbb{F}_5$:
     - Binary ($\mathbb{F}_2$): Steane `[[7,1,3]]_2`, Shor `[[9,1,3]]_2`, Reed–Muller `[[15,1,3]]_2`, Toric `[[18,2,3]]_2` ($3\times 3$ torus), Toric `[[32,2,4]]_2` ($4\times 4$ torus), and a small generalized bicycle / lifted-product code (e.g., `[[18,4,3]]` or `[[24,4,4]]` or `[[30,4,4]]` — verify exact CSS commutation $H_X H_Z^\top = 0$ and exact logical operators $L_X, L_Z$ from first principles!).
     - Non-binary ($\mathbb{F}_3$ and $\mathbb{F}_5$): Construct explicit verified ternary/quinary CSS codes (e.g., ternary Toric `[[18,2,3]]_3` with signed $\pm 1$ boundary operators $H_X H_Z^\top \equiv 0 \pmod 3$, ternary `[[8,2,3]]_3` or `[[9,1,3]]_3` Shor/surface code, quinary Toric `[[18,2,3]]_5`, plus a ternary/quinary hypergraph-product CSS code of $n \le 25$!) verifying exact $H_X H_Z^\top \equiv 0 \pmod q$!
   - Implement an exact-$\mathbb{Q}$ simplex / LP solver (pure `Fraction`, ZERO floats!) and compare on the minimum-weight nontrivial logical $Z$-operator problem (`H_X e = 0`, `L_X e != 0` modulo $H_Z$ — or fixed starting coordinate $x_{j_0} = 1$ as in `QEDist` Sec. 3.3!):
     - **(A) Unsatisfied-check-only LP lower bound** (`L_unsat`, exact `Fraction`)
     - **(B) Satisfied-check-coupled LP lower bound** (`L_sat`, adding $x_d - \sum_{a \in N(c)\setminus\{d\}} x_a \le 0$ for every satisfied check $c$)
     - **(C) Binary-only no-weight-3 / parity cuts** (`L_bin`, ONLY valid over $\mathbb{F}_2$, explicitly demonstrating where it invalidates a real $\mathbb{F}_3$ logical word!)
     - **(D) Exact Farkas LP-dual certificate** `y >= 0` (`Fraction` vector!) certifying `c^T x >= L_sat` in ONE exact dot-product check (`A^T y <= c`, `b^T y = L_sat`) WITHOUT replaying the solver!
     - **(E) Exact branch-and-bound node count ablation** (`nodes_no_lb` vs `nodes_unsat_lb` vs `nodes_sat_lb`) on concrete binary AND $\mathbb{F}_3/\mathbb{F}_5$ codes — measuring the exact speedup / pruning factor of satisfied-check coupling over $\mathbb{F}_2$ AND over $\mathbb{F}_3, \mathbb{F}_5$, PLUS emitting a **compact exact-$\mathbb{Q}$ branch-and-bound Farkas exclusion tree certificate** (each leaf carries its exact Farkas dual `y >= 0` proving subtree weight $\ge d$, verifiable independently in pure exact $\mathbb{Q}$ in $O(\text{leaves} \cdot nm)$ time with ZERO search!).

3. **5-Lens Neighbor Excavation (`U-1..U-5`):**
   - Check the **LP integrality gap** $d_{\text{exact}} / L_{\text{sat}}$ at the root node (before branching) vs after fixing 1 or 2 qubits (`QEDist` starting-point orbit reduction!), and test whether on toric codes (`L × L`) the root satisfied-check LP matches exact distance $L$ or has a strict fractional half-integral cycle gap (e.g. $x_j = 1/2$)!
   - Test `QEDist` Sec. 3.6 **Lifted-Product / Hypergraph-Product kernel reduction** ($K \setminus S_\cap$) on a concrete $\mathbb{F}_2$ and $\mathbb{F}_3$ hypergraph-product code!

4. **Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/`:**
   - `verify_p673_qedist_gfq.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s), emitting `P673_QEDIST_GFQ_CERT.json` with `all_checks_passed: true`.
   - Run `3× -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verifying bit-identical SHA-256 and `all_checks_passed: true`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_p673_qedist_gfq.py`, `P673_QEDIST_GFQ_CERT.json`, and `FINDINGS.md` (ALL MUST PASS).
   - Write compact `FINDINGS.md` (`<=30` lines) + concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_receipt.txt`.
