You are conducting a **blinded independent adversarial mathematical audit and literature priority check** on two candidate mathematical results staged in an isolated read-only snapshot at:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/lpi290_strike12_audit/`

Do NOT inspect any files outside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/lpi290_strike12_audit/` and your own output directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c5_blinded_audit/`.

### Snapshot Contents (Read-Only)
1. `CLAIMS_UNDER_AUDIT.md` — containing two self-contained mathematical claims:
   - **Claim 1 (Uniform Odd-Girth Bipartite Deletion):** If a finite simple graph $G$ on $N$ vertices has odd girth at least $2k+1$, then $D_2(G) \le 2N^2/k^2$ (proved in 5 steps via maximizing-weight stationarity, parity ball-switching, the ball inequality $F W_i \le e_i/2$, and quadratic induction $W_i \ge (F/2)i^2$).
   - **Claim 2 (Weighted Rank-3 Spectral Turán Counterexample):** Exact reformulation $\sup_{A \ge 0,\ \text{supp}(A) \subseteq G} \frac{\sum_{i \le \ell} (\lambda_i^+(A))^2}{\|A\|_F^2} = \sup_{x_1,\dots,x_n \in \mathbb{R}^\ell} \frac{\sum_{i \sim j} \langle x_i, x_j \rangle_+^2}{\sum_{i,j} \langle x_i, x_j \rangle^2}$, plus an explicit 11-vertex $K_4$-free integer vector witness achieving $466042/696303 > 2/3$ at $\ell = \omega = 3$.
2. `p1_ball_switching.py` — supporting script for Claim 1.
3. `v5_exact_witness.py` — supporting script for Claim 2.

### Audit Mandate (Adversarial, Zero-Shared-Code, Full Priority Check)
1. **Claim 1 — Line-by-Line Mathematical Proof Audit:**
   - Reconstruct EVERY single step of the proof of $D_2(G) \le 2N^2/k^2$ independently and attack every possible loophole:
     - Does the maximizing-weight stationarity lemma ("some mixture of cheapest cuts gives every supported vertex expected same-side degree $2F$") hold rigorously for EVERY finite simple graph $G$ with $F > 0$? (Check: minimax / Sion / convex hull of subgradients of the piecewise-linear concave/min function $F(x) = \min_{C} x^\top A_C x$! Is $F(x)$ even concave? NO — $x^\top A_C x$ is indefinite quadratic! Check KKT / directional derivative / Clarke subdifferential carefully!! Could there be a local-vs-global subtlety, factor-of-2 error, or boundary vertex with $x_v = 0$?)
     - Check step 1 (odd closed walk of length $\le 2k-1$ inside sphere $j \le k-1$): verify rigorously that an edge inside sphere $j$ creates an odd *cycle* (not just an odd closed walk!) of length $\le 2j+1 \le 2k-1$!
     - Check step 2 & 3 (parity recolouring of ball $B_i$, counting boundary edges vs interior edges, factor of $1/2$ vs $2$ when summing same-side degrees $\sum_{v \in B_i} x_v \deg_C^{\text{same}}(v) = 2 E_{\text{in}}(C) + E_{\text{bdry}}(C)$).
     - Check step 4 & 5: base cases $i = 0$ and $i = 1$ (including disconnected graphs, isolated vertices, radius $< k$, $k = 1$, $k = 2$), and check whether $s_1 \ge 2F$ actually requires $s_0 > 0$ and whether $W_0 = s_0 \ge 0$ vs $c^2 \cdot 0^2$ and $W_1 = s_0 + s_1 \ge 2F = 4 c^2 \ge c^2$ is airtight!
     - Check the final step: uniform weights $x_v = 1/N$ give $D_2(G)/N^2 \le F$ (Wait: check factor of 2 in $F$!! Is $F = \sum_{\{u,v\} \in E_{\text{same}}} x_u x_v$ or $\sum_{(u,v) \text{ ordered}} x_u x_v$?! CHECK THIS FACTOR OF 2 WITH EXTREME CARE!! If $F = \sum_{\{u,v\} \text{ unordered}} x_u x_v$, then $e_0 = s_0 s_1$ counts unordered edges, while $\sum_{v} x_v \frac{\partial F}{\partial x_v} = 2F$, and for uniform weights $x_v = 1/N$, $\sum_{\{u,v\} \in E_{\text{same}}} x_u x_v = e_{\text{same}}/N^2$ — VERIFY EVERY FACTOR OF 2 IN BOTH THE STATIONARITY EQUATION AND THE BALL INEQUALITY!!).
   - Write a **zero-shared-code exact verifier** (`./independent_audit_claims12.py`) testing the ball inequality and $D_2(G) \le 2N^2/k^2$ directly on general, **non-vertex-transitive**, disconnected, unbalanced-weight, and adversarial graphs (including explicit KKT mixture computation for non-transitive graphs!).
   - **Literature Priority Check:** Carefully check known literature on making graphs of high odd girth bipartite: Erdős–Faudree–Pach–Spencer (1988), Komlós (1997), Győri–Kostochka–Łuczak, Sudakov (2007), Fox–Sudakov, Korándi–Roberts–Scott, Beke–Janzer, Balogh–Clemen–Lidický (2021). Assign an honest novelty tag (`N0` already known / `N1` known order with cleaner/explicit constant / `N2` genuinely new result).

2. **Claim 2 — Line-by-Line Proof Audit & Zero-Shared-Code Exact Spectral Check:**
   - Independently prove or refute the exact reformulation $\sup_{A \ge 0, \text{supp}(A) \subseteq G} \frac{\sum_{i \le \ell} (\lambda_i^+(A))^2}{\|A\|_F^2} = \sup_{x_1,\dots,x_n \in \mathbb{R}^\ell} \frac{\sum_{i \sim j} \langle x_i, x_j \rangle_+^2}{\sum_{i,j} \langle x_i, x_j \rangle^2}$ (checking diagonal terms $i=j$, $A_{ii} = 0$, rank $\le \ell$, and equality attainment!).
   - In `./independent_audit_claims12.py` (ZERO shared code with `v5_exact_witness.py`!), build the exact 11-vertex graph $G$ and integer vectors $X$ from `CLAIMS_UNDER_AUDIT.md`:
     1. Exhaustively check all $\binom{11}{4} = 330$ 4-tuples to certify $K_4$-freeness ($\omega(G) \le 3$, and verify $\omega(G) = 3$).
     2. Construct the exact integer symmetric zero-diagonal matrix $A_{ij} = \max(0, \langle x_i, x_j \rangle)$ for $i \sim j$ (and $0$ otherwise), AND compute the exact Gram matrix $G_X = X X^\top$.
     3. Verify **EXACTLY over $\mathbb{Q}$ (`Fraction`)**: $\frac{\langle A, G_X \rangle^2}{\|A\|_F^2 \|G_X\|_F^2} = \frac{466042}{696303} > \frac{2}{3}$ (or exact ratio — CHECK BOTH $\frac{\sum_{i \sim j} \langle x_i, x_j \rangle_+^2}{\sum_{i,j} \langle x_i, x_j \rangle^2}$ AND the ACTUAL top-3 positive eigenvalues $\lambda_1^2 + \lambda_2^2 + \lambda_3^2$ of $A$ divided by $\|A\|_F^2$ via high-precision / characteristic polynomial Sturm-chain / SymPy verification, confirming the actual matrix $A$ satisfies $\frac{\lambda_1(A)^2 + \lambda_2(A)^2 + \lambda_3(A)^2}{\|A\|_F^2} \ge \frac{466042}{696303} > \frac{2}{3}$!!).
     4. Check tamper rejection (e.g. adding one edge creating a $K_4$, or perturbing entries).
   - Check literature priority on weighted vs unweighted Elphick–Linz–Wocjan (2021, arXiv:2101.05229) and Bollobás–Nikiforov (2007) extensions, and assign an honest `N0`/`N1`/`N2` tag.

3. **Run `./independent_audit_claims12.py` in 3-mode R4** (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-identical stdout SHA-256, zero `__pycache__`).

### Deliverables (write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c5_blinded_audit/`)
1. `AUDIT_REPORT_CLAIMS12.md`: Full adversarial line-by-line audit of Claim 1 & Claim 2, explicit `VERDICT: PASS | PARTIAL | FAIL` for EACH claim, exact factor-of-2 & KKT verification, exact spectral verification of $A$, and honest `N0/N1/N2` literature tags.
2. `independent_audit_claims12.py` (3-mode R4 verified).
3. `RECEIPT_C5_AUDIT.md` (`<=18 lines`: verdicts for Claim 1 & Claim 2, any bugs/gaps found, exact $\lambda_1^2+\lambda_2^2+\lambda_3^2 / \|A\|_F^2$, novelty tags, SHA-256s, 3-mode R4 hash).
