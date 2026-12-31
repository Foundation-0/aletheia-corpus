# Frontier Attack on the Binary Witt Carry Interval [15, 28] and Ternary (p=3) Carry Threshold

## Authoritative Prior Results (Read In Full First!)
1. Just-proved `[15, 28]` lower bound + `4×4×4` all-length zero-carry theorem:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus113_witt_carry_binary_frontier/OPUS113_WITT_CARRY_FRONTIER_REPORT.md`
2. Reference exact verifier (`130,899` pair-space cover + `6,649` 4-cube detector flags + length-28 Fano witness):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus113_witt_carry_binary_frontier/verify_witt_carry_frontier_opus113.py`

## Mission (Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra118_witt_carry_15_28_attack/`)
The binary Witt carry minimum-length frontier was just narrowed from `[13, 28]` to `[15, 28]`, and `4×4×4` was proved to have zero carry at EVERY length, leaving ONLY `4×5×5` and `5×5×5` at length `15`!
Push BOTH ends of `[15, 28]` AND test odd-prime `p = 3` cleanly using 100% exact integer / $\mathbb{F}_2$ / $\mathbb{F}_3$ arithmetic:

### Three Coordinated Attack Vectors
1. **Attack 1 — Lower Bound at Length 15 (`4×5×5` and `5×5×5`):**
   - Look closely at `4×5×5` at length `15`: since any `4×4×4` cancellation has zero carry at every length, and any witness with two 4D modes requires at least `16` terms, can you exploit the hyperplane-slice / $4 \times 4 \times 4$ vanishing theorem on the single 4-dimensional mode (plus dual singular-triple / pair-space covers) to **prove that `4×5×5` has NO length-15 carry witness** (or even push the lower bound to $L_2^* \ge 16$ across ALL shapes, or prove a sharper shape theorem for `4×4×5` / `4×5×5`)?!
   - Verify every reduction step with ZERO missing symmetry orbits (check every orbit representative exhaustively in exact $\mathbb{F}_2$ linear algebra!).
2. **Attack 2 — Upper Bound Below 28 ($L < 28$ Construction Hunt!):**
   - The order-7 diagonal invariant family was excluded below 28. Break out of order-7 cyclic symmetry!
   - Search systematically for an EXPLICIT binary Witt carry witness of length $L < 28$ (in $4\times 5\times 5$, $5\times 5\times 5$, $4\times 4\times 5$, $5\times 5\times 6$, $6\times 6\times 6$, or $7\times 7\times 7$) via:
     (a) **Non-order-7 finite group actions** on $\mathbb{F}_2^a \times \mathbb{F}_2^b \times \mathbb{F}_2^c$ (e.g., $C_3, C_5, S_3, D_4, C_2^2, C_2^3, A_4, GL_2(\mathbb{F}_2), C_3 \times C_3$, or orbit unions of sizes summing to `16..27`!),
     (b) **Dual-first construction:** pick a trilinear form $\Phi$ on $\mathbb{F}_2^a \times \mathbb{F}_2^b \times \mathbb{F}_2^c$ whose singular locus $\Sigma(\Phi) = \{(x,y,z) : \nabla\Phi(x,y,z) = (0,0,0)\}$ is rich (especially alternating/skew-symmetric, Lie-bracket, quadratic-form-coupled, or small-codimension forms in $4\times 5\times 5$ and $5\times 5\times 5$!), form the $\mathbb{F}_2$-linear space of zero-sum subsets of $\Sigma(\Phi)$ with $\Phi(K_U) = 1$, and search for **minimum-weight codewords** in the odd-carry affine coset of the cancellation code $\ker(M_\Sigma)$ (using exact linear-algebraic syndrome decoding / meet-in-the-middle / randomized low-weight codeword search — e.g. Stern/Lee–Brickell style ISD over $\mathbb{F}_2$!!)!
     WAIT A SECOND — think how INSANELY POWERFUL that dual-code formulation is!! For ANY fixed $\Phi$ with $|\Sigma(\Phi)| = m$, finding a binary carry witness of length $L$ for $\Phi$ is LITERALLY finding a weight-$L$ vector $u \in \mathbb{F}_2^m$ such that $M u = 0$ (tensor cancellation mod 2) and $q_\Phi(u) = 1 \pmod 2$ (where $q_\Phi$ is an explicit quadratic/linear invariant of $u$, wait: check exact degree of $\Phi(K_U)$ in $u$ — it's quadratic in $u$! And you can also fix a small odd-carry seed or check exact weight enumerators / branch-and-bound / ISD on the linear cancellation code $\ker(M_\Sigma)$!!).
   - If you find ANY explicit witness with $L < 28$ (even $L = 26, 24, 22, 20, 18, 16, 15$!), verify it directly by computing the EXACT integer sum $\sum_{i=1}^L \tilde{x}_i \otimes \tilde{y}_i \otimes \tilde{z}_i \equiv 0 \pmod 2$ AND checking that the carry tensor $\frac{1}{2} \sum \tilde{x}_i \otimes \tilde{y}_i \otimes \tilde{z}_i \pmod 2$ lies OUTSIDE the mod-2 tangent space $\mathrm{Span}\{x_i \otimes y_i \otimes e_k, x_i \otimes e_j \otimes z_i, e_i \otimes y_i \otimes z_i\}$ (dualized directly by $\Phi$)!
3. **Attack 3 — Exact Odd-Prime Carry Threshold ($p = 3$, Ternary Witt Carry $L_3^*$):**
   - Using the prime-field carry formula from `OPUS113`, determine exact small-length lower/upper bounds for ternary ($p = 3$) non-liftable rank-1 cancellations (is $L_3^* < 28$? What is the smallest explicit $p=3$ carry witness and smallest provable lower bound?).

## Strict Exactness & Deliverables
1. **`ASTRA118_WITT_CARRY_15_28_REPORT.md`** in `$W` with full rigorous proofs, honest accounting of every search/exhaustion, exact tables, and explicit witnesses if found!
2. **`verify_witt_carry_15_28.py`** in `$W`: standalone stdlib-only 100% exact `int`/`Fraction` verifier (ZERO floats, ZERO `ast.Pow`/`pow`, ZERO bare `assert`s) reproducing EVERY new lower bound, upper-bound witness, and $p=3$ theorem across all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, empty stderr, `PYCACHE=0`).
3. **Executive Receipt (`<= 22` lines)** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA118_WITT_CARRY_15_28_RECEIPT.md` giving the exact new `[L_low, L_high]` interval for $p=2$, exact bounds for $p=3$, runtime, and 3-mode stdout SHA-256!
