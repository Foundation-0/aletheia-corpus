# Strike 1: Infinite m-Adic Minkowski / Lonely-Runner Peaks & Odd-Prime Period Resolution (Pure-Init Lean 4.36.0)

Build and stage a self-contained, 100% Pure-`Init` Lean 4.36.0 PR for `Foundation-0/math0` formalizing the exact discoveries triggered by `Foundation-0/math0` PR #270 (`R1` and `R3` / `check_003`) and extending `Foundation-0/math0#251` and `#231`.

## Reference Artifact on Disk
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/verify_our_leads.py` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/SUMMARY.md` first for exact definitions and verified witnesses.

## Exact Mathematical Theorems to Formalize (Pure-`Init` Lean 4.36.0, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`)
1. **Part A — Infinite $m$-Adic Minkowski Peak & Discrete Lonely-Runner Family (extends `#251` & PR #270 `R1`):**
   - Formalize the modular $\ell_\infty$ distance $\|x \bmod n\|_\infty = \min(x \bmod n, n - (x \bmod n))$ on $\mathbb{Z}/n\mathbb{Z}$, the $q$-weighted Davenport constant $D_q(C_n^R)$ (or exact dual lattice-distance functional $\mu(n,R,k) = \max_A \lambda_\infty(L(A))$ and K-method dual $\mu_{\text{prim}}(n, R, R+1) = \max_{c\text{ prim}} \min_{1\le j<n} \|jc \bmod n\|_\infty$), AND prove the exact equivalence / duality bridge!
   - **Universal Divisor Ceiling:** If $d \mid n$ with $d \ge 2$, then for every primitive vector $c \in (\mathbb{Z}/n\mathbb{Z})^{R+1}$, $\min_{1\le j<n} \|jc \bmod n\|_\infty \le \lfloor d/2 \rfloor \cdot (n/d)$ (take $j = n/d$).
   - **Infinite $m$-Adic Minkowski Equality ($\forall m \ge 2, R \ge 1$):** Set $q = m^R$, $n = m^{R+1}$, and $c = (1, m, m^2, \dots, m^R)$. Prove that:
     - $c$ is primitive and $\min_{1 \le j < m^{R+1}} \|j c \bmod m^{R+1}\|_\infty = m^R$ (exact Minkowski equality $q^{R+1} = n^R$, proving $\mu(m^{R+1}, R, R+1) \ge m^R$ and matching the divisor ceiling for $d = 2$ when $m=2$, plus exact upper bound $\le m^R$ via pigeonhole on $[0, m)^R$ / base-$m$ expansion!).
     - Deduce the exact Davenport jump: $D_{m^R}(C_{m^{R+1}-1}^R) = R+1$ and $D_{m^R}(C_{m^{R+1}}^R) = R+2$ for ALL $m \ge 2, R \ge 1$!
   - **Infinite Isolated Dyadic Peak Family ($\forall R \ge 2$):** Using the divisor ceiling + odd-modulus pigeonhole ($R+1 < 2^R$ for $R \ge 3$, and $3 \mid 9$ for $R=2$), prove for **ALL $R \ge 2$**:
     $$(D_{2^R}(C_{2^{R+1}-1}^R),\; D_{2^R}(C_{2^{R+1}}^R),\; D_{2^R}(C_{2^{R+1}+1}^R)) = (R+1,\; R+2,\; R+1),$$
     strictly distinct from `#251`'s $q = 2^{R-1}$ ($R \ge 3$) family and unifying PR #270's rank-2 $n=8$ observation into an all-rank theorem!
   - **Brand-New Ternary Rank-2 Isolated Peak ($n = 27 = 3^3, q = 9$):** Prove $\mu(26, 2, 3) = 8$, $\mu(27, 2, 3) = 9$, $\mu(28, 2, 3) = 8$, hence $(D_9(C_{26}^2), D_9(C_{27}^2), D_9(C_{28}^2)) = (3, 4, 3)$ (strictly beyond $n \le 20$!).

2. **Part B — Exact Odd-Prime $p$-Adic Polynomial Period Law (resolves PR #270 `check_003`):**
   - For any odd prime $p$, $a_0 \in \mathbb{Z}$ with $p \nmid a_0$, $c \in \mathbb{Z}$ (ARBITRARY — even $p \mid c$!), and $F(x) = x + p(a_0 + c(x - x^p) + p P(x))$ (where $P \in \mathbb{Z}[x]$):
   - Prove via Fermat's Little Theorem that $x - x^p \equiv 0 \pmod p$ for all $x \in \mathbb{Z}$, hence $F(x) \equiv x + p a_0 \pmod{p^2}$ and $(F(x+p^k) - F(x))/p^k \equiv 1 \pmod p$ for ALL $c \in \mathbb{Z}$, proving full $p^{k-1}$ cycle period on every coset mod $p^k$ regardless of whether $p \mid c$! Clarify cleanly why $p \nmid c$ only governs Vandermonde determinant sharpness, not cycle period.

## Verification & Staging Standards
1. Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`), 0 `sorry`/custom `axiom`/`native_decide`, `CheckAxioms.lean` showing axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`, `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` PASS on every module!
2. Independent zero-shared-code exact integer Python verifier (`verify.py`, 0 `float`, 0 bare `assert` — raise `ValueError`) testing all formulas across dozens of `(m, R)`, all rank-2 $n \le 36$, ternary peak at $n=27$, odd-prime $p$-adic orbits (both $p \nmid c$ and $p \mid c$), and negative controls; verify `3× R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout).
3. Stage cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_minkowski_peaks` (shallow clone of `https://github.com/Foundation-0/math0.git`, branch `feat/m-adic-minkowski-peaks-and-padic-period-law`, path `studies/m-adic-minkowski-peaks-and-padic-period-law/`).
4. Author & Committer strictly `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (NO `Co-Authored-By`, NO `.olean`/caches, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `[REDACTED_SECRET:unix_home_path]`). Commit locally ONLY — DO NOT `git push` or `gh pr create`!
5. Write:
   - Clean PR body at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi179_strikes/opus_4_minkowski_peaks/PR_BODY.md`
   - Compact `<=15L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi179_strikes/opus_4_minkowski_peaks/RECEIPT.md`
