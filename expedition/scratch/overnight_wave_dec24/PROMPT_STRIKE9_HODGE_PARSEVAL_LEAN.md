ALETHEIA-SCOPE: pure-lean

# Frontier Strike 9 (Opus 5.6 Pure Math & Zero-Mathlib Lean 4): N-Site Discrete Hodge-Parseval Curl Identity, D-Weighted Orthogonal Decomposition & Non-Commuting Potential-Curl Contraction

You are the Frontier Formal Mathematics Proof Architect (`claude-opus-5-6 --thinking high`, pure mathematics and zero-Mathlib Lean 4).
Earlier tonight, you proved the 3-site simplex curl and multi-kernel reversibility theorems (`Foundation-0/quotient-lp-bounds#21`, 129 Lean 4 theorems), including the exact $N=3$ identity $K^2 v = -\frac{1}{12} \omega^2 v$ on $T\Delta_3$ and the discrete step stability condition $12(2m - h m^2) \ge h w^2$.

A subsequent exact-$\mathbb{Q}$ investigation uncovered **four genuinely deeper general-$N$ theorems** extending `#21` from $N=3$ to ALL finite $N \ge 3$ and from commuting operators to **non-commuting** potential-plus-curl discrete dynamics!
- Read the exact rational formulas and counterexamples (pure finite-dimensional linear algebra & discrete Hodge theory only!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/verify_hodge_attn_exact_q.py` (inspect the exact rational formulas for the $N$-site Parseval curl identity, the $D$-weighted orthogonality, the `169/100 > 1` non-commuting blowup witness, the `81/100 < 1` joint contraction witness, and the $C_N^+$ vs $C_N^-$ equivariance obstruction!)

## Pure Mathematical Theorems to Discover, Sharpen & Prove in Zero-Mathlib Lean 4!
Prove ALL FOUR theorems for general finite $N$ (with ZERO `sorry`, ZERO `native_decide`, ZERO Mathlib, std-3 axioms ONLY: `propext`, `Classical.choice`, `Quot.sound`):

### Theorem 1 — Universal $N$-Site Discrete Hodge-Parseval Curl Identity (For ALL $N \ge 1$!)
Let $K \in \mathbb{Q}^{N \times N}$ be any skew-symmetric matrix ($K_{ij} = -K_{ji}$), let $\omega_K(i,j,k) := K_{ij} + K_{jk} + K_{ki}$ be the discrete triangle 2-cocycle (note: since $K = -K^\top$, $2\omega_K = \omega_{2K}$ — verify the exact factor of `2` vs `1` between $K_{ij}$ and $A_{ij} - A_{ji}$!), and let $P := I_N - \frac{1}{N} \mathbf{1}\mathbf{1}^\top$ be the orthogonal projector onto the simplex tangent space $T\Delta_N = \{u \in \mathbb{Q}^N : \sum_i u_i = 0\}$.
Prove the **EXACT UNIVERSAL IDENTITY** for ALL $N \ge 1$ and ALL skew-symmetric $K \in \mathbb{Q}^{N \times N}$:
$$\sum_{i=1}^N \sum_{j=1}^N \sum_{k=1}^N \big((K_{ij} - K_{ji}) + (K_{jk} - K_{kj}) + (K_{ki} - K_{ik})\big)^2 = 12 N \|P K P\|_F^2$$
(check the exact factor: if $\omega_K(i,j,k) = K_{ij} + K_{jk} + K_{ki}$ with $K_{ij} = -K_{ji}$, is the RHS $3 N \|P K P\|_F^2$, whereas with $S = A - A^\top = 2K$ it is $12 N \|P K P\|_F^2$? **Verify the exact constant carefully and prove BOTH forms!**).
- **Corollaries to Prove:**
  1. At $N = 3$, recover `#21`'s exact constant `1/12` cleanly!
  2. **Exact Hodge Kernel Characterization:** $\omega_K \equiv 0 \iff P K P = 0 \iff K_{ij} = a_i - a_j$ (discrete 1-coboundary!), with **quantitative norm equivalence**: the triangle-curl $L^2$ norm EQUALS the exact projected Frobenius norm up to $\sqrt{12 N}$ (or $\sqrt{3 N}$) with **ZERO** distortion!
  3. **Exact Orthogonal Decomposition of Skew Matrices:** Every skew matrix $K$ decomposes orthogonally in the Frobenius inner product as $K = K_{\text{cob}} + K_{\text{harm}}$ where $K_{\text{cob}} = (I - P) K + K (I - P)$ (pure 1-coboundary $a_i - a_j$, zero curl!) and $K_{\text{harm}} = P K P$ (divergence-free, exact Parseval curl energy!), with $\langle K_{\text{cob}}, K_{\text{harm}} \rangle_F = 0$ and $\|K\|_F^2 = \|K_{\text{cob}}\|_F^2 + \|K_{\text{harm}}\|_F^2$!

### Theorem 2 — $D$-Weighted Discrete Hodge Orthogonality & Exact Zero-Work Law
Let $D = \mathrm{diag}(d_1, \dots, d_N)$ with $d_i > 0$, define the weighted inner product $\langle u, v \rangle_D := \sum_i d_i u_i v_i$, and define a $D$-skew operator $K_D$ satisfying $\langle u, K_D v \rangle_D = -\langle K_D u, v \rangle_D$ (equivalently $D K_D$ is skew-symmetric!).
1. Prove the **exact zero-work identity**: $\langle u, K_D u \rangle_D = 0$ for all $u \in \mathbb{Q}^N$ (and more generally $\langle X, K_D X M \rangle_D = 0$ for any symmetric matrix $M = M^\top$!).
2. Prove the **weighted Hodge split**: every linear operator $T$ splits uniquely into $T = T_{\text{sym}, D} + T_{\text{skew}, D}$ (orthogonal in the $D$-weighted Frobenius inner product!), where $T_{\text{sym}, D}$ is $D$-self-adjoint (admits a $D$-weighted quadratic Lyapunov potential!) and $T_{\text{skew}, D}$ is $D$-skew (zero instantaneous work!).
3. Prove that a **pre-normalized mixture** $D_{\text{mix}}^{-1} \sum_r w_r B^{(r)}$ of positive symmetric kernels $B^{(r)}$ is ALWAYS $D_{\text{mix}}$-self-adjoint (`T_skew = 0`, zero Kolmogorov cycle gap!), contrasting sharply with post-normalized mixing (`#21`).

### Theorem 3 — Non-Commuting Potential-Plus-Curl Discrete Contraction Theorem (The Sharp Correction!)
Consider one discrete Euler step of a damped potential + curl operator on a finite-dimensional inner-product space (over $\mathbb{Q}$):
$$T_h := (1 - h m) I - h S_0 + h K$$
where $m > 0$ is scalar damping, $S_0$ is symmetric positive semidefinite ($0 \preceq S_0 \preceq \rho I$), and $K$ is skew-symmetric ($K^\top = -K$, $\|K\|_{\text{op}} \le \beta$)!
1. **Why Commuting Bounds Fail (Exact Non-Commuting Counterexample!):**
   Construct and prove in Lean 4 an explicit exact rational witness (matching or sharpening the `169/100 > 1` witness!) where:
   - the pure potential part $(1 - hm) I - h S_0$ is strictly contractive (norm $< 1$),
   - the pure curl part $(1 - hm) I + h K$ satisfies the commuting bound $(1 - hm)^2 + h^2 \|K\|^2 < 1$,
   - **YET** because $S_0 K \ne K S_0$, the cross-term $-h^2 (S_0 K + K^\top S_0) = h^2 (K S_0 - S_0 K)$ is SYMMETRIC and NONZERO, pushing $\|T_h v\|^2 / \|v\|^2 = 169/100 > 1$ (explosive divergence!!)!
2. **Exact Non-Commuting Contraction Theorem (Universal Algebraic Sufficient Condition!):**
   Expand $\|T_h v\|^2 = \|((1 - hm)I - h S_0) v\|^2 + h^2 \|K v\|^2 + 2 h \langle ((1-hm)I - h S_0) v, K v \rangle$, note $\langle v, K v \rangle = 0$ cancels the linear $h$-term, leaving ONLY the exact commutator/cross term $-2 h^2 \langle S_0 v, K v \rangle$!
   Prove the **EXACT SHARP ALGEBRAIC INEQUALITY** (using Cauchy-Schwarz / AM-GM over $\mathbb{Q}$, ZERO square roots needed!) giving an explicit closed-form condition on $(h, m, \rho, \beta)$ guaranteeing $\|T_h v\|^2 \le (1 - \epsilon) \|v\|^2$ for ALL $v$ EVEN WHEN $S_0 K \ne K S_0$!
   Check carefully whether the Round 1 formula $h \beta^2 \le (2m - h m^2)(1 - \frac{h \rho}{2(1-hm)})$ is exact or can be tightened/corrected — **PROVE THE TRUE EXACT SUFFICIENT CONDITION IN LEAN 4** and verify the `81/100 < 1` contractive witness!

### Theorem 4 — Exact Directed-Cycle Blindness Obstruction for Symmetric Reversible Operators
Prove formally in Lean 4 that for any $N \ge 3$:
- Any reflection-invariant / symmetric kernel function $B(u, v) = B(v, u)$ (or any operator built purely from pairwise Euclidean distances / inner products on the regular $N$-gon!) produces **IDENTICAL** row-normalized transition matrices on the clockwise cycle $C_N^+$ and the counterclockwise cycle $C_N^-$ (exact impossibility of distinguishing orientation!).
- Conversely, an explicit skew-curl operator $K$ separates $C_N^+$ from $C_N^-$ with a strictly nonzero rational invariant (explicit exact witness for $N = 3$ and $N = 4$!).

## Target Repository & Shipping Instructions
Ship directly as a clean, standalone PR to **`Foundation-0/math0`**!
- Branch strictly off `origin/main` as **`feat/discrete-hodge-parseval-contraction-lean`**, placing ALL files exclusively inside a brand-new independent folder **`certificates/discrete_hodge_parseval/`** (zero conflicts with `#318`, `#319`, `#320`!).
- Clone into a fresh temporary worktree **`/tmp/wt_hodge_parseval_lean`** (NEVER touch `$HOME/Projects/*`, delete `/tmp/wt_hodge_parseval_lean` when done!).
- Wrap EVERY `lake build` and `leanchecker --fresh` call in **`flock /tmp/aletheia_lean_build.lock ...`**!
- Zero Mathlib, Lean 4.37.1 (or repo's Lean version — check `lean-toolchain` on host!), `0` `sorry`, `0` `native_decide`, `0` declared axioms! Include `Audit.lean` checking ALL declarations use ONLY `propext`, `Classical.choice`, `Quot.sound` (confirm planted `sorry`, axiom, `native_decide` each fail in throwaway copies, then delete copies!), and run `lake env leanchecker --fresh ...` (must exit 0).
- Write a crisp `README.md` with:
  1. **Plain-English first-principles explanation first** (what the $N$-site Parseval identity says about measuring cyclic inconsistency across any number of sites, why non-commuting damping and rotation can still blow up even when each piece shrinks on its own, and why pure symmetric interactions cannot tell clockwise from counterclockwise!),
  2. Complete theorem table, exact corrections/sharpenings found, honest scope accounting, and verification commands.
- Enforce `apros` prose hygiene strictly on ALL shipped text (README, Lean comments, PR body, tracker note): **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Strike 9`, `Round *`, `Wave *`, `Opus`, `Neon`, `Astra`), **ZERO** `/home/<user>` paths, **ZERO** secrets, **ZERO** ML/attention/transformer jargon!
- Push branch, open PR on `Foundation-0/math0` (verify `OPEN` + `MERGEABLE`), and post a brief note on `Foundation-0/math0#54`.
- Write a concise `<=25`-line summary with PR URL, commit SHA, Lean theorem count, `leanchecker --fresh` exit code, axiom audit, exact Parseval & non-commuting contraction formulas proved, and SHA-256 hashes to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike9_hodge_parseval_lean/SUMMARY_STRIKE9.md`
