# Sharp iterated expansion, stratified subspace descent, and unilateral Case-4 Möbius expansion

Four Lean 4.36.0 modules (56 public theorems, 6,263 lines) extending [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (commit `6b1a33c1`, Apache-2.0) and the sibling affine/hyperplane-Jacobian modules. Three modules sharpen iterated shifted-product exponents, stratify the bounded-size relation locus in many-term $abc$, and establish Case-4 $\mathrm{PGL}_2$ cross-ratio rigidity together with three single-place obstructions; the fourth (`UnilateralMobiusCase4.lean`, built directly over `lsernau/abc-lean` alone) breaks the unilateral Case-4 Möbius wall unconditionally across three parameter-uniform pillars.

## What this adds

**1. Geometric-mean affine expansion and triangular $h$-fold decay (`SharpIteratedExpansion.lean`, 9 theorems).**
Upgrading the three-set affine expansion engine from ambient $\max(|A|,|B|,|C|)$ to the geometric-mean volume $(|A|\cdot|B|\cdot|C|)^{1/3}$ preserves the exact tower threshold $\mathrm{tower}_9(700(n+1)+[F:\mathbb{Q}])$ with zero bloat and sharpens iterated shifted products from $h - (h-1)^2/(n+1)$ to the exact triangular exponent $h - \frac{h(h-1)}{2(n+1)}$ for every $h \ge 2$ (strictly sharper for all $h \ge 3$). A kernel-verified negative control (`max_budget_two_sequence_obstruction`) proves that the max-budgeted two-sequence game cannot reach $3 - 3/(n+1)$ at $h = 3$. Clearing denominators lifts coefficient-uniform bivariate expansion to arbitrary-degree rational functions $P_1(y)/Q_1(y)\cdot a + P_2(y)/Q_2(y)$ and every non-degenerate $\mathrm{PGL}_2(F)$ Möbius family.

**2. Stratified subspace descent and unconditional Browkin–Brzeziński slope $2$ (`StratifiedSubspaceDescent.lean`, 15 theorems).**
The bounded-size relation locus `HasRelationOfSize E (independentRatios x)` is cut out by a single explicit nonzero integer polynomial $Q_{m,E}$, and recursive coordinate-basis descent stratifies every hyperplane solution across dimensions $0 \le r \le m-1$ through `Vojta.LogJacobiansLE`. On the Browkin–Brzeziński curve stratum $(x_2/x_3)^2 = 4(x_1/x_3)$, one-dimensional descent removes all relation exclusions over every number field $K$ and gives an unconditional slope-$2$ bound matching the kernel-verified lower bound $2\log\mathrm{rad}(x) - 2\log 2$. Pairing the generic height inequality with projective Northcott finiteness proves finiteness outside $Q = 0$ for diagonal hypersurfaces $\sum c_i z_i^N = 0$ ($N > m+1$, covering $N \in \{5,6,8\}$) and primitive integer mixed-exponent Fermat–Catalan equations with $\sum 1/p_i < 1$ (including $c_0 z_0^4 + c_1 z_1^5 + c_2 z_2^6 + c_3 z_3^7 = 0$).

**3. Case-4 $\mathrm{PGL}_2$ cross-ratio rigidity and single-place obstructions (`MobiusCrossRatioRigidity.lean`, 11 theorems).**
Exact reduction to $\varphi_u(x) = (x+u)/(x+1)$ ($u \notin \{0,1\}$) preserves all $h$-fold product cardinalities; four-point cross-ratio rigidity and three-point linear pole recovery eliminate the quadratic ghost root; inserting the pole shift gives uniform two-step Case-4 expansion with the sharp $h - h(h-1)/(2(n+1))$ exponent. Three kernel-verified certificates explain why single-place metric slope clustering cannot close unilateral Case-4 expansion directly: exact two-branch entropy hiding with involution slope invariance, monomial-annulus flattening on $a \in [2^k, 2^{2k}]$ for $u = 2^{3k}$, and archimedean exponential-spacing ball isolation.

**4. Breaking the unilateral Case-4 Möbius wall (`UnilateralMobiusCase4.lean`, 21 theorems).**
Built directly over `lsernau/abc-lean` via reversed-Cartesian incidences $y(ux+s) = t(x+s)$ with exact Vieta curve multiplicity $\le 2$ ($s_1 s_2 = u x_1 x_2$):
- **Linearly ordered fields (uniform in $K$, $u$, $h$):** zero-calculus branch monotonicity yields $\frac{1}{24} n^{5/2} \le |A'A'|\,|Y'Y'|$, $\frac{1}{5} n^{5/4} \le \max(|A'A'|,|Y'Y'|)$, and the $h$-fold bootstrap $\frac{1}{400} n^{3 - 2^{-(h-1)}} \le |(A')^h|\,|(Y')^h|$, $\frac{1}{20} n^{3/2 - 2^{-h}} \le \max(|(A')^h|,|(Y')^h|)$ for all $h \ge 2$.
- **Complex & all number fields (topology-free, uniform in $u$ and $[K:\mathbb{Q}]$):** cleared-denominator Möbius pullbacks are exact $\mathbb{R}^3$ affine halfspaces of dual VC-dimension $\le 3$; Sauer–Shelah, finite averaging, and recursive nearest-pair insertion give $\frac{1}{30} n^{13/6}/\sqrt{\log(2n)} \le |A'A'|\,|Y'Y'|$ and $\frac{1}{6} n^{13/12}/(\log(2n))^{1/4} \le \max(|A'A'|,|Y'Y'|)$ over $\mathbb{C}$ and every number field $K$ (real or totally imaginary).
- **Bounded-rank subgroups over every number field (full exponent $2$ + sharp energy):** a direct three-chart regular-differential proof of `FunctionField.IsGeneralType` for every separable degree-$5$/$6$ hyperelliptic curve $y^2 = f(x)$ plugs into `Theorems.bombieri_lang_uniform_count` to bound points uniformly by $\mathrm{ack}(9,\max(6,[K:\mathbb{Q}])+1)$, giving $|A'||B'| \le e\min(|A'|,|B'|) + C|\varphi_u(A')\cdot\varphi_u(B')|$ and $E_\times(\varphi_u(A')) \le (C+e)|A'|^2$ with $C = 5^{r_1} 2^{r_2}\mathrm{ack}(9,\max(6,[K:\mathbb{Q}])+1)$, $e = 1 + \mathbf{1}_{u=-1}$, and a sharp $u=-1$ control $A_N = \{\pm 2^i, \pm 2^{-i}\}$ attaining exact size $4N$ on both exceptional fibers $t \in \{1,-1\}$.

Unrestricted unilateral Case-4 expansion $\max(|A\cdot A|, |\varphi_u(A)\cdot\varphi_u(A)|) \ge c\,|A|^{2-\varepsilon}$ over arbitrary finite sets without rank control remains open.

## Verification

| Gate | Result |
|---|---|
| Lean `v4.36.0` (`-DwarningAsError=true`) | 4/4 modules compile, 0 warnings, default heartbeats |
| `leanchecker -v` independent kernel replay | 4/4 PASS |
| `#print axioms` audit | 56/56 public theorems `⊆ [propext, Classical.choice, Quot.sound]` |
| Forbidden token scan (incl. comments) | 0 hits (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`) |
| Exact-$\mathbb{Q}$ / $\mathbb{Q}(i)$ Python oracle (`-I -B`, `-I -O -B`, `-I -B -W error`) | 3/3 PASS, byte-identical (`total=702`, 0 floats, 0 bare asserts) |

## License

Apache-2.0 (`LICENSE`, `NOTICE`), crediting [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (Apache-2.0).
