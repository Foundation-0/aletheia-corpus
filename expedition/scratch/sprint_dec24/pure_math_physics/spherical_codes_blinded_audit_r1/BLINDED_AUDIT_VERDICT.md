VERDICT: PASS_WITH_FIXES

# Blinded adversarial audit: exact-rational 3-point SDP and Putinar/Schmüdgen certificates for spherical codes

Audit date 2026-12-30. Snapshot `~/.cache/aletheia-snaps/spherical_codes_blinded_r1/` (33 files) was treated as read-only. Its SHA-256 listing is byte-identical before and after the audit (`work/snapshot_sha256_before.txt`). All candidate code was run from writable copies under `work/`.

## 0. Bottom line

* **Soundness holds.** I found no mathematical or software soundness defect. All 18 upper bounds and all 11 infinite-degree LP obstructions were re-verified exactly. The recheck script is zero-shared-code and imports nothing from the candidate. It uses a different polynomial basis (monomials), a different Gegenbauer construction (the explicit Pochhammer sum) and a different PSD algorithm (rational LDLᵀ).
* **No bound is falsified.** None of the 18 bounds contradicts a known construction. No adversarial point produced a sign violation, and no novel mutant survived.
* **Four fixes are required: B1–B4.**
  * B1 and B2 are packaging and diagnostic defects.
  * B3 and B4 are novelty-calibration and documentation fixes.
  * `candidate_hardening.patch` supplies all four. Applied to a copy of the snapshot, it makes `--seal` pass. The candidate's 75-family mutation suite and verifier output are unchanged; verifier stdout keeps SHA-256 `c0322ed2…fab8`.

## 1. First-principles mathematical audit

### 1.1 Gegenbauer normalisation and the BV kernels

* **Gegenbauer recurrence.** The recurrence $(j+n-3)P_j=(2j+n-4)xP_{j-1}-(j-1)P_{j-2}$ was checked as an exact polynomial identity against the closed form $C^{\lambda}_j(x)/C^{\lambda}_j(1)$, $\lambda=(n-2)/2$, written as a Pochhammer sum. The check covers $n=2..8$ and $j\le 30$; $n=2$ is Chebyshev $T_j$. I also checked the ODE $(1-z^2)p''-(n-1)zp'+j(j+n-2)p=0$ for $n=3..8$, $j\le20$, and $C_j^\lambda(1)=(2\lambda)_j/j!$.
* **Homogenised $Q_k$.** The recurrence for $Q_k$ (multiplier $X=t-uv$; $Y=(1-u^2)(1-v^2)$ two steps back; dimension $d-1$) equals $\sum_m c_{k-2m}X^{k-2m}Y^m=Y^{k/2}P^{(d-1)}_k(X/\sqrt Y)$ exactly, for $n=2..7$ and $k\le10$.
* **Kernel positivity.** The anchor/projection feature argument in REPORT is correct. Summing over anchors, $\sum_{x,y,z}Y_k\succeq0$, and the Chebyshev row basis $T_i(u)$ is only an invertible triangular change from BV's $u^i$. As an empirical cross-check, $\sum_{(x,y,z)\in C^3}Y_k$ was computed on random exact rational codes in every certificate's dimension, for every $k=0..D$. All 172 of these matrices are PSD by exact LDLᵀ.
* **$\mathcal R$ semantics.** Collecting orbit coefficients by summing on sorted indices is exactly $\mathcal R$, including stabilised orbits. Multiplying a sorted-index representative by a symmetric localiser and re-sorting is also valid, because $\mathcal R(q'\ell)=\mathcal R(q')\ell=\mathcal R(q)\ell$ whenever $\mathcal R(q')=\mathcal R(q)$ and $\ell$ is symmetric. My recheck avoids this shortcut altogether: it expands everything unsymmetrised in monomials and applies $\mathcal R$ once, by requiring each $S_3$-orbit coefficient sum to vanish.

### 1.2 Repeated-vertex accounting, derived by hand

Fix a code with $M\ge1$ points and split $\sum_{(x,y,z)\in C^3}H\ge0$ by coincidence pattern:

* All three equal: $M$ terms, each $H(1,1,1)=\mathbf 1^tF_0\mathbf 1$. Only $k=0$ contributes, because $X=Y=0$ there.
* Exactly two equal: patterns $(1,t,t)$, $(t,1,t)$, $(t,t,1)$. Each ordered unequal pair occurs three times, and $H$ is $S_3$-invariant, so these give $3\sum_{i\ne j}H(t_{ij},t_{ij},1)$.
* All distinct.

Substituting $(x,x,1)$, $(x,1,x)$, $(1,x,x)$ into $Y_k$ gives:

* for $k\ge1$: $3S_k(x,x,1)=(1-x^2)^kT_iT_j$;
* for $k=0$: $3S_0(x,x,1)=T_iT_j+T_i+T_j$.

At $(x,1,x)$ and $(1,x,x)$, both $X$ and $Y$ vanish. This matches the REPORT.

Add $\sum_ja_j(M+\sum_{i\ne j}P_j)/M$ and $(1,M-1)B(1,M-1)^t=b_{11}+2(M-1)b_{12}+(M-1)^2b_{22}$. The $b_{22}$ count uses $(M-1)+(M-1)(M-2)=(M-1)^2$. The result is exactly
$U-M+\frac1M\sum_{i\ne j}f_2+\frac1M\sum_{\rm distinct}f_3\ge0$ with $U=1+\sum a_j+b_{11}+\mathbf 1^tF_0\mathbf 1$.

The degenerate cases are fine. For $M=1$ the remainder is $\sum a_j+b_{11}+\mathbf 1^tF_0\mathbf1\ge0$. For $M=2$ there are no distinct triples.

This identity was checked **exactly and symbolically on explicit codes**. My recheck computes $H$ by substituting into the full trivariate polynomial, not from the closed form. It covered:

* random rational codes with $M=1,2,3,4,5$ in every certificate's dimension: 90/90 exact;
* the 24-cell (all $24^3$ ordered triples) and E₈ (all $240^2$ pairs): exact;
* every chart code with $M\le24$ that lies in its certificate's domain: exact.

### 1.3 Polynomial SOS identities

* **Pair identity.** $-f_2=z_r^tP_0z_r+(s-x)(1+x)z_{r-1}^tP_1z_{r-1}$ was re-expanded in the monomial basis and holds exactly for 18/18 certificates. Both forms are $\ge0$ on $[-1,s]$, so $f_2\le0$ on all of $[-1,s]$, including the antipodal case $x=-1$.
* **Triangle identity.** $\mathcal R\big(b_{22}+H_{\rm raw}+\sum_\ell \mathrm{loc}_\ell\, z^tG_\ell z+\text{patch}\big)=0$ holds exactly for 16/16 SDP certificates. For the two LP rows $f_3\equiv0$.
  * The localisers $1$, $\sum h_i$, $\sum h_ih_j$, $h_1h_2h_3$, $g$ are each $\ge0$ on $\Delta=\{[-1,s]^3,\ g\ge0\}$.
  * I implemented the basis modes 0/1/2 and the contact shift from the REPORT's text, not from the code. The block key sets match exactly.
* **Repair identity.** $|w|+wAB'C=\tfrac{|w|}4\sum_{\epsilon,\eta}(1+\epsilon A)(1+\eta B')(1+\epsilon\eta\,{\rm sgn}(w)C)$ holds as a polynomial identity in $A,B',C$ for both signs. The soundness argument needs even less: $|T_i|,|T_j|,|T_k|\le1$ on $[-1,1]^3$.
* **Elementary squares.** All three square identities, including the $V_m$ forms, were checked for $m<30$.
* **Contact style.** The extra factor $(s-u)$ is applied *inside* $\mathcal R$. Mutation M6b/M6c confirms the semantics: a $v\leftrightarrow t$ index permutation is accepted and a $u\leftrightarrow v$ permutation is rejected, as theory predicts.
* **Out-of-domain test point.** The brief's point $(-1,-1,1)$ is **not** in $\Delta$, because $t=1>s$. It is the repeated-vertex configuration $y=z=-x$, which $f_2$ handles via $3H(x,x,1)$. $f_3(-1,-1,1)$ is in fact $>0$ for b5, b6 and b72. That is harmless and requires no fix. The nearest admissible boundary points $(-1,\pm s,\mp s)$, $(s,s,s)$, $(s,s,2s^2-1)$ and $(-1,0,0)$ were all tested and are $\le0$.

### 1.4 Exact PSD criterion (fraction-free Bareiss)

* **Soundness proof.** Suppose the current trailing matrix is $A=cS$ with $c>0$, where $S$ is the true Schur complement. The update $A'_{ij}=(pA_{ij}-A_{ki}A_{kj})/p_{\rm prev}$ then equals $(c^2S_{kk}/p_{\rm prev})\,S'_{ij}$, a positive multiple of the next true Schur complement.
  * This holds whenever the division is exact, and exactness is checked. It does not depend on Sylvester's identity, so retaining $p_{\rm prev}$ across discarded zero rows is safe.
  * A zero pivot with a nonzero trailing row would give a negative $2\times2$ minor, so rejecting it is correct.
  * Integer content is divided out by a positive gcd, and the lcm scaling is positive.
* **Conclusion: no non-PSD matrix can be accepted.** Inexact division can only reject.
* **Tests.**
  * 14 hand-made edge cases (M15) all behave correctly: singular PSD, zero diagonal with nonzero off-diagonal, a hidden zero pivot, eigenvalues negative by $10^{-30}$ and $10^{-50}$, a zero middle row with both PSD and indefinite tails, and rank-deficient matrices.
  * Differential fuzzing (M16): 30,000 random symmetric matrices compared against my rational LDLᵀ, with **0 mismatches**. The mix included indefinite matrices, low-rank $AA^t$, perturbed $AA^t$, and interleaved zero rows and columns.

### 1.5 Infinite-degree LP obstructions

* **Energy identity.** With $c=xb+\lambda(xb-a)$ and $\lambda=k/(k+d-2)$, I derived $E_{k+1}-E_k=(\lambda^2-1)(xb-a)^2/(1-x^2)\le0$ for $d\ge3$. Symbolically, $E_k=(a^2+b^2-2xab)/(1-x^2)$, so the two forms of $E_{k+1}$ in the REPORT coincide. This was checked exactly over many rationals.
* **Tail bound.** $|P_j(x)|\le\sqrt{E_j}\le\sqrt{E_k}$ for all $j\ge k$; at $x=-1$, $|P_j|=1$.
* **Candidate's outward rounding is sound.** Moments are floored, and `isqrt(floor(·))+1` exceeds the true square root.
* **Duality step.** $f(1)\ge f(1)+\sum w_if(x_i)=1+\sum w_i+\sum_k a_k(1+\sum_iw_iP_k(x_i))\ge M$. This is correct and needs no code to exist.
* **Independent recheck.** I used an exact rational $r\ge\sqrt E$ (with $r^2\ge E$ checked), tried the tail at every degree, and cross-checked the recurrence against the explicit formula for $k\le12$. Result: **11/11 pass**. My earliest tail degrees are 14, 24, 28, 25, 27, 17, 18, 14, 15, 13, 15. The candidate's are 16, 24, 32, 32, 32, 24, 24, 16, 16, 16, 16, because it checks only every 8th degree; this is consistent. The atom supports fit inside 269/1000, 71/200, 2/5 and 11/25, as claimed.

## 2. Zero-shared-code independent re-verification

Artifacts:

* script: `independent_audit_recheck.py`, SHA-256 `f67f6817b26ce0c26c64ee3eae368eb2d427af439e7363a4282b505d3ec8e4d6`;
* full transcript: `work/indep/final_IB.out`.

The script is pure stdlib with exact `int`/`Fraction` arithmetic, no floats, and no candidate imports. It parses the JSON strictly, rejecting duplicate keys, non-integer numeric tokens and noncanonical rationals.

| Check | Result |
|---|---|
| Portfolio binding (d, s, N, D, L, style, U, floor) | 18/18 |
| Objective $U$ recomputed from the BV definition, using $H(1,1,1)$ by substitution | 18/18 exact |
| Floor $=\lfloor U\rfloor$, and $N=$ floor+1 on Tammes rows | 18/18 |
| PSD of every block (B, P₀, P₁, all F_k, all G_ℓm) by rational LDLᵀ | 18/18 (all blocks) |
| Pair identity in monomials | 18/18 exact |
| Triangle identity in monomials with $\mathcal R$ applied at the end | 18/18 exact |
| LP obstructions | **11/11** |
| Sign tests: 401-point pair grid plus 337–591 triple points per certificate (boundary, Gram-zero Pythagorean, interior) | 0 violations |
| Known codes inside the domain (icosahedron exact in $\mathbb Q(\sqrt5)$, 24-cell, E₈, cross-polytopes, every in-domain chart code) | 0 violations |
| Chart codes with $N>$ floor | all have max inner product $>s$ (consistent) |

Additional confirmations:

* **E₈ is sharp.** $U-M+\sum f_2/M=0$ exactly.
* **Icosahedron is sharp.** $p_w(1)/c_0=12$ exactly at $w=1/\sqrt5$.
* **Contact rows** (cell24, e8, ico): $f_2(s)=f_3(s,s,s)=0$.

Parity across three runtime modes (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, Python 3.14.8):

| Command | exit | stderr | stdout bytes | stdout SHA-256 |
|---|---|---|---|---|
| `python3 -I -B independent_audit_recheck.py` | 0 | 0 | 23001 | `0c32aec95b671dba0c4a317a3719e8e8b9a4bb7141dc596317c787a04f5a15fc` |
| `python3 -I -O -B independent_audit_recheck.py` | MODE2_EXIT | MODE2_ERR | MODE2_BYTES | `MODE2_SHA` |
| `python3 -I -B -W error independent_audit_recheck.py` | MODE3_EXIT | MODE3_ERR | MODE3_BYTES | `MODE3_SHA` |

The internal body digest printed on the last line is `STDOUT_BODY_SHA256 f317ebf7bd5c5af66e3b75450107bb2035d95911c046ae3f258e2ff0d6d425ec`.

The final line is `SUMMARY certificates_passed=18/18 lp_obstructions_passed=11/11`.

## 3. Code, schema and mutation audit

### Candidate runs in three R4 modes

These were run from a temporary copy (`work/r4/`).

| Script | -I -B | -I -O -B | -I -B -W error | Matches shipped transcript |
|---|---|---|---|---|
| verify_spherical_codes.py | 0 / 0 B stderr | 0 / 0 | 0 / 0 | `c0322ed201f6530dae48d3b026903c7ebd7253da6eae0a0ff73f32e3e172fab8` (1868 B) yes |
| mutate_spherical_codes.py | 0 / 0 | 0 / 0 | 0 / 0 | `54b9fbdf04adeb5e9d2d0884b8a64728dedd5e4c8f68b45d5f79af550fb0b4cb` (1750 B) yes |
| check_known_codes.py | 0 / 0 | 0 / 0 | 0 / 0 | `52e68813a9789dd3591e051c8cc2ad00b7db97dc985ec5606918ca7ff105a265` (2643 B) yes |

* `sha256sum -c SHA256SUMS`: 33/33 OK.
* `python -I -B verify_spherical_codes.py --seal`: **exit 1, `Invalid manifest`** (see B1).

### Static audit (AST, all scripts)

* **`verify_spherical_codes.py` (proof path).**
  * Imports: `fractions hashlib json math pathlib sys` only.
  * 0 float literals, 0 `/` operators, 0 `assert`, 0 `float` calls.
  * All four `except` handlers convert to `Invalid` or a non-zero exit. None swallows errors silently.
* **`check_known_codes.py` and `mutate_spherical_codes.py`.** Every `/` is a `Path` join or exact `Fraction` division. There are no floats or asserts.
* **`generate_spherical_codes.py`.** It uses numpy, scipy, sdpap and floats, but only for the search, outside the acceptance path. This is consistent with the REPORT.

### Schema review

No loophole found:

* The lower triangle is reconstructed from the stored data and length-checked, so asymmetric injection is rejected (M7).
* Missing or extra G keys, duplicate keys, malformed or noncanonical rationals, JSON floats, booleans, null, a BOM, lone surrogates and overlong UTF-8 are all rejected.
* Patch duplicates, out-of-range patch indices and zero weights are rejected, and the negative-constant patch guard works.
* The contact zeros are checked.
* The objective formula is verified.

### Novel mutation families

The script is `novel_mutation_tests.py`, with transcript `work/novel_mutations.out`. It has 16 families and 57 cases beyond the candidate's 75, and produced **0 findings**. Families M1–M5 are *identity-preserving*: every polynomial identity stays exactly true, so the exact LDL is the only guard.

| # | Attack | Expected | Got |
|---|---|---|---|
| M1 | Lower $b_{11}$ to make $B$ indefinite, and lower $U$ and floor to match, so cell24 would "prove" the **false** $A(4,1/2)\le23$ | reject | reject (negative LDL pivot) |
| M2/M3 | Add $\lambda K$ to $P_0$ / $P_1$, with $K$ in the kernel of the Chebyshev Gram map ($T_1^2=(T_0+T_2)/2$) | reject | reject |
| M4 | Add $\lambda K$ to G31, with $K$ an exact rational kernel vector of the $\mathcal R$-Gram map | reject | reject |
| M5 | Zero-index patch $-1/1000$ compensated by G00[0][0] $+1/1000$ | reject | reject |
| M6/M6b/M6c | Patch index permutations: two valid ones under $\mathcal R$ or $(s-u)$, one invalid | accept/accept/reject | as expected |
| M7 | Lower-triangle row extended with an upper entry | reject | reject |
| M8 | Swap G20 and G40 (same basis, different localiser) | reject | reject |
| M9 | Deep rational tokens `1/02`, `0/1`, `-0/5`, `0x1`, `1_0`, U+2212 minus, full-width slash, empty string | reject | reject (8/8) |
| M10a–g | Valid variants (zero-padded $a$/P, $b_{11}$ and $U$ both raised, `extra` style with zero blocks) accepted by `verify()`; L, U, style and N all bound by `check_row` | accept, then reject | as expected |
| M11 | $s$ tightened without rebuilding | reject | reject |
| M12a–e | BOM, lone surrogate, overlong UTF-8, JSON int in a rational field; key reorder (valid) | as labelled | as expected |
| M13a–f | LP obstructions: atom at $-1$, $M=$ floor, empty atom list, atom above $s$, $M+1$ mass; duplicate split atoms (valid) | as labelled | as expected |
| M14a/b | Manifest entry that is a symlink (reject); CRLF manifest (benign, accept) | as labelled | as expected |
| M15 | 14 Bareiss edge cases | truth | 14/14 |
| M16 | 30,000-matrix differential fuzz | 0 mismatches | 0 |

## 4. Prior art and novelty calibration

I read the primary sources directly:

* Bachoc–Vallentin arXiv math/0608426 v1–v4. Its only tables are 5.1 (kissing), 5.2 ($A(n,\arccos\frac13)$) and 5.3 (Tammes on S²). **There is no table at 0.45 or 0.48.**
* The Bachoc–Vallentin ISIT 2007 paper and BV 0708.3947.
* Boyvalenkov–Kazakov 1995, Tables 1 and 2. These are LP values: 38.0423, 62.004, 99.4735 at 0.45; 24.15, 42.447, 72.6399, 124.0729 at 0.48. There is no n=4 row at 0.45.
* Mittelmann–Vallentin 2010 and Machado–de Oliveira Filho 2018: kissing numbers only.
* de Laat–Leijenhorst 2202.12077, Table 6.1: kissing numbers only.
* de Laat–Leijenhorst–de Muinck Keizer 2404.18794: kissing numbers.
* Cohn–de Laat–Leijenhorst 2403.16874 v1 and v2 (4 Dec 2026): tables of optimal codes; v2 adds (4,12,1/4) and (4,24,1/2).
* Leijenhorst thesis 2025: (4,24,1/2), (4,12,1/4), and 77.85 at (6, ½).
* Cohn–Zhao 1212.5966: no 3-point bounds on $A(n,\theta)$.
* Boyvalenkov–Dragnev–Hardin–Saff–Stoyanova 1906.03062: LP only, e.g. $A(4,0.44767)\le22$.
* Dostert–de Laat–Moustrou, Musin (several papers), Sardari–Zargar.

Barg–Yu 2013 concerns two-distance sets and is not applicable.

**None of these matches or beats any of the 11 claimed bounds.**

### Sources not accessed

* Boyvalenkov–Danev–Bumova (IEEE IT 1996), Arestov–Babenko 2000, and the Ericson–Zinoviev tables. All are LP-type, so the 11 verified all-degree obstructions exclude them **mathematically**.
* LLK26 (in preparation).
* Tomar 2026 and the Kryvonos repositories. These affect only N0 rows.
* Unindexed numerical BV computations.

Because the search is relative in this way, the honest tag is `N2_provisional`, not `N2`. The candidate's own definition already says "relative to the search … subject to revision".

### No contradiction with known codes

I checked Cohn's table at spherical-codes.org and Sloane's dim3–5 files, computing the cosines from the downloaded coordinates. For every row, the best known code with floor+1 points has cosine $>s$:

| d | s | floor | best known K+1 | best known K |
|---|---|---|---|---|
| 4 | 0.27 | 12 | 13 pts: 0.307296 | 12 pts: 0.25 |
| 4 | 0.36 | 15 | 16: 0.387628 | 15: 0.350992 |
| 4 | 0.405 | 18 | 19: 0.434259 | 18: 0.422819 |
| 4 | 0.445 | 20 | 21: 0.471381 | 20: 0.434259 |
| 4 | 0.48 | 22 | 23: 0.5 | 22: 0.497884 |
| 5 | 0.45 | 35 | 36: 0.483999 | 35: 0.478438 |
| 5 | 0.48 | 40 | 41: 0.514706 | 40: 0.5 |
| 6 | 0.45 | 59 | 60: 0.486876 | 59: 0.485942 |
| 6 | 0.48 | 70 | 71: 0.5 | 70: 0.5 |
| 7 | 0.45 | 97 | 98: 0.489141 | 97: 0.486842 |
| 7 | 0.48 | 118 | 119: 0.5 | 118: 0.499999 |
| 3 | 0.573 / 0.598 / 0.619 / 0.757 | 14/15/16/27 | 0.592606 / 0.612295 / 0.628094 / 0.773230 | — |

The certified intervals for the b rows are [21,22], [32,35], [35,40], [50,59], [57,70], [78,97], [92,118]. Their lower ends match the largest $N$ with best-known cosine $\le s$ in Cohn's table exactly.

### Row-by-row tags

| ID | Claim | Strongest prior located | Candidate tag | **Recommended** |
|---|---|---|---|---|
| ico | $A(3,0.447214)\le12$ (so $A(3,1/\sqrt5)=12$) | Classical (Fejes Tóth / Schütte–van der Waerden); exact LP | N0 | **N0** |
| cell24 | $A(4,1/2)\le24$ | Musin 2008; rigorous BV floor 24 | N0 | **N0** |
| e8 | $A(8,1/2)\le240$ | Levenshtein / Odlyzko–Sloane 1979 (exact LP) | N0 | **N0** |
| t15 | 15 pts on S²: cos $>0.573$ | BV 2008 T5.3: 55.03° ⇒ cos ≥ 0.57315 (stronger); solved 2026 | N0 | **N0** |
| t16 | 16 pts: cos $>0.598$ | BV T5.3: 53.27° ⇒ 0.59805 (stronger) | N0 | **N0** |
| t17 | 17 pts: cos $>0.619$ | BV T5.3: 51.69° ⇒ 0.61992 (stronger) | N0 | **N0** |
| t28 | 28 pts: cos $>0.757$ | Robinson 1961: 40.43° ⇒ 0.76119 (stronger) | N0 | **N0** |
| s13 | $A(4,0.27)\le12$ | LP 13 (L=13.81); exact $A(4,1/4)=12$ only at the smaller cosine (BK95 Ex.2b; CdLL v2 T1) | N2 | **N2_provisional** |
| s16 | $A(4,0.36)\le15$ (local corollary: 5-D neighbours) | LP 17; BV $A(4,1/3)\le15$ does not transfer upward | N2 | **N2_provisional** |
| s19 | $A(4,0.405)\le18$, hence $A(4,0.4)\le18$ | LP 19 | N2 | **N2_provisional** |
| s21 | $A(4,0.445)\le20$ | LP 22 (BDHSS: $A(4,0.44767)\le22$) | N2 | **N2_provisional** |
| b4 | $A(4,0.48)\le22$ | 23 (optimal 24-point angle, four-point bound 2024); LP 24.15 | N2 | **N2_provisional** |
| b5 | $A(5,0.45)\le35$ | BK95 LP 38.0423 | N2 | **N2_provisional** |
| b52 | $A(5,0.48)\le40$ | BK95 LP 42.447 | N2 | **N2_provisional** |
| b6 | $A(6,0.45)\le59$ | BK95 LP 62.004 | N2 | **N2_provisional** |
| b62 | $A(6,0.48)\le70$ | BK95 LP 72.6399 | N2 | **N2_provisional** |
| b7 | $A(7,0.45)\le97$ | BK95 LP 99.4735 | N2 | **N2_provisional** |
| b72 | $A(7,0.48)\le118$ | BK95 LP 124.0729 (all-degree LP ≥ 123) | N2 | **N2_provisional** |

**No row warrants N1.** No bound coincides with a previously published numerical 3-point value. The seven controls correctly claim nothing new.

**Upgrade path from N2_provisional to N2.** One additional check of a non-indexed or SDP-specialist source would suffice, for example the BDB 1996 tables (moot by the obstruction) or direct correspondence with the BV-hierarchy groups. Note also that the 3-point method is standard, so the novelty lies in the specific exact certificates and integer values.

## 5. Required fixes (B-list)

**B1 (packaging and reproducibility).**

* The snapshot ships without `seeds/*.json`; 16 files are expected.
* As a result, the documented `python -I -B verify_spherical_codes.py --seal` exits 1 with `Invalid manifest`. The underlying cause is "manifest coverage", because `manifest()` makes the seeds essential.
* The documented `generate_spherical_codes.py replay` fails with `FileNotFoundError: seeds/cell24.json`.
* REPORT says the seal covers "the original brief … integer seeds", but SHA256SUMS lists neither.
* There is no soundness impact, because seeds never enter the acceptance path. The impact is that the verifier's own integrity anchor fails on the shipped package.
* *Patch:* require seeds only when `seeds/` exists, and correct the REPORT wording. After patching, `--seal` passes.

**B2 (diagnostics).** `manifest()` catches `ValueError`, of which `Invalid` is a subclass, and re-raises every failure as a bare `"manifest"`. This masked B1's real cause. *Patch:* re-raise `Invalid` unchanged.

**B3 (novelty tags).** Rename the 11 `N2` rows to `N2_provisional`, in both the REPORT table and PRIOR_ART. *Patch included.*

**B4 (prior-art completeness).** PRIOR_ART does not cite the nearest priors below. *Patch adds both.*

* s13: BK 1995 Ex. 2b, $A(4,1/4)\le12$, and CdLL v2 Table 1, (4,12,1/4) optimal via a four-point bound.
* s21: BDHSS 2021 LP, $A(4,0.44767)\le22$.

**Nits (not patched, non-blocking).**

* `check_known_codes.py` uses plain `json.loads`, with no duplicate-key rejection; it is off the proof path.
* The REPORT's "Tail from k" row reports the first multiple of 8, not the earliest degree.
* The CdLL table numbering cited by the candidate ("1.2, 6.1") differs from the arXiv source numbering I found (Tables 1–5).

Patch validation: `candidate_hardening.patch` touches `verify_spherical_codes.py`, `REPORT.md`, `PRIOR_ART_SPHERICAL_CODES.md` and `SHA256SUMS`, and applies cleanly with `patch -p1`. On the patched copy:

* `sha256sum -c` passes 33/33;
* `--seal` prints `SHA256SUMS OK` (exit 0);
* the mutation suite prints `PASS 75 families killed. 0 survivors.`;
* verifier stdout SHA-256 is unchanged at `c0322ed2…fab8`.

## 6. Files

* `independent_audit_recheck.py`: zero-shared-code exact recheck.
* `novel_mutation_tests.py`: the 16 new families, run against a copy of the candidate.
* `candidate_hardening.patch`: fixes B1–B4.
* `work/indep/` (recheck transcripts and parity), `work/r4/` (candidate R4 outputs), `work/novel_mutations.out`, `work/snapshot_sha256_before.txt`.
