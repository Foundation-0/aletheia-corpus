#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Exact Integer Delsarte Linear-Programming Certificates Tightening Eighteen Linear Code Upper Bounds over GF(7) and GF(9)],
  subtitle: [Replayable Pure-Rational Dual Krawtchouk Witnesses Closing Two codetables.de Gaps and Tightening Sixteen Open Entries via Dual Zero-Shared-Code Checkers],
  authors: ("Ahraz Arifuddin",),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ `Foundation-0/gfq-codes` (`v1.0.0 @ 9200a06b`)],
  date: [November 2026],
  track_id: "RETROACTIVE-ZENODO (GFQ-CODES)",
  novelty_grade: "N1 (18 Exact Integer Delsarte LP Dual Certificates; Classical Delsarte 1973 Method, 2 Exact GF(9) Gap Closures)",
  oracle_class: "Exact (Dual Zero-Shared-Code Pure Python 3 stdlib Z/Q, 0 floats)",
  repository_url: "https://github.com/Foundation-0/gfq-codes",
  zenodo_doi: "10.5281/zenodo.24146084",
  certificate_sha256: "87dfe9991753d8e551aac029d29c9f1e8a7e0124a065f626d284430d6413e450",
  abstract: [
    Markus Grassl's `codetables.de` compilation tracks the best known lower and upper bounds on the largest minimum distance $d_q (n, k)$ of linear `[n, k]` error-correcting codes over finite fields $FF_q$ (`q in {2..9}`). Across non-binary alphabets (`q in {3..9}`), tens of thousands of entries remain open (`d_LB < d_UB`), and many gaps persist because displayed upper bounds have not been tightened with exact dual certificates.

    In this retroactive report accompanying the archived Zenodo `v1.0.0` deposit (`DOI: 10.5281/zenodo.24146084`, concept `10.5281/zenodo.24146083`, `Foundation-0/gfq-codes @ 9200a06b`), we present *eighteen exact integer Delsarte linear-programming dual certificates* (stored as compact non-negative integer Krawtchouk expansion vectors of degree `3` through `8`) that tighten eighteen upper bounds displayed by `codetables.de` as retrieved on October 25–31, 2026: *six entries over $FF_7$* (`[55,10]`, `[56,10]`, `[56,11]`, `[57,11]`, `[74,10]`, `[75,11]`) and *twelve entries over $FF_9$* (`[31,4]` through `[37,9]`). In particular, two degree-3 four-integer witnesses — `[490, 120, 14, 1]` and `[625, 135, 15, 1]` — strictly exclude linear `[31, 4, 26]_9` and `[32, 4, 27]_9` codes ($|C| lt.eq 274833\/49 approx 5608.84 < 9^4$ and $|C| lt.eq 610173\/125 = 4881.384 < 9^4$), closing both displayed gaps to exact optimal distances $d_9(31, 4) = 25$ and $d_9(32, 4) = 26$. Every certificate is verified in exact pure-$ZZ\/QQ$ arithmetic with zero floating-point operations by two independent zero-shared-code standard-library checkers (`check_bound.py` and `check_bound_independent.py`, `22/22` unit tests including must-fail negative controls, `SHA256SUMS OK`). We state scope honestly: the underlying theorem is classical Delsarte (1973), no new codes are constructed, and we make no claim of priority over unlocated earlier literature.
  ],
  epistemic_summary: [
    Every bound in Tables 1–2 (`PROVEN — EXACT Q`) is established by an explicit non-negative integer Krawtchouk certificate in `Foundation-0/gfq-codes` (`v1.0.0 @ 9200a06b`, `DOI: 10.5281/zenodo.24146084`) and independently re-verified live under `python3 -I -B` by two zero-shared-code checkers (`check_bound.py` & `check_bound_independent.py`, `22/22` tests). Theorem 1 recalls the classical Delsarte (1973) linear-programming exclusion criterion (`KNOWN`). Theorem 2 (`PROVEN — EXACT Q`) certifies all `6` $FF_7$ tightenings (`[55,10]`–`[57,11]`, `[74,10]`–`[75,11]`). Theorem 3 (`PROVEN — EXACT Q`) certifies all `12` $FF_9$ tightenings (`[31,4]`–`[37,9]`), including exact closure of the displayed gaps $d_9(31,4) = 25$ and $d_9(32,4) = 26$. Lower bounds quoted for comparison are imported from `codetables.de` snapshots (`2026-10-25` to `2026-10-31`, `KNOWN`, not re-proved here).
  ],
)

= Introduction and Scope

For a prime power $q$, a linear `[n, k, d]_q` code $C subset.eq FF_q^n$ is a $k$-dimensional linear subspace (hence $|C| = q^k$) in which every pair of distinct codewords differs in at least $d$ coordinates. Write $d_q (n, k)$ for the largest minimum distance attainable by any linear `[n, k]_q` code. Markus Grassl's public compilation at `codetables.de` (Grassl, 2007) tracks the best known lower bound $d_"LB"$ (from explicit code constructions) and upper bound $d_"UB"$ (from non-existence proofs) across $q in {2, 3, 4, 5, 7, 8, 9}$.

A systematic census of non-binary tables (`Foundation-0/math0`) observed `80,652` open entries (`d_LB < d_UB`) outside $q = 2$, many unchanged for over a decade. Where a displayed upper bound is slack, an exact finite dual polynomial in the Krawtchouk basis (Delsarte, 1973) can certify $d_q (n, k) lt.eq d - 1$ in a few lines of integer arithmetic — independent of any floating-point linear-programming solver used during discovery.

This report consolidates the eighteen replayable certificates archived in Zenodo release `v1.0.0` of `Foundation-0/gfq-codes` (`DOI: 10.5281/zenodo.24146084`, commit `9200a06b`). Following strict provenance discipline:
- All eighteen non-existence inequalities are exact finite theorems checked by two independent pure-$ZZ\/QQ$ Python 3 standard-library verifiers;
- All lower bounds quoted alongside them come directly from retrieved `codetables.de` entry pages (recorded with retrieval timestamps and response hashes in each directory's `sources.json`) and are not independently re-proved here;
- The method is classical Delsarte linear programming (`N0` theory; `N1` exact certificates and verified table tightenings), and no claim of priority over unlocated earlier publications is made.

= Exact Integer Delsarte Dual Criterion

For alphabet size $q gt.eq 2$, length $n gt.eq 1$, and degree $j in {0, dots, n}$, the unnormalized $q$-ary Krawtchouk polynomial is defined on integers $x in {0, dots, n}$ by
$ K_j^(n, q)(x) := sum_(r=0)^j (-1)^r (q - 1)^(j - r) binom(x, r) binom(n - x, j - r), $ <eq:krawtchouk>
with $K_0^(n, q)(x) = 1$ and $K_j^(n, q)(0) = (q - 1)^j binom(n, j)$.

#theorem(title: [Classical Delsarte Linear-Programming Exclusion Bound (Delsarte, 1973)], tag: "KNOWN — CLASSICAL")[
  Let $C subset.eq FF_q^n$ be any code (linear or nonlinear) of minimum Hamming distance at least $d gt.eq 1$, and let $f(x) = sum_(j=0)^m f_j K_j^(n, q)(x)$ be a polynomial of degree $m lt.eq n$ with integer Krawtchouk coefficients satisfying:
  1. $f_0 > 0$ and $f_j gt.eq 0$ for every $j in {1, dots, m}$;
  2. $f(x) lt.eq 0$ for every integer $x in {d, d + 1, dots, n}$.
  Then the cardinality of $C$ obeys the exact rational upper bound
  $ |C| lt.eq frac(f(0), f_0) = 1 + frac(1, f_0) sum_(j=1)^m f_j (q - 1)^j binom(n, j). $ <eq:delsarte_bound>
  In particular, if $f(0) \/ f_0 < q^k$ (equivalently $f(0) < q^k f_0$ in exact integer arithmetic), then *no linear `[n, k, d]_q` code exists*, and therefore $d_q (n, k) lt.eq d - 1$.
]

*Proof Sketch (Self-Contained).* Let $(A_0, dots, A_n)$ be the distance distribution of $C$ ($A_0 = 1$, $A_x gt.eq 0$, $A_x = 0$ for $1 lt.eq x < d$, $sum_(x=0)^n A_x = |C|$). Its MacWilliams dual transform $A'_j = frac(1, |C|) sum_(x=0)^n A_x K_j^(n, q)(x)$ satisfies $A'_0 = 1$ and $A'_j gt.eq 0$ for all $j gt.eq 1$ (Delsarte, 1973; MacWilliams & Sloane, 1977). Summing $f(x) A_x$ over $x = 0, dots, n$ yields
$ |C| f_0 lt.eq |C| sum_(j=0)^m f_j A'_j = sum_(x=0)^n A_x f(x) = f(0) + sum_(x=d)^n A_x f(x) lt.eq f(0), $ <eq:delsarte_proof>
where the first inequality uses $f_j gt.eq 0, A'_j gt.eq 0$ and the final inequality uses $A_x gt.eq 0, f(x) lt.eq 0$ on $x gt.eq d$. Because every quantity in @eq:delsarte_bound is computed over $ZZ$ and $QQ$, verification requires zero LP solvers and zero floating-point arithmetic.

= Certified Upper-Bound Tightenings over $FF_7$

Six exact integer certificates tighten open `codetables.de` entries over $FF_7$ (`q = 7`), spanning two parameter neighborhoods (`n in {55..57}` and `n in {74..75}`).

#theorem(title: [Six Certified Upper-Bound Tightenings over $FF_7$], tag: "PROVEN — EXACT Q")[
  Over $FF_7$, exact integer Krawtchouk dual certificates of degrees `7` and `8` exclude linear codes with parameters `[55, 10, 40]_7`, `[56, 10, 41]_7`, `[56, 11, 40]_7`, `[57, 11, 41]_7`, `[74, 10, 56]_7`, and `[75, 11, 56]_7`. Consequently:
  $ d_7(55, 10) lt.eq 39, quad d_7(56, 10) lt.eq 40, quad d_7(56, 11) lt.eq 39, \
    d_7(57, 11) lt.eq 40, quad d_7(74, 10) lt.eq 55, quad d_7(75, 11) lt.eq 55. $
]

For the lead `[55, 10]` witness (`gf7-n55-k10-exclude-d40`), the degree-7 integer Krawtchouk vector
`[3582480, 2011428, 438976, 87849, 13572, 1770, 160, 10]`
certifies $|C| lt.eq 317755831120 \/ 1357 approx 2.3416 times 10^8 < 7^10 = 282,475,249$, excluding `d = 40`. Similarly, for `[74, 10]` (`gf7-n74-k10-exclude-d56`), the degree-7 vector
`[48226636, 13847260, 2478364, 381787, 46942, 4660, 330, 15]`
certifies $|C| lt.eq 2767006910743075 \/ 12056659 approx 2.2950 times 10^8 < 7^10 = 282,475,249$, excluding `d = 56`. Puncturing (`[n, k, d] -> [n-1, k, d-1]`) and shortening (`[n, k, d] -> [n-1, k-1, d]`) imply the adjacent exclusions, and every entry is additionally accompanied by its own standalone direct Krawtchouk witness in Table 1.

#figure(
  booktabs_table(
    columns: (0.76fr, 0.44fr, 0.62fr, 0.62fr, 0.44fr, 1.72fr, 0.90fr),
    align: (left, right, right, right, right, right, right),
    header: ([`[n, k]_7`], [LB], [Old UB], [*New UB*], [Deg], [Exact Delsarte Bound $f(0)\/f_0$], [$7^k$]),
    [`[55, 10]`], [`34`], [`40`], [*`39`*], [`7`], [`317755831120/1357`], [`282,475,249`],
    [`[56, 10]`], [`35`], [`41`], [*`40`*], [`7`], [`21608924188425/136361`], [`282,475,249`],
    [`[56, 11]`], [`34`], [`40`], [*`39`*], [`8`], [`2224290817840/1357`], [`1,977,326,743`],
    [`[57, 11]`], [`34`], [`41`], [*`40`*], [`8`], [`151262469318975/136361`], [`1,977,326,743`],
    [`[74, 10]`], [`49`], [`56`], [*`55`*], [`7`], [`2767006910743075/12056659`], [`282,475,249`],
    [`[75, 11]`], [`48`], [`56`], [*`55`*], [`7`], [`110680276429723/76963`], [`1,977,326,743`],
  ),
  caption: [Six certified $FF_7$ upper-bound tightenings (`results/gf7-upper-bounds`, `gf7-n74-k10-upper-d55`, `gf7-n75-k11-upper-d55`). Every bound satisfies $f(0) \/ f_0 < 7^k$ strictly in exact $QQ$.],
)

= Two Exact Gap Closures and Ten Tightenings over $FF_9$

Across `n in {31..37}` and `k in {4..9}` over $FF_9$ (`q = 9`), twelve exact integer Krawtchouk certificates tighten every entry along a diagonal staircase of `codetables.de` bounds — closing the first two entries (`k = 4`) to exact optimality!

#theorem(title: [Two Exact Gap Closures and Ten Upper-Bound Tightenings over $FF_9$], tag: "PROVEN — EXACT Q")[
  1. *Two Exact Optimality Closures (`[31, 4]_9` and `[32, 4]_9`):*
     - For `n = 31, d = 26`, the four-integer degree-3 certificate `f = [490, 120, 14, 1]` satisfies $f(x) lt.eq 0$ for all $x in {26, dots, 31}$ and yields $|C| lt.eq 274833 \/ 49 approx 5608.84 < 9^4 = 6561$. Paired with the displayed `codetables.de` lower bound `25`, this closes the gap to exact equality *$d_9(31, 4) = 25$*.
     - For `n = 32, d = 27`, the four-integer degree-3 certificate `f = [625, 135, 15, 1]` satisfies $f(x) lt.eq 0$ for all $x in {27, dots, 32}$ and yields $|C| lt.eq 610173 \/ 125 = 4881.384 < 9^4 = 6561$. Paired with the displayed `codetables.de` lower bound `26`, this closes the gap to exact equality *$d_9(32, 4) = 26$*.
  2. *Ten Further Staircase Tightenings (`k = 5..9`):* Exact integer certificates of degrees `4` through `8` establish $d_9(32, 5) lt.eq 25$, $d_9(33, 5) lt.eq 26$, $d_9(33, 6) lt.eq 25$, $d_9(34, 6) lt.eq 26$, $d_9(34, 7) lt.eq 25$, $d_9(35, 7) lt.eq 26$, $d_9(35, 8) lt.eq 25$, $d_9(36, 8) lt.eq 26$, $d_9(36, 9) lt.eq 25$, and $d_9(37, 9) lt.eq 26$ (Table 2).
]

#figure(
  booktabs_table(
    columns: (0.78fr, 0.42fr, 0.56fr, 0.6fr, 0.42fr, 1.38fr, 0.86fr, 0.68fr),
    align: (left, right, right, right, right, right, right, center),
    header: ([`[n, k]_9`], [LB], [Old UB], [*New UB*], [Deg], [Exact Bound $f(0)\/f_0$], [$9^k$], [Status]),
    [`[31, 4]`], [`25`], [`26`], [*`25`*], [`3`], [`274833/49`], [`6,561`], [*Closed*],
    [`[32, 4]`], [`26`], [`27`], [*`26`*], [`3`], [`610173/125`], [`6,561`], [*Closed*],
    [`[32, 5]`], [`24`], [`26`], [*`25`*], [`4`], [`2473497/49`], [`59,049`], [Tightened],
    [`[33, 5]`], [`25`], [`27`], [*`26`*], [`4`], [`5491557/125`], [`59,049`], [Tightened],
    [`[33, 6]`], [`23`], [`26`], [*`25`*], [`5`], [`22261473/49`], [`531,441`], [Tightened],
    [`[34, 6]`], [`24`], [`27`], [*`26`*], [`5`], [`49424013/125`], [`531,441`], [Tightened],
    [`[34, 7]`], [`23`], [`26`], [*`25`*], [`6`], [`200353257/49`], [`4,782,969`], [Tightened],
    [`[35, 7]`], [`23`], [`27`], [*`26`*], [`5`], [`27726871293/11461`], [`4,782,969`], [Tightened],
    [`[35, 8]`], [`22`], [`26`], [*`25`*], [`7`], [`1803179313/49`], [`43,046,721`], [Tightened],
    [`[36, 8]`], [`23`], [`27`], [*`26`*], [`6`], [`249541841637/11461`], [`43,046,721`], [Tightened],
    [`[36, 9]`], [`22`], [`26`], [*`25`*], [`8`], [`16228613817/49`], [`387,420,489`], [Tightened],
    [`[37, 9]`], [`23`], [`27`], [*`26`*], [`7`], [`2245876574733/11461`], [`387,420,489`], [Tightened],
  ),
  caption: [Twelve certified $FF_9$ upper-bound tightenings (`results/gf9-n31-k4-upper-d25` through `gf9-n37-k9-upper-d26`). Entries `[31, 4]_9` and `[32, 4]_9` match the displayed lower bounds (`25` and `26`), closing both gaps.],
)

#remark(title: [Compactness of Dual Certificates and Exact Shortening Propagation], tag: "STRUCTURAL NOTE")[
  Notice how the exact rational bounds along the odd-column series (`[31,4]`, `[32,5]`, `[33,6]`, `[34,7]`, `[35,8]`, `[36,9]`) scale by exact powers of `9` (`274833/49`, `2473497/49 = 9 * 274833/49`, ..., `16228613817/49 = 9^5 * 274833/49`): each step reflects exact shortening propagation ($|C'| lt.eq 9 |C|$) lifted into an explicit higher-degree standalone Krawtchouk polynomial so every table entry remains independently checkable from its own JSON file without chaining proofs.
]

= Dual Zero-Shared-Code Verification Receipts and AI Disclosure

All `15` certificate files (`18` total Delsarte certificates) in `Foundation-0/gfq-codes` (`v1.0.0 @ 9200a06be239d6cc70ec94ed82f681e75b9bc718`, `DOI: 10.5281/zenodo.24146084`) were re-verified live prior to alphaXiv submission under isolated Python (`python3 -I -B`) using both independent checkers pinned in `tools/SHA256SUMS`:
#[
#set par(justify: false)
- `tools/check_bound.py` (`sha256: 87dfe9991753d8e551aac029d29c9f1e8a7e0124a065f626d284430d6413e450`): `15/15` files (`18/18` certificates) `RC=0`;
- `tools/check_bound_independent.py` (`sha256: e36196ce6caadebe9c891a1198c9af6e3f33f476ba82ad0e06642e4a0545de18`): `15/15` files (`18/18` certificates) `RC=0`;
- `python3 -B -m unittest discover -s tests -v`: **`22/22` tests `OK`** (`18.76 s`), covering strict schema validation, duplicate-key rejection, malformed-rational rejection, equality-does-not-exclude checks, positive-value-at-$d$ rejection, and live verification of every committed certificate.
]

*Scope Boundary & Honesty:* No code constructions are claimed; all lower bounds are quoted from `codetables.de` as retrieved Oct 25–31, 2026 (`sources.json`). No submission has yet been sent to the `codetables.de` maintainer, and independent human review remains welcome.

*AI Track Disclosure (Preserving `.zenodo.json` Provenance):* Directed by `Ahraz Arifuddin` (`Foundation-0`). Researched and verified by different model families across `Gemini`, `Claude`, `Grok`, `OpenAI`, and `Muse` as recorded in `Foundation-0/gfq-codes/.zenodo.json` (`DOI: 10.5281/zenodo.24146084`). Retroactive live re-execution of all `18` certificates across both independent checkers and Typst manuscript compilation performed in Antigravity CLI (`Gemini 4 Neon (XHigh)`, Aletheia v2.0.0 Verification Nest).

= References

#set par(justify: false, hanging-indent: 1.5em, first-line-indent: 0pt)
#set text(size: 8.9pt)

Arifuddin, A. (2026). #emph[gfq-codes (`v1.0.0`): Exact Delsarte Upper-Bound Certificates over $FF_7$ and $FF_9$]. Zenodo software archive, #link("https://doi.org/10.5281/zenodo.24146084")[`DOI: 10.5281/zenodo.24146084`] (concept #link("https://doi.org/10.5281/zenodo.24146083")[`10.5281/zenodo.24146083`]); repository #link("https://github.com/Foundation-0/gfq-codes")[`github.com/Foundation-0/gfq-codes`].

Delsarte, P. (1973). _An Algebraic Approach to the Association Schemes of Coding Theory_. Philips Research Reports Supplements, No. 10.

Grassl, M. (2007). _Bounds on the minimum distance of linear codes and quantum codes_. Online table, #link("https://www.codetables.de/")[`https://www.codetables.de/`] (entries retrieved October 25–31, 2026).

MacWilliams, F. J., & Sloane, N. J. A. (1977). _The Theory of Error-Correcting Codes_. North-Holland, Amsterdam.
