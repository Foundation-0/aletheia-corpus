#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Fail-Closed Pure-Rational Cyclotomic Branch-and-Bound Obstructions for Odd Perfect Numbers, Odd Spoof Algebra, Abundancy Outlaws, and Solitary-10],
  subtitle: [Zero-Float Exact-Z/Q Refutation Trees, Square-Closure Type-B Outlaw Certification, Three-Axis Odd Spoofs, and Unconditional Solitary-10 $omega gt.eq 7$ Closure],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 23, 2026],
  track_id: "TRACK-S22B",
  novelty_grade: "N1 (Fail-Closed Pure-Z/Q Cyclotomic B&B Engine, Square-Closure Type-B Primitive & Zone-B Certificate atop N0 Number Theory)",
  oracle_class: "Exact (Pure Python 3 stdlib Z/Q, deterministic 12-base Miller-Rabin, 0 floats)",
  repository_url: none,
  zenodo_doi: none,
  certificate_sha256: "e2b9937611a97879d825b3f89c9d943dc594e48763d06b85cfdeb0ad2c8d2972",
  abstract: [
    Computational proofs in multiplicative number theory — including lower bounds on the number of distinct prime factors $omega(N)$ of an odd perfect number (OPN), abundancy outlaw certificates, and obstructions to hypothetical friends of `10` ($I(10) = 9\/5$) — are vulnerable to silent unsoundness when branch-and-bound prime tables are exhausted, unfactored composite cofactors escape pruning, or squarefree hypotheses are omitted in parity-forced divisibility lemmas. We present a standalone, zero-float, zero-dependency pure-Python certificate engine (`Track S22b`) operating exclusively over $ZZ$ and $QQ$ (`fractions.Fraction`) with deterministic 12-base Miller-Rabin (provably exact below $3.317 times 10^24$) and explicit fail-closed completeness guards (`PRIME_TABLE_EXHAUSTED` and `UNFACTORED_COFACTOR`).

    Calibrated on `8/8` planted odd positive controls across $omega in {1, 2, 3, 4}$, the engine certifies: (1) Euler-Touchard congruences over $ZZ\/36 ZZ$, `40/40` exact cyclotomic factor-chain identities $sigma(q^a) = product_(d | (a+1), d>1) Phi_d (q)$, unconditional OPN refutation $omega(N) gt.eq 5$ (`928` nodes, `0` fall-offs), and $3 divides.not N arrow.r.double omega(N) gt.eq 8$ (`47` nodes plus exact ceilings `17017/9216` and `323323/165888 < 2`); (2) exact odd spoof algebra spanning all three failure axes — Descartes 1638 (`primality`), Voight 2003 (`positivity`), and Andersen-Byrnes-Nielsen (`positivity` + `distinctness`, whose true integer `101,411,037` is genuinely *deficient* with defect `-8,595,132`); (3) all `18` Greening solitary numbers in $1 lt.eq n lt.eq 30$, `5` friendly clubs, and `11` unconditional abundancy outlaws (`8` Type A + `3` non-trivial odd-parity Type B `49/33, 50/33, 73/51`) certified via the exact *square-closure* $b_"sq" = product_(p^(e_p) parallel b) p^(2 ceil(e_p \/ 2))$ (preventing false certification of non-squarefree friends such as `247/147 = I(441)`); and (4) open-frontier obstructions for `5/3` ($omega gt.eq 4$, `77` nodes), `7/5` ($omega gt.eq 5$, `2,610` nodes), and Solitary-`10` ($m$ odd square, $3 divides.not m$, $9 | sigma(m)$, unconditional $omega(m) gt.eq 7$ in `20,226` nodes under `prime_limit = 25,000` with `0` fall-offs, and exact integer sieve `{n <= 50,000 : 5 sigma_1 (n) = 9 n} = {10}`). Dual-continent independent verification (`AUDIT-122BR3` and East-Asia `AUDIT-122BR2-DS`) passes with `0` defects, `88/88` mutation kill, `39/39` AST `BoolOp` kill, `41/41` Zone-B fuzzing, and `7,977` live `renameat2`/hardlink swaps (`0` leaks, `0` clobbers).
  ],
  epistemic_summary: [
    All underlying number-theoretic bounds and classifications are classical (`N0`: Descartes 1638, Sylvester 1888, Dickson 1913, Touchard 1953, Greening 1956, Weiner 2000, Voight 2003, Stanton-Holdener 2007, Ward 2008, Andersen-Byrnes-Nielsen); open conjectures (existence of an odd perfect number, status of `5/3`, `7/5`, and solitary status of `10`) are strictly quarantined as *OPEN*. Our contribution (`N1`) is a fail-closed, zero-float pure-$ZZ\/QQ$ cyclotomic branch-and-bound certificate engine (`odd_perfect_cyclotomic_certificate.json`, SHA-256 `6a30f9b1...`) whose completeness guards (`PRIME_TABLE_EXHAUSTED`, `UNFACTORED_COFACTOR`) and exact square-closure Type-B primitive eliminate silent search truncation and non-squarefree outlaw false positives (`247/147 = I(441)`).
  ],
)

= Introduction: Fail-Closed Arithmetic Certification in Multiplicative Number Theory

Let $sigma_1 (n) = sum_(d | n) d$ be the sum-of-divisors function and $I(n) = sigma_1 (n) \/ n in QQ_(>0)$ the abundancy index. Two integers $n != m$ are *friends* if $I(n) = I(m)$; a number with no friends is *solitary*, a rational $a\/b > 1$ absent from the image of $I$ is an *abundancy outlaw*, and an odd solution to $I(N) = 2$ is an *odd perfect number* (OPN).

Small-case branch-and-bound refutations in this domain (proving $omega(N) gt.eq 5$, $3 divides.not N arrow.r.double omega(N) gt.eq 8$, or Ward's $omega(m) gt.eq 7$ for any hypothetical friend $m != 10$ of `10`) are deceptively easy to implement unsoundly: if a prime search loop runs off the end of a finite `primes_table` without raising an error, if a composite cyclotomic cofactor escapes factorization, or if a parity-forced divisibility rule tests $b^2 | n$ without checking squarefreeness of $b$, an engine can emit a false `"refuted: true"` or false `"unconditional_outlaw: true"`. `Track S22b` constructs a zero-float pure-$ZZ\/QQ$ cyclotomic branch-and-bound and outlaw engine hardened with explicit fail-closed completeness traps and verified across two independent continents.

= Theorem 1: Euler-Touchard, Cyclotomic Chains & Fail-Closed OPN Obstructions

Any OPN takes Euler form $N = p^alpha m^2$ with odd prime $p equiv alpha equiv 1 mod 4$, $gcd(p, m) = 1$. Exhaustive enumeration over $ZZ\/36 ZZ$ certifies Touchard's (1953) congruence: $3 | N arrow.r.double N equiv 9 mod 36$, and $3 divides.not N arrow.r.double p equiv 1 mod 12$ and $N equiv 1 mod 12$. Across all `40/40` pairs $(q, a) in {3,5,7,11,13} times {1..8\}$, exact Mobius inversion certifies the cyclotomic factor-chain identity
$ sigma(q^a) = sum_(j=0)^a q^j = product_(d | (a+1), thin d > 1) Phi_d (q), $ <eq:cyclo>
which drives exact prime-propagation pruning inside `solve_abundancy_exact`.

#theorem(title: [Fail-Closed Cyclotomic B&B Refutations ($omega(N) gt.eq 5$, $3 divides.not N arrow.r.double omega(N) gt.eq 8$) & `8/8` Calibration], tag: "PROVEN — EXACT Q")[
  1. *Fail-Closed Completeness Guards:* Every prime-search loop enforces `require_ok(broke, "PRIME_TABLE_EXHAUSTED", ...)`, and every cyclotomic cofactor branch with room inside $omega$ enforces `require_ok(cof == 1, "UNFACTORED_COFACTOR", ...)`. Negative controls lock $n = 3^2 dot.c 5003^2 = 225270081$ and $n = 5 dot.c 5003^2 = 125150045$ under `prime_limit = 5000` (both raise `PRIME_TABLE_EXHAUSTED` rather than returning `refuted: true`; `prime_limit = 6000` recovers `225,270,081`), and lock composite cofactor `781 = 11 * 71` under `prime_limit = 7` (`UNFACTORED_COFACTOR`).
  2. *Exact Refutations (`0` Loop Fall-Offs):* Unconditional OPN is refuted for $omega in {1, 2, 3, 4}$ in `1 + 1 + 19 + 907 = 928` nodes (`max_table_prime = 4999`), certifying $omega(N) gt.eq 5$. For $3 divides.not N$, exact rational ceilings $product_(p in {5..17}) p\/(p-1) = 17017\/9216 < 2$ and $product_(p in {5..19}) p\/(p-1) = 323323\/165888 < 2$ eliminate $omega lt.eq 6$, while $omega = 7$ (where $676039\/331776 > 2$) is refuted in `46` nodes, certifying $3 divides.not N arrow.r.double omega(N) gt.eq 8$.
  3. *Positive-Control Calibration (`8/8`):* The identical solver recovers all `8` planted odd solutions across $omega in {1..4}$ (`9`, `45`, `117`, `225`, `325`, `5733`, `28125`, `693693`), proving zero over-pruning.
]

#figure(
  booktabs_table(
    columns: (1.35fr, 0.55fr, 0.5fr, 0.85fr, 0.9fr, 1.35fr),
    align: (left, center, center, right, right, left),
    header: ([Refutation Target], [Ratio], [$omega$], [`max_p`], [Nodes], [Certified Conclusion]),
    [Unconditional OPN], [`2`], [`1..4`], [`4,999`], [`928`], [Refuted ($arrow.r.double omega(N) gt.eq 5$)],
    [$3 divides.not N$ OPN], [`2`], [`6..7`], [`4,999`], [`47`], [Refuted ($arrow.r.double omega(N) gt.eq 8$)],
    [Weiner `5/3` (open)], [`5/3`], [`3`], [`4,999`], [`77`], [Refuted + $33\/20 < 5\/3$ ($arrow.r.double omega gt.eq 4$)],
    [Outlaw `7/5` (open)], [`7/5`], [`3..4`], [`4,999`], [`2,610`], [Refuted + $11\/8 < 7\/5$ ($arrow.r.double omega gt.eq 5$)],
    [*Solitary-`10` (open)*], [`9/5`], [`4..6`], [*`24,989`*], [*`20,226`*], [*Unconditional $omega(m) gt.eq 7$ (`0` fall-offs)*],
  ),
  caption: [Summary of fail-closed pure-$ZZ\/QQ$ cyclotomic branch-and-bound refutations in `Track S22b` (`0` loop fall-offs across all runs).],
)

= Theorem 2: Exact Odd Spoof Algebra Across All Three Failure Axes

Relaxing prime-factorization axioms to formal multiplicative evaluation $tilde(sigma)(product_i b_i^(e_i)) = product_i sum_(j=0)^(e_i) b_i^j$ yields exact odd spoof perfect numbers $tilde(sigma)(N) = 2 N$ spanning all three structural failure axes (`primality`, `positivity`, `distinctness`):

#figure(
  booktabs_table(
    columns: (1.15fr, 1.45fr, 0.95fr, 1.0fr, 1.05fr),
    align: (left, left, right, center, left),
    header: ([Spoof], [Formal Factorization], [Value $N$], [Failure Axes], [True $I(|N|) - 2$]),
    [Descartes (1638)], [$3^2 dot.c 7^2 dot.c 11^2 dot.c 13^2 dot.c 22021^1$], [`198,585,576,189`], [`primality`], [`+1600/11011` (Abund.)],
    [Voight (2003)], [$3^4 dot.c 7^2 dot.c 11^2 dot.c 19^2 dot.c (-127)^1$], [`-22,017,975,903`], [`positivity`], [`+2/63` (Abund.)],
    [Andersen-Byrnes-Nielsen], [$3^2 dot.c 7^2 dot.c 7^2 dot.c (-19)^2 dot.c 13^1$], [`+101,411,037`], [`positivity`, `distinct.`], [*`-31484/371469` (Defic.)*],
  ),
  caption: [Certified odd spoofs across all three factorization-axiom failure axes (`Track S22b`); true underlying integers lie on *both* sides of $I = 2$ (Andersen-Byrnes-Nielsen has true defect `-8,595,132`).],
)

= Theorem 3: Square-Closure Abundancy Outlaws & Solitary-`10` Obstructions

== Exact Square-Closure Repair for Type-B Abundancy Outlaws

Across $1 lt.eq n lt.eq 30$, Greening's criterion ($gcd(n, sigma_1 (n)) = 1$) certifies all `18` solitary integers, paired with `5/5` exact friendly clubs (`I = 2, 12/5, 7/3, 5/2, 93/40`) and `8` Type-A Stanton-Holdener denominator-overshoot outlaws (`5/4, 7/6, 11/6, 9/8, 11/8, 13/8, 11/9, 17/10` where $I(b) > a\/b$).

For Type-B ratios with $I(b) < a\/b < I(2 b)$ and odd $b$, parity forces every prime $p | b$ to appear with even exponent in any solution $n$. Crucially, during independent East-Asia verification (`AUDIT-122BR2-DS`), testing `certify_type_b_odd_square_outlaw(247, 147)` caught that requiring $I(b^2) > a\/b$ is *unsound* for non-squarefree denominators: $147 = 3 dot.c 7^2$ only forces $3^2 dot.c 7^2 = 441 | n$, not $147^2 | n$, and indeed $I(441) = 741\/441 = 247\/147$ is an exact friend!

#theorem(title: [Exact Square-Closure Type-B Outlaw Criterion & Three Unconditional Outlaws], tag: "PROVEN — EXACT Q")[
  When $b$ is odd, $gcd(a, b) = 1$, $I(b) < a\/b < I(2 b)$, and parity forces every prime $p | b$ to occur with even exponent in $n$ (either $a$ odd, or $v_2 (a) = 1$ with all $p | b$ satisfying $p equiv 3 mod 4$), any solution $n$ is divisible by the exact *square-closure*
  $ b_"sq" := product_(p^(e_p) parallel b) p^(2 ceil(e_p \/ 2)) = product_(p^(e_p) parallel b) p^(e_p + (e_p mod 2)) $ <eq:bsq>
  (which equals $b^2$ if and only if $b$ is squarefree). Whenever $I(b_"sq") > a\/b$, $a\/b$ is unconditionally an outlaw:
  - *`49/33`:* $b_"sq" (33) = 1089$, $I(1089) = 1729\/1089 > 49\/33$ (overshoot `112/1089`).
  - *`50/33`:* $v_2 (50) = 1$ and $3, 11 equiv 3 mod 4$, $I(1089) = 1729\/1089 > 50\/33$ (overshoot `79/1089`).
  - *`73/51`:* $b_"sq" (51) = 2601$, $I(2601) = 3991\/2601 > 73\/51$ (overshoot `268/2601`).
  - *Non-Squarefree Controls:* `(247, 147)` ($b_"sq" (147) = 441$, $I(441) = 247\/147$) fails closed (`OUTLAW_B_SQ_NO_OVERSHOOT`), while `(241, 147)` certifies via $I(441) = 247\/147 > 241\/147$ (overshoot `2/49`).
]

== Open-Frontier Obstructions: `5/3`, `7/5`, and Unconditional Solitary-`10` ($omega(m) gt.eq 7$)

#proposition(title: [Certified Obstructions for `5/3`, `7/5`, and Hypothetical Friends of `10` ($I(10) = 9\/5$)], tag: "PROVEN — EXACT Q")[
  1. *Weiner `5/3` (Open):* Any solution $n$ is an odd square with $3^2 | n$, $2, 5, 7 divides.not n$ ($I(6)=2, I(225)=403\/225, I(441)=247\/147 > 5\/3$), elementary product $33\/20 < 5\/3$ eliminates $omega lt.eq 2$, and `solve_abundancy_exact` refutes $omega = 3$ in `77` nodes ($arrow.r.double omega(n) gt.eq 4$).
  2. *Conjectured Outlaw `7/5` (Open):* Any solution $n$ is an odd square with $5^2 | n$, $2, 3, 7 divides.not n$ ($op("ord")_7 (5) = 6$ even), elementary product $11\/8 < 7\/5$ eliminates $omega lt.eq 2$, and B&B refutes $omega in {3, 4}$ in `27 + 2,583` nodes ($arrow.r.double omega(n) gt.eq 5$).
  3. *Solitary-`10` (Open):* Any friend $m != 10$ with $I(m) = 9\/5$ is an odd square with $5^2 | m$, $3 divides.not m$ (since $I(3^4 5^2) = 3751\/2025$, $I(3^2 5^4) = 10153\/5625$, and $I(3^2 5^2 13^2) = 1891\/975$ all exceed $9\/5$), and $v_3 (sigma(m)) = 2$ (with $sigma(p^(2 a)) equiv 1 mod 3$ for $p equiv 2 mod 3$). Elementary product $1001\/576 < 9\/5$ eliminates $omega lt.eq 4$; B&B refutes $k = 4$ (`1` node), $k = 5$ (`8` nodes), and $k = 6$ unconditionally in `20,217` nodes under `prime_limit = 25,000` (`max_table_prime = 24,989 > 20,736` on the critical `{5,7,11,13,29}` branch, `0` fall-offs), certifying *$omega(m) gt.eq 7$*, paired with an exact divisor-sum sieve certifying `{1 <= n <= 50,000 : 5 sigma_1 (n) = 9 n} = {10}`.
]

= Dual-Continent Verification Receipts

#set par(justify: false)
`Track S22b` R3 passed independent verification across two verification continents (`@verifier-2` `#1390` `AUDIT-122BR2`, East-Asia zero-shared-code `DeepSeek v4.1 Flash` `AUDIT-122BR2-DS`, and `@verifier-2` `#1420` `AUDIT-122BR3`, `0` remaining defects):
- *Frozen Canonical Certificate (`odd_perfect_cyclotomic_certificate.json`):* File SHA-256 `6a30f9b113108dec0db2e11f70530a38237602e7daeae79b29b8d2e116f4a089` (`payload_sha256: f6e98999...`, `certificate_sha256: e2b99376...`), bit-identical across R2-R3 and all 5 isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -I -B`).
- *Mutation, Fuzzing & Live Races:* Live `aletheia v2.0.0 mutate --guards require_ok` `88/88` (`34/34` audit + `54/54` oracle, `100.0%`, `0` survivors); exhaustive AST `BoolOp` `39/39` (`100.0%`); `S19c` Zone-B fuzzer `41/41`; live concurrent `renameat2(RENAME_EXCHANGE)` (`7,977` swaps, `0` leaks, `0` clobbers) and `os.link` atomic `os.replace` hardlink races (`492` `@verifier-2` + `500` `DeepSeek` swaps, `0` clobbers, `0` leftover temps); `audit-check PASS` (`0` bare asserts, `0` floats, `0` leaks).
#set par(justify: true)

= References
#set par(justify: false)
- L. E. Dickson (1913), _Finiteness of the odd perfect and primitive abundant numbers with n distinct prime factors_, Amer. J. Math. 35, 413-422.
- M. G. Greening (1956), _Problem E1176_, Amer. Math. Monthly 63, 496.
- P. Ochem & M. Rao (2012), _Odd perfect numbers are greater than $10^1500$_, Math. Comp. 81, 1869-1877; P. P. Nielsen (2015), _Odd perfect numbers, Diophantine equations, and upper bounds_, Math. Comp. 84, 2549-2567.
- C. W. Stanton & J. A. Holdener (2007), _Abundancy 'outlaws' of the form (sigma(N)+t)/N_, J. Integer Seq. 10, Article 07.9.6.
- J. J. Sylvester (1888), _Sur les nombres dits de Hamilton / Sur les nombres parfaits_, C. R. Acad. Sci. Paris 106.
- J. Touchard (1953), _On prime numbers and perfect numbers_, Scripta Math. 19, 35-39.
- J. Voight (2003), _On the nonexistence of odd perfect numbers_, MASS Selecta, AMS, 293-300.
- J. Ward (2008), _Does ten have a friend?_, Int. J. Math. Comput. Sci. 3, 153-158.
- P. A. Weiner (2000), _The abundancy ratio, a measure of perfection_, Math. Mag. 73, 307-310.
