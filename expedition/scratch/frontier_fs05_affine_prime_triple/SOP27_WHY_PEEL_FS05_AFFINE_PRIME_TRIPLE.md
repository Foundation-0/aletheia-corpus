# SOP-27 | FS-05 — Excess 16 and the affine prime triple (6t+1, 8t+1, 12t+1)

T⁰ primary sources (read this wave):
- `scratch/corpus_recursion_4m/FRONTIER_TARGETS_RANKED.json` (FS-05, rank 5, mode C, B4).
- `scratch/corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md` Part 1 #6 (lines 238–252).
- `scratch/autopeel_queue3/SOP27_WHY_PEEL_MGPAI22_MISSING119.md` (prior peel, L0–L5 + U-1..U-5).
- `scratch/mgpai22_upper_missing119/verify_upper_missing119.py` + `UPPER_MISSING119_CERT.json`
  (747 checks, 0 failures; excess-16 identity, sweep 12..100000 → 49 exceptions, first 119, 839).
- Geometric manuscript: `mgpai22/math` `missing-119` (README, REVIEW, `checks/examples.py`,
  `lean/MissingVolume.lean` `Parameters`/`Exceptional`/`parameter_iff`), Kurz arXiv:2612.18485v1
  Part II §II.6 Conjecture 3.

New this wave: exact `parameter_iff` sweep to 10^6 (0 mismatches, 279 exceptions); exact local
densities and admissibility proof; exact rational singular series with certified tail; the
not-Carmichael (6t+1 prime) Korselt obstruction; exact counts t≤10^6 = 3556 and research extension t≤10^7 =
22940 (n≤10^8 = 11234); rigorous fixed-point Darboux Bateman–Horn bounds (zero floats).
Verifier `verify_fs05_affine_prime_triple.py` (50 checks, 0 failures, 3× −I byte-identical,
~5.7 s) + `FS05_AFFINE_PRIME_TRIPLE_CERT.json`; extension `research_sieve_extension.py`
+ `FS05_RESEARCH_EXTENSION_1E7.json` (243.8 MiB, 3.3 s).

Law-4 scope tags: **[UC]** unconditionally proved here (exact algebra / number theory / finite
computation); **[MS]** the geometric bridge is a manuscript result, cited not re-proved;
**[COND]** conditional analytic heuristic (Dickson / Bateman–Horn / Hardy–Littlewood).

## Recursive Why-Ladder L0 → L5

**L0 · What is missing? [N0] [MS]** For a face-connected union P of n axis-parallel unit lattice
cubes write m = 6(vol(conv P) − n) ∈ Z≥0 (the sixfold excess). The manuscript claims: for every
n ≥ 12, m = 16 is absent from the hull-volume spectrum exactly when (n+3)/2, (n+5)/4, (n+4)/3 are
all prime integers. At n = 119 the primes are 61, 31, 41 and the proposed hull volume is 365/3,
since 6(365/3 − 119) = 16 exactly. This contradicts the first assertion of Kurz Conj. 3. The
geometric lower bounds (missing-side count, total variation) and the realization of the five box
families are manuscript / partially-formalized results; the arithmetic core `parameter_iff` is
kernel-checked. We take the geometric classifier as cited input and prove everything arithmetic.

**L1 · Why three tests? [N1] [UC]** Strip the geometry. The arithmetic construction predicate
`Parameters(n)` (Lean `MissingVolume.lean`, five disjuncts) is
  (n+4 = 4h, h≥4) ∨ (n+6 = 4h, h≥5) ∨ (n+3 = 2ab, a≥2,b≥3) ∨ (n+5 = 2ab, a,b≥3) ∨ (n+4 = 3ab, a,b≥3).
For n ≥ 12 the first two disjuncts cover every even n (classes 0,2 mod 4). For odd n they die;
writing A=(n+3)/2, B=(n+5)/4, C=(n+4)/3, the third disjunct holds iff A is composite (A≥8), the
fourth iff B is composite (B≥5, using 2B=uv with u,v≥3 ⟺ B composite), the fifth iff C is
composite in the surviving class (C odd). Hence `¬Parameters(n) ⟺ A,B,C all prime` — exactly
`Exceptional(n)`. This is the kernel-checked `parameter_iff : Parameters n ↔ ¬ Exceptional n`.
Verified exhaustively here on [12, 10^6]: 0 mismatches, 279 exceptional n.

**L2 · Why the progression n = 24t−1? [N1] [UC]** Integrality of C = (n+4)/3 forces n ≡ 2 mod 3. Primality with A,B,C > 2 forces A odd (n≡3 mod 4),
B odd (n≡7 mod 8), C odd (n≡5 mod 6). CRT gives n ≡ 23 mod 24, i.e. n = 24t−1, and then
  A = (n+3)/2 = 12t+1,  B = (n+5)/4 = 6t+1,  C = (n+4)/3 = 8t+1.
Primality further excludes t ≡ 1 mod 3 (8t+1 ≡ 2t+1 ≡ 0 mod 3). The single class 23 mod 24 is
necessary but not sufficient; the mod-3 sieve on t is the first refinement. Exact identities
n+3 = 2(12t+1), n+4 = 3(8t+1), n+5 = 4(6t+1) are checked as integer polynomials.

**L3 · Why admissible — no congruence kills the triple? [N1] [UC]** Let ν_p be the number of
forbidden residues of t mod p. Direct root count: ν_2 = 0 (all three forms odd); ν_3 = 1 (only
8t+1 vanishes, at t≡1); for p ≥ 5 the slopes 6,8,12 are invertible and the roots −1/6, −1/8, −1/12
are pairwise distinct because p ∤ (6−8)(6−12)(8−12) = −48 (only 2,3 divide 48), so ν_p = 3.
Thus ν_p < p for every prime: admissible. Verified directly for all 9592 primes p ≤ 100000.
General theorem: ANY triple (at+1, bt+1, ct+1) with positive slopes is admissible, because t=0 is
never a root (constant term 1), giving ν_2 ≤ 1, ν_3 ≤ 2, and ν_p ≤ 3 < p for p ≥ 5. The boundary
is sharp: (2t+1, 2t+3, 2t+5) has ν_3 = 3 and is inadmissible (one of three consecutive odd numbers
is always divisible by 3). No finite set of primes sieves away every t (t a multiple of their
product avoids them all), so admissibility gives no prime-producing algorithm.

**L4 · Why this is NOT a Carmichael/Chernick family? [N1] [UC]** Expand
  n = (6t+1)(8t+1)(12t+1) = 576t³ + 216t² + 26t + 1,  n−1 = 2t(288t² + 108t + 13).
For every t ≥ 1, 6t | n−1 would need 3 | Q with Q = 288t²+108t+13, but Q ≡ 1 (mod 3); likewise
Q ≡ 1 (mod 4) rules out 8t | n−1 and 12t | n−1. Hence, by Korselt at p = 6t+1, **the product is
not Carmichael whenever 6t+1 is prime — in particular on the whole prime-triple locus.** (For t
with 6t+1 composite the Korselt argument does not apply and no claim is made.) It is a consecutive-shift box-factorization
family (n+3, n+4, n+5 = 2,3,4 times the three primes), with Egyptian-fraction shadow
1/6 + 1/8 + 1/12 = 3/8 and σ(n)/n = ∏(1+1/p) → 1. Contrast Chernick's (6t+1)(12t+1)(18t+1), which
satisfies Korselt at all three primes whenever they are prime (verified t ≤ 2000): that family IS
Carmichael-when-prime. The mod-3 obstruction is the exact operator separating (6,8,12) from
(6,12,18). Checked: none of 6t, 8t, 12t divides n−1 for t ≤ 2000; Chernick Korselt holds for all prime triples t ≤ 2000.

**L5 · Why 119, and what is bedrock? [N0/N1] [UC] + [COND]** t = 1,2,3,4 give composite witnesses
9 = 8·1+1, 25 = 12·2+1, 25 = 8·3+1, 49 = 12·4+1; t = 5 gives (61,31,41), all prime → n = 119 is the
first gap, n = 839 (t = 35) the second; n = 143 is NOT a gap ((143+4)/3 = 49 = 7²). Trial division
to each square root terminates minimality — no probability enters. Exact counts (this wave):
t ≤ 10^6 → 3556; n ≤ 10^5 → 49, n ≤ 10^6 → 279 (match T⁰); research extension t ≤ 10^7 → 22940,
n ≤ 10^7 → 1767, n ≤ 10^8 → 11234. Singular series S = ∏_p (1−ν_p/p)/(1−1/p)³ = 8·(9/4)·∏_{p≥5}
p²(p−3)/(p−1)³; exact rational partial product to p ≤ 100000 with certified tail gives
S ∈ [11.432678904385404, 11.433021899615659] (the older 11.4374 was the p ≤ 997 partial product,
consistent: partial products decrease to S∞ ≈ 11.4329943). The Bateman–Horn / Hardy–Littlewood
prediction S·∫_1^T dt/(ln(6t+1)ln(8t+1)ln(12t+1)) is bounded rigorously by fixed-point integer
Darboux sums (zero floats); observed/predicted ratio intervals 0.33–0.48 (T=10), 0.82–0.83 (10^4),
0.956–0.960 (10^5), 0.995–0.998 (10^6), 0.9989–1.0014 (10^7). **[COND]** Infinitude of t with all three prime is a specialization
of Dickson's conjecture (1904) / Bateman–Horn (1962); the HL asymptotic count is likewise
conditional. No unconditional infinitude or effective asymptotic is claimed.

**BEDROCK_MARKER: YES.** The ladder bottoms out at a classical admissible prime-tuple conjecture.
The arithmetic equivalence, the progression, admissibility, the exact local densities, the
not-Carmichael obstruction, the singular series with certified tail, and all finite counts are
unconditionally proved; the only remaining question (infinitude / asymptotic) is a named open
problem beyond current mathematics. Nothing deeper is reachable this wave.

## Five Neighbor Excavation lenses (LPI-95 U-1..U-5)

**U-1 · Exact general-excess E classification.** The m=16 classifier is the only one present in
T⁰; the general-m geometric classifier is NOT in our primary sources (Kurz Conj. 1–2 m=11/13
clauses are noted open). Honest scope: we classify (a) the full m=16 arithmetic dichotomy
[UC], and (b) the admissibility of every (at+1,bt+1,ct+1) template [UC]. We do NOT claim a
general-E polycube classification. For E = 2,4,...,32 the reduced triple shape depends on the
geometric classifier; deriving it is future work. What is universal: no (+1,+1,+1) triple has a
congruence obstruction, so any excess whose arithmetic skeleton reduces to such a triple is
admissible and its infinitude is a Dickson-type [COND] question, never killed by residues.

**U-2 · Dual congruence obstructions.** The lower-spectrum obstruction is the Boolean predicate
"n≡23 mod24 ∧ triple prime"; the upper-spectrum cover instead tests active bands against T+1, T+2.
These are different operators (prior peel U-5): substituting the upper predicate for the lower
fails at 839. A congruence filter discarding 119 is unsound (119 is a genuine gap). The mod-3
refinement t≢1 mod3 is the only extra residue constraint beyond 23 mod24; neither a spectral
positivity test nor an inert valuation identifies these Boolean operators.

**U-3 · k-tuple / higher-dimensional hypercube excess.** The admissibility argument generalizes:
for k forms (a_i t+1), ν_p ≤ k, so primes p > k never obstruct; only p ≤ k can, and the +1 constant
term caps ν_2 ≤ 1, ν_3 ≤ 2. A d-dimensional polycube/hypercube excess producing a longer affine
tuple inherits the same local-density machinery; its infinitude is a generalized Dickson /
Bateman–Horn [COND] prediction with singular series ∏_p (1−ν_p/p)/(1−1/p)^k. The exact ν_p and
the certified tail bound transfer verbatim.

**U-4 · Operator transfer to Korselt / Carmichael / Egyptian-fraction / divisor equations.**
Exact transfers proved: box-factorization (n+3,n+4,n+5 = 2,3,4 × primes) [UC]; Egyptian shadow
1/6+1/8+1/12 = 3/8 [UC]; divisor-sum σ(n)/n = ∏(1+1/p) → 1 [UC]. Exact NON-transfer: the product is
not Carmichael whenever 6t+1 is prime (mod-3 Korselt obstruction) [UC], unlike Chernick (6,12,18). No Frobenius or
Carmichael operator carries over; the distinction is sharp and witnessed by the residue 1 mod 3.

**U-5 · Minimal obstructions / counterexamples.** Minimal gap 119 (t=5); 143 separated by 49=7²;
second gap 839 (t=35). Adversarial controls (6, all rejected by the verifier): excess 16→15;
t=4 claimed all-prime (25,33,49 composite); ν_3→0; first exception 119→143; Korselt 6t|n−1 at t=5;
product expansion 576→577. The not-Carmichael result is itself a genuine obstruction distinguishing
this family from the Chernick family. Any proposed cover or filter failing the 119 truth table is
rejected.

## FUTURE_BACK_UNLOCKS (summary; see companion file)

Infinitude [COND] remains the named open target. Unconditional back-unlocks: the admissibility
theorem for all (+1)-triples; the not-Carmichael mod-3 obstruction; the exact singular series
with certified tail; the fixed-point Darboux machinery (reusable for any affine prime tuple);
the parameter_iff regression suite (119/143/839). General-E geometric classification and the
m=11/13 Kurz clauses stay open.

## Cross-architecture audit (this wave)

Independent re-derivation confirmed L0–L5. Fixes applied to the draft: (1) the `parameter_iff`
sweep now tests the five Lean `Parameters` disjuncts literally (divisor enumeration) instead of
the "A composite / n even" shortcuts that presupposed L1; (2) the Darboux partition no longer uses
`math.log`/`round` (the file now has genuinely zero floats); (3) the Carmichael statement is scoped
to t with 6t+1 prime (Korselt needs a prime factor), with the mod-4 companion added; (4) the
heuristic 10^7 Bateman–Horn ratio is reported (0.9989–1.0014), never gated. Counts 3556 / 22940 /
49 / 279 / 1767 / 11234 reproduced by an independent odd-only sieve. Six source mutations all
rejected (rc=1). 3-mode −I parity byte-identical; 0 bare asserts; stdlib only.
