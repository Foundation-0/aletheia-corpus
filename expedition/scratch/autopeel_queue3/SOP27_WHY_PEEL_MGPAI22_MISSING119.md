# SOP-27 | Excess 16 and three affine primes

T⁰ — mgpai22_upper_missing119_receipt.txt, verify_upper_missing119.py, UPPER_MISSING119_CERT.json and the m=16 branch of mgpai22_polycube_gaps/criterion (in its verifier). The upper receipt hashes the JSON before insertion of its sha256 field. Here hashes refer to final file bytes. N1 marks local deductions.

## Recursive Why-Ladder L0 → L5

**L0 · What is missing?** [N0] At n=119 the requested volume 365/3 gives excess m=6(vol−n)=16. The upper band computation concerns T from U(n)+9(n+2) to the balanced product maximum, with T=m+9(n+2). Its zero gaps at 143 and 144…1024 say nothing about this low excess. In particular 839 lies inside that n range.

**L1 · Why three tests?** Take the sibling arithmetic classifier as geometric input for n ≥ 12. It accepts m=16 if n ≡ 2 mod 4, if n+3 or n+4 splits into three factors ≥2, or if n+5 is twice a product of two factors ≥3. All subsequent equivalences are arithmetic. A new geometric classification is outside this proof.

**L2 · Why integrality?** Classes 0 and 1 mod 4 supply respectively 4 | n+4 or 4 | n+3 with quotient ≥ 2. Only class 3 survives. There n+3 is even and n+5 divisible by four. If n is 0 mod 3 then 6 | n+3. If n is 1 mod 3 then 12 | n+5 and (n+5)/2 splits as 3 times a number ≥3. Thus n ≡ 2 mod 3 and 3 | n+4.

**L3 · Why primality?** The first two triple factorizations now reduce to compositeness of A=(n+3)/2 and C=(n+4)/3 by counting prime factors with multiplicity. Write B=(n+5)/4 ≥ 5. If B=ab with 2 ≤ a ≤ b then b ≥ 3 and 2B=(2a)b. Conversely 2 times a prime cannot split with both factors ≥3. Thus rejection is equivalent to three primes.

**L4 · Why exactly 23?** [N1] All three exceed 2. Oddness gives n ≡ 3 mod 4, 7 mod 8 and 5 mod 6 respectively. Intersect to get n=24t−1. The mod 3 condition comes from integrality. Primality further excludes t ≡ 1 mod 3 since 8t+1 would be divisible by 3. The residue 23 alone is insufficient.

**L5 · Why 119?** For t=1,2,3,4 the forms (12t+1,6t+1,8t+1) have composite witnesses 9,25,25,49. At t=5 they are 61,31,41. Trial division by primes up to each square root terminates the proof. No probability enters minimality.

## Five lenses and falsifiers

**U-1 · Threshold.** [N1] On this progression the exact factor classifier has no fourth branch. Any added sufficient construction at the same m covering even one triple would contradict the classifier. The first obstruction is already 119, then 839. At 143 the third form is 49 and supplies 3·7·7. A congruence filter discarding 119 is unsound. Changing the target to m=15 would invoke the existing multiple-of-three branch and change the question.

**U-2 · Log transform.** [OPEN] Dickson predicts infinitely many. The Hardy–Littlewood heuristic for the count through x uses

    B∞ = ∏ℓ (1−νℓ/ℓ)/(1−1/ℓ)³
    B∞ ∫₁^floor((x+1)/24) dt / ∏_{a=12,6,8} log(at+1)
    leading scale (B∞/24) x/(log x)³.

**U-3 · Local factors.** [N1] ν counts forbidden residues of t. It is 0 at 2, 1 at 3, and 3 thereafter because the slopes and pair differences have no prime divisors above 3. Thus the factors at 2,3 are 8 and 9/4. For ℓ ≥ 5 the factor is 1−3/(ℓ−1)²−2/(ℓ−1)³. Admissibility follows. No finite list of prime divisors sieves away every candidate, since t a multiple of their product avoids them all. This gives no prime-producing algorithm.

**U-4 · Discrepancy.** The exact sieve and independent factor count agree. The table encloses the integral model with the rational product B₉₉₇ in [11.437357,11.437358). Bounds describe numerical integration only.

| x | observed | truncated model |
|---:|---:|---:|
| 100000 | 49 | [63.571,64.748] |
| 1000000 | 279 | [314.783,316.590] |

The omitted product lies between 329/330 and 1 by summing deficits over integers ℓ−1 ≥ 998 and integrating from 997. This correction cannot explain the full discrepancy. No statistical significance or effective asymptotic follows. For reproducibility, reduce log x via powers of 2 and sum 2 atanh y through degree 29 with y ≤ 1/3. Each of 15 floors loses less than one unit at scale 10¹² and the geometric tail 2·3⁻³¹/(31(1−1/9)) loses less than one more. Decreasing endpoint sums bound the integral on each block.

**U-5 · Antipode and Law 5.** The exact negation of “some admissible factorization” is the triple predicate on this progression. Upper bands instead intersect active intervals with tests on T+1 and T+2. Substitution of the second predicate for the first fails at 839. Neither a spectral positivity test nor an inert valuation identifies these Boolean operators.

## FUTURE_BACK_UNLOCKS

Propose to mgpai22/math a small-spectrum equivalence lemma with 119,143,839 as regression tests and a separate kernel-checked upper-cover PR. Foundation-0/math0 can reuse the CRT and prime-factor multiplicity lemmas. Foundation-0/quotient-lp-bounds has no demonstrated operator transfer. Reject any proposed cover failing the 119 truth table. The sibling certificate lists every hit through one million. [OPEN] Infinitude remains conjectural.
