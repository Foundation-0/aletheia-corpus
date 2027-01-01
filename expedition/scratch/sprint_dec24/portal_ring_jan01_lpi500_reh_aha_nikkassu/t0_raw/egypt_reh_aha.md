# LPI-500 phase-1 raw notes — Rhind recto, aha, hekat, MMP 14, seked

Exact checks live in `t0_raw/egypt_operators.py` (stdlib `Fraction` only). Every attested sum below was re-added in that script. Modern searches are labeled modern.

RAG, read-only: node `tradition:T5_ancient_egypt_unit_fractions_frustum` says the recto "strictly beat[s] greedy Sylvester on max-denominator and term-count norms" and that seked is "5.5 palms/cubit (14/11)". Both clauses fail the counts below.

Sources for the tables: Chace 1927–29 and Peet 1923 for the Rhind recto and problems 24–29, 47, 56–60; Struve 1930 for Moscow problem 14; Glanville 1927 for the leather roll. Ahmes's colophon says the Rhind copy was taken from a Middle Kingdom original (Nimaatre). The Lahun table UC 32159 is the older parallel of the same 2/n decompositions (Imhausen). The recto is a copied table.

## 1. Bare operator of the recto

For odd n, a row 2/n = Σ 1/d_i with distinct d_i has certificate

- L = lcm(d_i), and in every row L is a multiple of n
- m = L/n
- parts p_i = L/d_i
- Σ p_i = 2m, and each p_i divides L = n·m

So 2/n = Σ p_i / (n m). The red numerals in the papyrus are this check, written out as a multiplication of the proposed parts by n. Choosing m is not a line of the papyrus. On the 50 attested rows the recovered m is always {2,3,5,7}-smooth. Largest m is 60, on n=73, parts (73, 20, 15, 12).

The output denominator d_i = n m / p_i still carries the odd primes of n. The code is not an element of Z[1/60]. Witness: 2/13 = 1/8 + 1/52 + 1/104, m=8, parts (13, 2, 1). The prime 13 survives in the denominators. A Babylonian igi reciprocal exists only when n is 5-smooth, so 1/13 has no finite sexagesimal expansion. The shared habit is "pick a smooth multiplier." The rings are different.

### What the 50 rows actually do

Greedy (Sylvester / Fibonacci, and independently the Engel expansion) on 2/n, n odd, is the closed form

2/n = 1/((n+1)/2) + 1/(n(n+1)/2)

and it always stops at two terms. Max denominator n(n+1)/2 is quadratic. At n=101 it is 5151 (13 bits). There is no doubly exponential growth on numerator 2. The same algorithm on a larger numerator does blow up: 4/97 has 4 terms and a 41-bit max denominator; 5/121 has 5 terms and an 81-bit max denominator (1.53×10^24). That blow-up is real and it is not the phenomenon inside the recto.

| | terms, mean | max denom, median | max denom, worst |
| --- | --- | --- | --- |
| attested recto | 2.58 (29×2, 13×3, 8×4) | 186 | 890 (n=89) |
| greedy | 2.00 | 1431 | 5151 |
| minimal max, ≤4 distinct terms | 2.84 | 138 | 606 |
| minimal-max 2-term only (Farey end) | 2 | — | 5151 (every prime) |
| even-first then greedy (CF variant) | — | — | 9196252 |

Attested versus greedy, by max denominator:

- strictly smaller on 44/50
- equal on 5/50, and those five rows are the greedy row itself: n = 3, 5, 7, 11, 23
- larger on 1/50: n=13, attested 1/8+1/52+1/104 (max 104) against greedy 1/7+1/91 (max 91)

Median ratio of the two maxima is 5.5. Mean of log2 of that ratio is 2.39 bits. Sum of bit-lengths of the maxima: 394 (recto) against 512 (greedy). At n=101 the ratio is exactly 5151/606 = 8.5, and that four-term row is minimal-max.

Term count goes the other way. Greedy uses fewer terms on every row that the recto splits into three or four. The recto does not beat greedy on a term-count norm.

The minimal-max search (modern, ≤4 distinct unit fractions) beats the attested max on 29/50 rows and ties it on 21/50. Its mean term count is 2.84 and its worst max is 606. Those two figures match the "smooth auxiliary" summary that was posted from the cross-family lab. They describe the modern search. They do not describe the papyrus: the papyrus mean is 2.58 and the papyrus worst is 890.

### Rows the papyrus itself can generate

RMP 61B states 2/(3k) = 1/(2k) + 1/(6k). All 17 recto rows with 3|n match it. It is the n=3 row scaled by k. It is not minimal-max. The balanced two-term split is shorter in the maximum on n = 15, 21, 45, 63, 75, 99. Example: 2/15 is written 1/10+1/30 (max 30); 1/12+1/20 also equals 2/15 (max 20).

Four further rows are a smaller recto row scaled by an integer, and each loses to a fresh split:

- 2/49 = (1/7)·(2/7) → max 196, against a 3-term max 147
- 2/55 = (1/5)·(2/11) → max 330, against 1/40+1/88 (max 88)
- 2/77 = (1/11)·(2/7) → max 308, against 1/63+1/99 (max 99)
- 2/95 = (1/5)·(2/19) → 1/60+1/380+1/570 (max 570), against the pair identity 1/60+1/228 (max 228)

The pair identity 2/(p q) = 1/(p k)+1/(q k), k=(p+q)/2, is what the recto uses for 2/35 = 1/30+1/42 and 2/91 = 1/70+1/130. Both are minimal-max. The four scaled rows above show that table-reuse and fresh splitting both occur, and table-reuse is the one that inflates the maximum.

The four-term identity 2/n = 1/n + 1/(2n) + 1/(3n) + 1/(6n) is the n=101 row (m=6, parts 6+3+2+1). The same identity gives max 6n. On n=89 that is 534, and the recto instead writes a four-term row of max 890. The table is not running one global minimizer.

Even-preference continued-fraction splitting (take the next even denominator when the greedy first term is odd, then finish by greedy) matches the recto 5 times and reaches a max denominator of 9196252. It is a bad reconstruction.

33/50 rows have every denominator even. n=5, 65, 85 and others keep an odd first term. Evenness is a tendency inside the table, not a law the table obeys.

Sylvester's algorithm is a nineteenth-century procedure. Nothing in the comparison is a claim about what a scribe refused.

## 2. Sparse sums against dyadic grids and FP8 E4M3

Three different budgets, all measured.

**Equal term count, unit-fraction sums, every denominator ≤ 2^8.** Half-gap L∞ on [0,1]:

| terms | dyadic codes / L∞ | 5-smooth codes / L∞ | 7-smooth codes / L∞ |
| --- | --- | --- | --- |
| 1 | 9 / 0.25 | 52 / 0.25 | 77 / 0.25 |
| 2 | 37 / 0.125 | 1327 / 0.0833 | 2927 / 0.0833 |
| 3 | 93 / 0.0625 | 22150 / 0.0208 | 73225 / 0.0119 |

A single unit fraction cannot land inside (1/2, 1], so r=1 ties at 1/4 whatever the primes are. At r=2 and r=3 the smooth sums have the smaller gap, and they have one to two orders of magnitude more codewords. Naming a 5-smooth denominator ≤ 256 costs log2(51) ≈ 5.7 bits and a multiply. Naming a dyadic shift ≤ 2^8 costs 3 bits and a wire. Three smooth terms are about 17 index-bits; those bits buy six dyadic shifts, and six shifts inside 8 bits sit on top of an 8-bit dyadic grid whose half-ulp is 2^{-9} ≈ 0.00195, under the 0.0208 of the 3-term 5-smooth sum.

**Equal codebook size on [1/2, 1], 5-smooth multiples k/s against a uniform grid and against a pure power-of-two grid.**

| denom cap | levels | bits | S5 L∞ | S5 / uniform | S5 / dyadic 2^B |
| --- | --- | --- | --- | --- | --- |
| 12 | 16 | 4.00 | 4.167e-2 | 2.50× | 2.67× |
| 24 | 35 | 5.13 | 2.083e-2 | 2.83× | 2.67× |
| 30 | 58 | 5.86 | 1.667e-2 | 3.80× | 2.13× |
| 60 | 127 | 6.99 | 8.333e-3 | 4.20× | 2.13× |

Direction agrees with the cross-family lab. The cap-12 factor against the 16-level dyadic grid is 2.67, not 2.50. The 2.50 figure is the factor against the matched-cardinality uniform grid. At cap 60 the uniform-grid factor is 4.20.

**OCP E4M3 (exp 15, mantissa 7 = NaN; max finite 448).** Positives inside [0,1]: 57 values, half-gap L∞ = 1/32 = 0.03125. Sums of two of them (2-slice) inside [0,1]: 449 values, L∞ = 1/512 ≈ 0.001953. Absolute residuals of the one-slice grid: 1/3 → 1.04e-2, 1/5 → 3.1e-3, 1/7 → 2.2e-3, 1/10 → 1.6e-3, 2/13 → 2.4e-3. Two-slice cuts those by roughly an order of magnitude and still misses zero. The recto writes each of those rationals with error 0.

Reading: on a uniform bit budget the dyadic grid and the 2-slice E4M3 grid are the tighter quantizers. The recto wins on the rationals whose denominators it was built to double, because the representation is exact. That is a different job from weight quantization.

## 3. 4/n and modular covers

The same certificate with target 4m instead of 2m is a three-term expansion of 4/n. Three identities check out for every n in 2..300 that they claim:

- If 3|n, n=3k, auxiliary m=4 is constant: 4/n = 1/k + 1/(4k) + 1/(12k). Parts (12, 3, 1) sum to 16.
- If n≡2 (mod 3), auxiliary m=(n+1)/3: 4/n = 1/n + 1/m + 1/(n m). Parts (m, n, 1) sum to 4m, and each divides n m.
- If n≡3 (mod 4), m=(n+1)/4 and one application of 1/t = 1/(t+1)+1/(t(t+1)) produces three terms. The last denominator is quadratic.

These leave exactly n≡1 (mod 12). In 2..300 that is 24 numbers, and their residues mod 24 are only 1 and 13. A separate search still finds a three-term expansion for each of them (distinct denominators). On the odd n≤101, some auxiliary m≤40 always exists; the median m is 4; the worst max denominator in that search is 2716 (n=97). The n=49 certificate found at m=4 repeats a part (1/28+1/28+1/98). Repeats are allowed in the 1948 conjecture and forbidden in the recto. A distinct triple for n=49 exists by the other search.

Mordell (1967) showed that a polynomial identity for a whole residue class n≡r (mod q) can exist only when r is not a quadratic residue mod q, and that 1 is a square modulo every q>1, so no finite set of such identities covers every n. The script checks the identities it uses. It does not re-prove Mordell. The red-auxiliary shape does give clean covers on the classes above. It does not give a complete covering system. Doubling a recto row termwise keeps the same term count when every denominator is even (2/d = 1/(d/2)), and expands through another recto lookup when a denominator is odd. Either way it is termwise bookkeeping, not a three-term algorithm for 4/n.

Greedy on 4/n for n=2..300 uses 1 term on the 75 multiples of 4, 2 terms on 174 values, 3 terms on 25, 4 terms on 25, and never 5. It does not use 4 terms for every n≡1 (mod 4).

## 4. Aha (RMP 24–29) and duplation

Single false position for a homogeneous linear L(x) = c x. Pick a trial in the denominators so L(trial) is an integer, then one scale x = trial · (b / L(trial)).

| problem | L | b | trial | L(trial) | x |
| --- | --- | --- | --- | --- | --- |
| 24 | x + x/7 | 19 | 7 | 8 | 133/8 |
| 25 | x + x/2 | 16 | 2 | 3 | 32/3 |
| 26 | x + x/4 | 15 | 4 | 5 | 12 |
| 27 | x + x/5 | 21 | 5 | 6 | 35/2 |
| 28 | (10/9) x | 10 | — | — | 9 |
| 29 | (20/27) x | 10 | 27 | 20 | 27/2 |

Problem 28 is the composite "add 2/3, then subtract 1/3 of the sum," which multiplies by 10/9. The written step is the complement 10 − 10/10 = 9, then a verification in integers: 9+6=15, minus 5, leaves 10. Problem 29's statement line is missing in the copy (Chace). The surviving arithmetic is the scale 10·(1 + 1/4 + 1/10) = 27/2, and the forward check 27/2 plus its 2/3 is 45/2, plus a third of that is 30, and a third of 30 is 10. Trial 27 gives the integer 20. Both problems stay in Z until the last scale.

A second trial is redundant while L(0)=0. The secant through trials 7 and 14 on problem 24 returns the same 133/8. An affine map x + x/7 + 3 = 19 is not one of these problems; two trials give x=14, and one homogeneous trial cannot see the constant. That is the extra work in the Jiuzhang excess-deficit method. Fangcheng on two unknowns is a different operator again: cross-multiplication keeps a 2×2 determinant in Z. The Egyptian problems here are one unknown. The shared discipline is "clear denominators, do the arithmetic in Z, scale once." It is not a shared tableau.

Berlin 6619, problem 1, is the same idea one degree up, on the reading "two squares, sides in the ratio 1 : (1/2+1/4), areas summing to 100." Trial sides 1 and 3/4, sum of squares 25/16, area scale 100/(25/16)=64, side scale 8, sides 6 and 8. The scale factor is a square root of a perfect square. The papyrus does not state a general right-triangle theorem. The rectangle reading of the damaged lines (Miatello) disputes the two-square framing; the false-position arithmetic is what both readings still have.

Duplation is binary shift-and-add. Doubling the unit fraction 1/n for odd n is exactly one recto lookup: 2·(1/7) = 1/4 + 1/28. The recto is the subroutine that makes duplation close on odd reciprocals. Problem 24's scale is the shift-add 7·(2 + 1/4 + 1/8) = 14 + 7/4 + 7/8 = 133/8.

Hekat bins used in RMP 47 and in the grain problems are the six dyadic pieces 1/2 through 1/64. They sum to 63/64. The residual of a full hekat is 1/64 hekat = 5 ro, with 320 ro = 1 hekat. RMP 47's line 100/30 (quadruple-hekat) leaves fractional part 1/3, which peels as 1/4 + 1/16 + 1/64 with ro remainder 5/3 = 1 + 2/3. The residual is kept. The drawing of those six pieces as parts of an eye is a modern pedagogical figure; the arithmetic in the papyrus is the bins plus the ro.

## 5. Moscow 14 and seked

Moscow problem 14 works one numerical frustum: height 6, base side 4, top side 2. The written order is square 4 → 16, square 2 → 4, multiply 4·2 → 8, add → 28, take a third of 6 → 2, multiply → 56. That is

V = (h/3) (a^2 + a b + b^2)

with those inputs. The same polynomial equals the three-point Simpson / endpoint-midpoint Lobatto sum on A(z) = (a + (b−a) z/h)^2, because A is quadratic and that rule is exact on degrees ≤ 3:

(h/6) (A(0) + 4 A(h/2) + A(h)) = (h/3) (a^2 + a b + b^2).

Checked on (6,4,2) and on three further integer triples. The identity is modern. The papyrus writes the six arithmetic steps, not a weighted integral. Reisner I's trench volumes are the rectangular product length·width·depth, the same product with the cross term a b absent because the shaft is not tapered.

Seked in RMP 56–59 is the rational

(half base / height) · 7

in palms per cubit of rise. 1 cubit = 7 palms, 1 palm = 4 fingers. Worked values:

- RMP 56, base 360, height 250: 7·180/250 = 126/25 = 5 + 1/25 palms
- RMP 57–59 and 59B: 21/4 = 5 + 1/4 palms (height 280/3 on base 140; height 8 on base 12)
- RMP 60, height 30, base 15: the raw run/rise (15/2)/30 = 1/4 cubit, the factor 7 not applied

5 + 1/2 = 11/2 palms, and the slope 7/(11/2) = 14/11, do not occur in these problems. The 3:4 ratio of half-base to height in problems 57–59 is an attested rational. The problems do not compute a hypotenuse.

## 6. What is worth carrying, and what is not

Worth carrying as bare operators: the red-auxiliary certificate (smooth m, parts summing to 2m); the recto as the closure of duplation on odd reciprocals; single false position with an integer trial; the hekat/ro residual; the frustum polynomial as written; seked as a rational run/rise.

Not a quantization win for generic weights. Not a complete modular covering. Not a term-count win over greedy. Not Simpson-as-a-scribal-rule, and not 14/11 as a papyrus constant.
