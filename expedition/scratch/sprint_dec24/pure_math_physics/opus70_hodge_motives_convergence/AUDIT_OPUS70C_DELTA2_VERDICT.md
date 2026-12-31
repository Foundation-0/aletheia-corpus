VERDICT: PASS
P0: 0 | P1: 0 | P2: 0

# Independent delta-2 re-audit of the Hodge theory and motives bridge

All eight prior findings are closed. I found no new mathematical error or hidden assumption in the repairs. All nine independent formula mutations failed exactly the intended check. Removing the corresponding repair let each mutation pass again.

This verdict covers the supplied snapshot and the requested delta. The prior verdict identified the questions to test. I checked the repairs against the source, the mathematics and fresh executions. Theorem 5(c) remains conditional on the imported unit inequality. The replay certifies finite computations and does not independently prove the cited geometric theorems.

## Closure by item

M denotes `MANUSCRIPT.md`, R denotes `STUDY_REPORT.md`, V denotes `verify_hodge_motives_bridge.py`, T denotes `mutate_hodge_motives_bridge.py` and G denotes `run_r4.py`. Numbers following a file letter are snapshot line numbers.

| Item | Status | Independent evidence |
|---|---|---|
| P1-1 · Theorem 6 domain | CLOSED | R 12 explicitly requires a > 1, 2 ≤ d < a² and unit vectors in ℝᵈ on distinct lines with absolute inner product 1/a for i ≠ j. M 171–173 and 187 give n(a²−d) ≤ d(a²−1), so division is legitimate. R 13 keeps the narrower range of M 177 for the three-point optimum. |
| P1-2 · Hessian homogeneity | CLOSED | V 392–396, 591–623 compares every entry with an exact central mixed difference at ℓ(E) = 0, 1, −1, 2. T 87 targets the square, mutant 61. The square, cube and absolute value all failed independently. |
| P1-3 · Exponential linearity | CLOSED | V 1368–1384 uses the basis and six scaled or mixed vectors, including a negative rational first coordinate, for the series and composition tests. T 184 targets the square, mutant 149. Both requested powers and the absolute value failed. |
| P1-4 · Seidel cubic | CLOSED | M 391–395 and V 1173–1192 agree. Each of 12 matrices at c = 3, 9, 23 is checked against −(S−cI)M₁ by nested list equality. T 133 targets the c−2 substitution, mutant 102. Both requested substitutions and one extra failed only this equality. |
| P2-1 · Real dimensions | CLOSED | M 226–242 and 344 give the correct normalisation, integrable density and moments for real h > 2. The sphere interpretation is restricted to integer h ≥ 3. The lemma uses h = d−1 ≥ 4. |
| P2-2 · Theorem 4 summary | CLOSED | R 7–9 says “closed positive cone”, “For each positive integer m, after clearing denominators” and “This class is integral of rank one”. M 99, 111–123 fixes the integral data before varying m. Maximising over signs gives the quadratic lower bound. The fixed integral functional bounds the divisibility of the pullback, so the upper bound is 24 times that fixed absolute value. |
| P2-3 · Degree wording | CLOSED | M 314 says “exact optimum with all degrees imposed”. The degree-two pair test supplies the upper bound and the simultaneous feasibility proof covers the whole programme (M 191–244). This makes no claim that each degree alone suffices. |
| P2-4 · Report scan | CLOSED | G 24–27, 41–45, 74–87 includes the unique report, lowers the text and uses lowercase patterns for both home directories. All eight report injections produced a file-specific gate failure. |

## Independent mutation tests in `/tmp`

I made separate single-site edits to clean verifier copies without calling T. Each ran with `python3 -I -B` and `--jobs 2` across all 18 groups. The clean control exited 0 with 140/140. Each edit exited 1 with 139/140 and 15,371 items, no stderr and no exception. The bracketed counts below are the number of items in the sole failing check.

| Edited expression | Substitutions tested separately | Sole failure | Killed |
|---|---|---|---|
| ℓ(E) in the last term of V 596 | ℓ(E)², ℓ(E)³, abs(ℓ(E)) | `minimal` central differences [601] | 3/3 |
| v₀ in z²v₀ at V 1369 | v₀², v₀³, abs(v₀) | `pos` exponential series and group law [183] | 3/3 |
| S−(c+2)I at V 1175 | S−(c−2)I, S−(c+4)I, S−(c+6)I | `parity` entrywise cubic [36] | 3/3 |

For x(x²+y²) at (2,0), the Hessian is diag(12,4). Squaring and cubing the last linear factor give diag(16,8) and diag(24,16). The negative sample detects the absolute value. In Sym², N²v = (0,0,2v₀), so at z = 1 the input (2,0,0) must give (2,4,2). The two power edits give last coordinates 4 and 8.

I also compared the actual 2,130 entries from the 36 products with the independent expansion
Q = S³ + (5−2c)S² + (c²−12c−14)S + 7c(c+2)I.
All matched. Replacing c+2 by c+s adds (2−s)M₀. Each edit changed 2,024 entries and left both congruence checks passing.

As a control, I restricted the Hessian to the old two levels and removed its explicit witness, restricted the exponential to the basis and removed its explicit witness, or omitted the cubic equality, respectively. The corresponding edited groups then passed 9/9, 16/16 and 11/11 for every variant. These controls isolate the effect of each repair.

## Real-h proof and exact rational checks

In [NIST DLMF 18.10.4](https://dlmf.nist.gov/18.10.E4), set α = (h−3)/2, so λ = α+½ = (h−2)/2. The condition α > −½ is exactly h > 2. Taking t = cos θ and v = cos φ changes the angular weight to (1−v²)^{(h−4)/2} dv after reversing the limits. Its normalising divisor is B(½,λ). The exponent exceeds −1, and symmetry kills odd moments. For U = V² the two branches give density u^{−1/2}(1−u)^{λ−1}/B(½,λ). Thus

> μⱼ = E[V^{2j}] = B(j+½,λ)/B(½,λ) = (2j−1)!! / ∏_{r=0}^{j−1}(h−1+2r),  
> μ₀ = 1,  μ_{j+1}/μⱼ = (2j+1)/(h−1+2j).

The squared modulus t²+(1−t²)V² is at most one. Its third moment therefore dominates the absolute value of every normalised polynomial of degree at least six. Since p,q ≥ 0, the lower bound in M 236 follows with the stated signs.

My standalone `Fraction` calculation in `/tmp` checked μ₀ through μ₁₆ and expanded the expectation as a polynomial in t. I compared every coefficient for degrees 0–32 with the recurrence starting at 1,t and satisfying

> (k+h−2)P_{k+1} = (2k+h−2)tP_k − kP_{k−1}.

All 6,171 coefficients matched for h = 201/100, 8/3, 13/4, 17/4, 28/5, 101/7, 9/2, 29/7, 59/2, 262/9 and 481/16. For (a,d) = (11/2,11/2), (5,36/7), (7,61/2), (17/3,271/9) and (23/4,497/16), B₁ = B₂ = 0 and B₃ through B₃₂ were nonnegative. The last two pairs lie at d = a²−2.

Separately, I evaluated all 12 numerator and clearing-factor pairs from V 836–849 on the grid x = 0,…,24 and z = 0,…,5 against exact recurrence values and the expanded sixth-moment bound. All matched. The grid exceeds the degree bounds in both variables. After substitution the split numerators have x-degree at most 5 and z-degree at most 1, the two latitude denominators add at most 12 in x, and at most three moment factors add at most 6 in x and 3 in z. This gives bounds 23 and 4. The transverse nonzero term counts were 0, 0, 23, 45, 67, 102 and the pair counts were 8, 0, 30, 42, 63, 97. All nonzero coefficients were positive and every clearing factor had positive constant term. Continuity covers the upper endpoint since a²−d ≥ 2.

## Clean-room and regression checks

On a temporary bundle I appended one synthetic leak at a time to R and invoked G with `--check --jobs 2`. I tested five path cases covering both home directory patterns, including lowercase, conventional capitalisation and mixed case, and three tracking numbers covering the AUDIT, EXP and LPI prefixes. All eight exited 1 with the correct filename and matched pattern before receipt comparison. Repeating with a differently named `*_REPORT.md` and then M gave 24/24 targeted rejections overall. Clean controls passed and the restored copy matched all six hashes. This tests the specified patterns, without assuming the gate recognises arbitrary private identifiers.

An independent AST scan of all three programs and all 200 distinct mutated verifier sources found no bare assertion, float or complex literal, true division or explicit float or complex conversion. I checked the powers and arithmetic imports for inexact arithmetic. G 29 contains negative test strings. A separate path and identifier scan of all seven files found no host path or internal audit or run ID. I classified the visible corpus issue references and source revision as dependency citations, consistent with the prior audit.

## Replay and custody

I ran the required command inside the read-only snapshot on CPU with Python 3.14.8.

```text
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2
R4 PASS: 140 checks, 200 mutants killed, 3 modes, 24 usage tests
```

Exit 0. The regenerated receipt and manifest matched byte for byte. All 24 usage cases met the exit-2 and diagnostic requirements. I separately ran both programs on the clean temporary copy and compared stdout bytes directly across `-I -B`, `-I -O -B` and `-I -B -W error`. Every run exited 0 with empty stderr. Each program had identical output in all three modes and matched the receipt digest.

| Program | Result in each mode | Bytes | SHA-256 of stdout |
|---|---|---:|---|
| Verifier | 140/140 checks, 15,371 items, 18 groups | 10,248 | `e4ad0cb25eaf05622213c6d41ccc94d15c96a57c62a501e7ac83040da8dd3794` |
| Mutation test | 200/200 killed, 0 survivors, 0 misattributed, 0 exception-only, 0 invalid. 192 formula or input edits and 8 claimed-value edits | 9,469 | `8de328f1f5ce17b8e7eb092a81e513e2f2066e937e070a118eb95f05ae5d9ce1` |

`sha256sum -c SHA256SUMS.txt` passed **6/6 before testing, after the snapshot replay and after all tests**. The manifest itself retained SHA-256 `f6585724135e0af91fe3f941ca62682fa0f564352a262f7e658933dd2fbab283`. The prior verdict and repair summary also retained their initial hashes. The snapshot still contained only the original seven read-only files, with zero `__pycache__` directories and zero `.pyc` files. I deleted the entire temporary audit directory and confirmed its absence.
