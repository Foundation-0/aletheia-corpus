VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 6

**Scope.** I had no code-execution tool, so I did not run the verifier. "Re-derived" below means I computed it by hand, independently of the script. Items that rest on the author's reported run are marked.

I found no mathematical error. The P1 concerns what the script's `PASS` certifies, not the truth of any table.

---

## P1 (must fix)

### P1-1. `PASS` does not depend on most of the published tables

`REPORT.md:1557-1580` marks each task "Passed", but the script only prints many of these values and never compares them with the report. A regression could change them and the script would still end in `PASS`.

| Claim | Report | Code (print only) |
|---|---|---|
| 2,380 / 2,292 / 88 / 2,290 and the height-3/10/30 counts | `REPORT.md:21-24, 179-184` | `py:109` |
| Family counts 30/14/14 and 5/3/3 | `REPORT.md:198-201` | `py:123-124`; `assert not census(...)` also passes if `els` rejects everything |
| All 14 Kodaira/Tamagawa rows | `REPORT.md:1492-1507` | `py:485, 508` |
| Lifting-class counts | `REPORT.md:733-735, 788-790, 887-892` | `py:276`; only `sums` is asserted, at `py:275` |
| Individual reduction counts | `REPORT.md:1396-1402` | `py:508`; only the GCD is asserted, at `py:503` |
| Diagonal point counts | `REPORT.md:989-998` | `py:579`; checked against the formula, not the table |
| Non-diagonal counts and zeta polynomial | `REPORT.md:1052-1075` | `py:614` |

**Repair:**
```python
# census(S) -> census(S, ok); before the return at py:110
assert ok(counts)
# py:114
bad=census(S,lambda c:c==[2380,2292,2165,2254,2284,2290])
# py:123-124: pass these as the second argument
lambda c:c[:2]==[30,14] and c[3:]==[14,14,14]
lambda c:c==[5,3,3,3,3,3]

# brauer(), after py:275
assert counts=={4:{(1,k):1458 for k in range(3)},
                6:{(3,k):729 for k in range(3)},
                12:{(3,1):2187},36:{(1,0):2187},10:{(1,0):2187}}[d]

# curves(), after py:503
assert bounds=={17:[13,52],-15:[16,16],33:[18,36],-3:[9,9],-1:[16,16]}[D]
assert places=={
 17:[(2,0,"I13",13),(2,1,"I13",13),(5,None,"nsI1",1)],
 -15:[(2,0,"I16",16),(2,1,"I16",16),(3,0,"I8",8),(5,0,"I4",4),(7,None,"I1",1)],
 33:[(2,0,"I9",9),(2,1,"I18",18)],
 -3:[(3,0,"IV",3)],
 -1:[(3,None,"I4",4),(5,2,"I4",4),(5,3,"I4",4)]}[D]

# zeta(), before py:579
assert [x[2] for x in out]==(
  [36,133,183,307,381,553,900,1407] if a==(5,9,10,12)
  else [36,133,144,307,324,553,993,1407])
# zeta(), before py:614
assert counts==[11,29,89,369,1121,4289]
assert coeff==[1,-2,1,0,-1,2,-1]
```

---

## P2 (minor)

1. **Source audit misattributed** (`REPORT.md:1557, 1580`). The table says the verifier performs the float/`ast.Pow`/`pow` audit, but the script contains no such code. `REPORT.md:3` correctly calls it separate. Move the row out of the table.
2. **Omitted step in the good-prime argument** (`REPORT.md:674`). The report asserts that the numerator does not vanish on the special fibre, without a reason.
   - If it did vanish, `f` would be a multiple of `F` mod `p`.
   - But `f` has `xz²` coefficient `-27` (first construction) or `12` (second), a unit for `p ≥ 7`, while `F` has no `xz²` term. Add this.
3. **Weak lattice checks** (`py:553-557`). The `b=0` and `b=1` Gram matrices are identical, so the second pass tests nothing. The invariance of `R,S` and the relations `σR=S`, `σS=-R-S` are never checked. The prose proof is correct.
4. **Hard-coded type IV result** (`py:414-415`). The component polynomial `T²+T` is a literal, not derived from `a3/t` and `a6/t²`, and the returned row is a constant. Derive both from `L`.
5. **Bare asserts.** There are 67 assert lines. The guard at `py:2-3` correctly blocks `-O`, `-OO` and `PYTHONOPTIMIZE`, so there is no live vulnerability. An explicit `check()` that raises would be sturdier.
6. **Filename mismatch** (`REPORT.md:1588`, `py:1`). Both say `verify_REDACTED.py`, but the file is `verify_cubic_brauer_torsion.py`.

---

## Axis 1: cubic surfaces

**ELS classification: re-derived.**
- Primes `p ≡ 2 mod 3` never obstruct, because two coefficients share a valuation class. At 13, only the coefficient 13 is divisible by 13, so 13 never obstructs.
- At 7, insolubility needs the pair `{7,14}` plus two units in different cube classes: `3·4·4 = 48` tuples.
- At 3, it needs three coefficients at one valuation level in distinct cube classes, with the fourth one level below cyclically: `24 + 18 = 42` tuples.
- The overlap is `{1,7,9,14}` and `{7,9,10,14}`. So `48 + 42 − 2 = 88` insoluble and **2,292** ELS.
- The same method gives 14/30 and 3/5 for the two families.

**Rational points: not re-derived.** The search at `py:61-71` is complete and correct. The split 2,290 + 2 follows from the assertion at `py:115`, given the author's run. The intermediate counts 2,165, 2,254 and 2,284 rest on that run alone.

**Brauer group: correct.**
- `|det| = 3` gives primitivity, and `H¹(U,P) = H¹(W,B) = 0`.
- `det(σ−1) = 3` gives `C₃`, and restriction from `Q` is injective.
- Both valuation determinants are `−1`, so the ratios are independent mod cubes.

**Algebra and symbols: correct.**
- The norm identities (15 and 6), `τG/G = 1/q₀`, `τD = D` and the norm-divisor relation all check. A `7³` grid suffices for degree 6.
- `[π,W] = 2`, `[π,V] = 0`, `[ζ,V] = 1` and all four listed cube classes were re-derived.

**Local invariants: one lifting class per surface computed by hand at 3.**

| Surface | At 2 | At 3 | At 5 | Sum |
|---|---:|---|---:|---:|
| `(5,10,9,12)` | 0 | `(1,4,−25,1)`: `v_π=3`, symbol 1 | 0 | 1/3 |
| `(3,15,4,10)` | 1 | `(1,0,−4,1)`: `v_π=1`, symbol 0 | 0 | 1/3 |

- The class count 2,187 was re-derived for both surfaces.
- Constancy over all 2,187 classes comes from the enumeration at `py:264-275`. Its lifting and precision logic is sound: the Newton correction is divisible by 81, and `v+4 ≤ 8`.

**Switch 12 → 36: correct.** The witness `(−3,−1,−6,4)` checks. A hand-computed class at `d=36` gives `v_π=1`, symbol 0.

**Refuted criteria: both refutations are valid.**
- `(1,1,2,2)` has ratio `1/4`, a noncube, but its Brauer quotient is trivial.
- `Q(∛θ)/Q` is not Galois for noncube `θ`.

**Conductors: re-derived.**
- `300·108·243 = 7,873,200` and `243·300·972 = 70,858,800`.
- The minimum 27 occurs exactly for the 14 all-equal tuples.

---

## Axis 2: elliptic torsion

**Models, generators and orders**
- **`C₁₃`:** the coefficients check, and `(r,s)` satisfies the standard `X₁(13)` equation.
- **`C₁₆`:** `4P=(12−4t, −168+24t)` and `8P` has `x=−4−4t`, a nonzero 2-torsion point, so the order is exactly 16.
- **`C₁₈`:** the model is the standard `X₁(9)` family, `T` is 2-torsion, and `P+T=(−14−2t, −136−24t)`.
- **`C₃²`, `C₄²`:** the points and doubles check. The pairings are `e₃=(−1−t)/2` and `e₄=i`, which force `Q(√−3)` and `Q(i)`.

**No extra torsion: proved.** Most counts are forced by the Hasse bound plus the known subgroup. The rest I settled by testing for 2-torsion in the reduction:
- At 19 for `C₁₃` there is none, so the count is 13, not 26.
- At 43 for `C₁₃` there is a root at `x=2`, so the count is 52.
- At 13 for `C₃²` there is none, so the count is 9.

The GCDs are 13, 16, 18, 9 and 16.

**Bad primes: all 14 rows re-derived and correct**

| Curve | Discriminant data | Result |
|---|---|---|
| `E₁₃` | `\|N(Δ)\| = 2²⁶·5²` | `I₁₃, I₁₃` split; `I₁` nonsplit at 5; Tamagawa 13, 13, 1 |
| `E₁₆` | `N(Δ) = 2³²·3⁸·5⁴·7²` | `I₁₆, I₁₆, I₈, I₄, I₁`, all split; Tamagawa 16, 16, 8, 4, 1 |
| `E₁₈` | `\|N(Δ)\| = 2²⁷` | `I₉` at `ω=0`, `I₁₈` at `ω=1`, split; Tamagawa 9, 18 |
| `E₃` | `Δ = −27`, `v_t(Δ)=6`, `v_t(b₆)=2`, `b₈=0` | IV, Tamagawa 3 |
| `E₄` | `Δ = 50625 = 3⁴·5⁴`, `c₄=481`, `c₆=4879` | `I₄` three times, split; Tamagawa 4 each |

The five isogeny-degree exclusions also check.

---

## Axis 3: code integrity

- **Exactness:** confirmed. There are no float literals, and every `/` acts on `Q`, which is backed by `Fraction`. There is no `**` or `pow`.
- **Embedded copy:** `REPORT.md:1593-2214` matches the standalone file line for line on reading. I had no tool for a byte-level diff.
- **Vacuity:** the core proof assertions are substantive (`py:115, 118, 246, 275, 487-503, 529, 540`). The gaps are those in P1-1 and P2-3/4.

**Referee conclusion.** The mathematics stands as written. Apply P1-1 so that `PASS` certifies the published tables, then re-run once to confirm.