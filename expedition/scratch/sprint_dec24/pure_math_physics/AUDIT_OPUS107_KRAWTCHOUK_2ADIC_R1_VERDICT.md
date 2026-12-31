# Audit: exact 2-adic valuations of binary Krawtchouk coefficients

**Execution limit.** This session had file reading and search only, with no shell or Python. I read all nine files, re-derived the mathematics by hand and traced the code statically. I did not run or confirm:
- any script, or the `sha256sum` digests
- three-mode stdout equality
- file modes or read-only behaviour
- the replay output digest in the receipt

Statements below about what a mutant or control does come from tracing the source, not from a live run.

## Verified by hand

**Main theorem: correct as stated.**
- **Expansion:** the binomial identity gives `K/C(n,k) = Σ_{j=0}^{A} T_j` with `T_j = (-2)^j C(A,j)C(k,j)/C(n,j)`. Every `T_j` is nonzero because `j ≤ A ≤ k ≤ n`. The valuations of `T_0` and `T_1` are 0 and δ.
- **Kummer step:** for `1 ≤ i ≤ j-1 < 2^r`, `v2(n-i) = v2(i)`, so `C(n-1,j-1)` is odd.
- **j = 2:** the gap is `v2((A-1)(k-1))`. It is at least 1 when `A` or `k` is odd, and the product is nonzero because `A, k ≥ 2`.
- **j ≥ 3:** `v2(j) ≤ j-2`, so the gap is at least 1. The minimum is therefore unique whenever δ ≠ 0.
- **Edge cases:** `A=1`, `k=A`, `k=n` (where `A` is odd and δ=1) and the reversed order using `min(A,k)` all hold.

**Power-of-two case: correct.** The boundary characterisation, `v2(K) = 1 + v2(A)` in the strict region, and both boundary-vanishing arguments hold, including `r=1`.

**Witnesses: correct.**
- All nine table rows check out.
- The four-term sum for `K(3,31,12)=0` is right.
- `K(2,47,21)=0` and `K(3,14,5)=0` are right.

**Counts.** I re-derived these in closed form:

| Quantity | Value |
| --- | ---: |
| Grid coefficients | 93,665 |
| Ordered subregion | 5,424 |
| Normalized terms | 67,632 |
| Both even | 1,152 |
| δ > 0 / δ < 0 | 528 / 3,040 |
| Even baseline | 3,194 |
| Power-of-two boundary | 63 |
| General boundary total | 641 |

I did not reproduce the 1,184 grid zeros or the 51/590 split of the general boundary.

**Oracle and exactness.**
- The recurrence and digit-sum valuations are correct.
- The oracle imports nothing from the primary verifier, and the certificate is only compared, never used as a source of values.
- The current mathematical code is exact: integers and `Fraction` only, with nonnegative exponents.

**Mutations.** All 24 source mutants trace to their stated rejection reason in `--pure-math` mode. A crashing mutant cannot count as killed, because exit code 10 and the exact reason are both required.

**Guards.** The four path and temp guards are separate implementations. Each rejects before any temporary directory is created. CRLF rejection is done on bytes, and coverage must equal all eight files. I found no leaked host paths.

## P0

None.

## P1

**P1-1. The scope section is wrong for both-even indices at δ = 0.** `MANUSCRIPT.md:119`; related `MANUSCRIPT.md:86`
- The text says the zero locus at δ=0 "remains open here" for general even totals, extends this to the both-even locus with tied minimal terms, and says "the proof gives valuation gains in these cases."
- When `A` and `k` are both even, `A < 2^r` and δ=0, the terms `T_0`, `T_1` and `T_2` all have valuation 0 and every later term has valuation at least 1. Three odd terms sum to an odd value.
- So `v2(K) = v2(C(n,k))` exactly and `K ≠ 0`. There is no gain and nothing is open.
- **Counterexamples to the "gain" claim:**
  - `K(2,6,2) = 4` with `C(8,2) = 28`; both valuations are 2.
  - `K(2,22,2) = 188` with `C(24,2) = 276`; both valuations are 2.
- Neither engine asserts anything about the coefficient here (`verify_krawtchouk_2adic.py:149-155`, `independent_oracle.py:142-144`), so the replay cannot expose the error.
- **Fix:** state that the formula also holds for both-even indices when δ ≥ 0. Restrict the open cases to odd-index δ=0 and both-even δ<0. Add a check and a witness. The main theorem is unaffected.

**P1-2. The AST exactness scanner has direct bypasses.** `verify_bundle.py:41-50`, `147-189`; controls at `313-330`
- **Negative powers:** only `ast.Div` and `ast.Assert` are banned as operations (line 177). `2 ** -1` and `pow(2, -1)` both pass and return floats.
- **Re-exported modules:** `fractions` is allowed, and CPython's `fractions` module itself imports `math` and `operator`. These therefore pass:
  - `from fractions import math as q; q.sqrt(2)`
  - `import fractions; fractions.operator.truediv(1, 2)`
- **Parsed floats:** `json.loads("0.5")` also passes.
- None of the 16 controls covers these routes. There is also no control for `exec` or `complex(...)`, and the `float-name` control tests `Float`, not `float`.
- The shipped sources use none of these, so current results are not contaminated.
- **Fix:** ban `ast.Pow` and `pow`, and rewrite the signs and powers of two. Allow only `from fractions import Fraction`. Add a control for each bypass.

## P2

**P2-1. Digest mismatch has no negative control.** `verify_bundle.py:138`, `132`, `291-311`. The six manifest controls never test a changed file against a stale digest, or a malformed line. The code looks correct, but the manifest's main purpose is untested.

**P2-2. Certificate-stage crash coverage is partial.** `mutate_krawtchouk_2adic.py:232-234`
- Six exception classes are injected at the math stage, but only `OSError` and `ZeroDivisionError` at the certificate stage.
- `ValueError` is never tested. A `ValueError` bug inside the JSON hooks would be reported as `certificate-reject:json` (`verify_krawtchouk_2adic.py:271-275`, `independent_oracle.py:255-260`).

**P2-3. The outer timeout is fragile.** `verify_bundle.py:208`, `mutate_krawtchouk_2adic.py:128`. The whole mutation suite, 72 sequential engine runs, gets 17 seconds, while each single run is allowed 15. A slow or loaded machine could fail a valid bundle. I did not measure actual runtime.

**P2-4. Exit codes blur above the engines.** `verify_bundle.py:453-455`, `mutate_krawtchouk_2adic.py:276-278`. The engines separate 10, 11 and 12 cleanly. The two orchestrators return 1 for ordinary failures, the same as an uncaught Python crash. `verify_bundle.py` also reports a child's math rejection as `bundle-reject` with exit 1.

**P2-5. `-O` parity is never tested.** `verify_bundle.py:207`, `mutate_krawtchouk_2adic.py:125`. Every child runs with `-I -B -W error`. The sources contain no `assert` or `__debug__`, so parity is expected, but the bundle does not check it.

**P2-6. Some summary values are literals.** `verify_bundle.py:369`, `372`, `376`
- `counterexamples=0`, `engines 2`, `8/8` and `PYCACHE=0` are fixed text. Earlier checks imply them, but they are not measured values.
- `crash_as_kill` can only print as 0, because any nonzero count aborts first (`mutate_krawtchouk_2adic.py:254-257`). That makes `verify_bundle.py:352` unreachable in practice.

**P2-7. The both-even δ > 0 extension is lightly checked.** `MANUSCRIPT.md:86`, `verify_krawtchouk_2adic.py:142-155`, `independent_oracle.py:126-144`. The claim is true, but the engines check only the term gaps on the grid. The valuation formula itself is confirmed only by the `(2,2,2)` witness.

**P2-8. The README overstates and leaves terms undefined.** `README.md:3`, `README.md:11`. "Proves when a binary Krawtchouk coefficient is nonzero" reads as a full characterisation, but the result is a sufficient condition. "Boundary" and "admissible" are used without saying that the boundary means δ=0.

**P2-9. Context and references are missing.** `MANUSCRIPT.md:56`, `MANUSCRIPT.md:76`. Kummer's theorem is named without a citation, and there is no pointer to existing work on integer zeros of Krawtchouk polynomials. No novelty is claimed, so this is an omission. The constants in `9 ≤ A ≤ k` and `2k+9 ≤ n` are unexplained.

**P2-10. The private-text filter publishes what it hides.** `verify_bundle.py:193-196`. The denylist splits internal labels into string fragments so the file passes its own scan, but they are easy to reassemble. Move this check to a private release step.

## Conclusion

The main theorem, its proof, the power-of-two specialization and the displayed witnesses are sound. Two things need fixing before release: the incorrect both-even δ=0 scope statement and the scanner bypasses. A live replay is still needed to confirm the digests, runtime behaviour and read-only cleanliness.

VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:10
