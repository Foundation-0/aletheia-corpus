# Independent re-audit report

**The classification through \(d=16\) is confirmed.** All seven original blockers have been addressed in their specific reported forms. However, fresh adversarial tests exposed additional fail-open behavior, and one general mathematical proof requires correction.

The workspace remained read-only throughout. All original file hashes were reconfirmed after execution.

## 1. Original blockers

| Blocker | Status | Evidence |
|---|---|---|
| 1. Theorem 4 field quantifier | PASS | `MANUSCRIPT.md:135–153` |
| 2. Two- and three-direction wedge spans | PASS | `MANUSCRIPT.md:155–182` |
| 3. Truncated Split-Q identity | PASS | `MANUSCRIPT.md:189–220` |
| 4. Reduced and singleton hypotheses | PASS | `MANUSCRIPT.md:11–13,29–33,74–85,129–131` |
| 5. Negative-index certificates | PASS | `verify_mprig.py:293–323,813–829` |
| 6. Incomplete four-part wedge spans | PASS | `verify_mprig.py:932–947` |
| 7. R4 source hashes | PASS | `R4_PARITY.json:3–9,52,94` |

### Mathematical findings

- **Theorem 4.** The field-extension argument and rational counterexample are correct. The two-direction formula describes precisely the tensors of rank at most two, whose linear span is \(\Lambda_A\otimes\Lambda_B\).
- **Wedge table.** An independent integer-elimination calculation reproduced all nine wedge dimensions and Split dimensions. In particular, \(K_{10,6,4}\) has a one-dimensional Split space, while \(K_{17,8,6,5}\) requires the two exhibited assignments to span its two-dimensional stress space.
- **Proposition 5.** The truncation correction, general-sign identity, convexity argument, and sub-family implication are correct. For \(K_{18,11,8,2}\), I independently obtained \(G=-1\), \(F-s=-12\), and gap \(11\).
- **Lemma E.** Both stopping rules, the TRI shortcut, the deletion argument, and convexity pruning are justified (`MANUSCRIPT.md:96–125`). An independent enumeration of 309,474 candidate tuples recovered exactly 1,110 minimal bases.
- **First failures.** Independent enumeration confirmed the two unreduced failures at \(d=14\), the unique reduced whole-split failure at \(d=15\), and the two reduced hereditary-split failures at \(d=16\).

## 2. Independent execution

Both prescribed integrity checks passed before and after the audit.

| Check | Result |
|---|---:|
| `sha256sum -c SHA256SUMS.txt` | 10/10 |
| `python3 -I -B run_r4.py --check` | PASS |
| Independent base verification | 1,110/1,110 |
| Independent exception deficits | 1,015/1,015 |
| Manuscript rank transcription | 170/170 |
| Supplied mutation suite | 151/151 killed |
| Producer regeneration | Byte-identical |
| AST assertions / float literals | 0 / 0 |

### Three-mode verifier parity

| Python mode | Checks | Failures | stderr bytes | Identical stdout |
|---|---:|---:|---:|---|
| `-I -B` | 14,907 | 0 | 0 | Yes |
| `-I -O -B` | 14,907 | 0 | 0 | Yes |
| `-I -B -W error` | 14,907 | 0 | 0 | Yes |

All three runs produced exactly 11,800 bytes, matching `verify_mprig.out.txt` and every corresponding R4 record.

```text
d778d6f08d95c39de69f7f6ce69d8530e99d9aa692fd53b32cb2a518bff8001a
```

The only true-division operation in the verification arithmetic operates on `Fraction` values (`verify_mprig.py:562,570`).

A separate Gale-matrix implementation modulo \(1{,}000{,}000{,}007\) independently confirmed every base and exception deficit, including the headline ranks **184/185, 389/390, 439/440, and 487/488**.

**Execution qualification.** The read-only sandbox prevented Python's default multiprocessing socket creation, and the escalation requests failed. I used the unchanged verifier through `runpy` with the `fork` start method. The mutation harness used an in-memory stdin transport, and producer output was captured in memory. All reproduced outputs were byte-identical.

## 3. Adversarial verification

The two earlier attack classes are now rejected. Fresh mutations revealed additional weaknesses.

| Mutation | Observed result |
|---|---|
| Negative merge index `[-1,0]` | Rejected |
| Negative contraction index `[-1,0]` | Rejected |
| Single four-part direction assignment | Rejected |
| Single assignment with lowered claimed span | Rejected |
| Two projectively equivalent assignments | Rejected |
| Nested-list index | Rejected |
| Null index | Rejected |
| Extremely large integer index | Rejected |
| Incorrect Split dimension | Rejected |
| Incorrect truncation correction | Rejected |
| Extra certificate field containing negative indices | **Accepted** |
| Boolean surplus and deficit | **Accepted** |
| Floating-point surplus and deficit | **Accepted** |
| Missing four-part wedge case | **Accepted** |
| Four-part case replaced by duplicate | **Accepted** |
| Omitted rational rank computations | **Accepted** |
| Unknown verification section | **Accepted** |

The supplied 151-mutant suite itself reproduced the advertised 100% kill rate, with zero crashes and zero harness errors.

## 4. Remaining blockers

### B1. Malformed records can pass the complete verifier

**Evidence:** `verify_mprig.py:726–729,791,849–857,996–1001`.

The parser extracts the first three fields without validating record length. Exception statistics and violator counts also lack strict integer-type validation.

I supplied a modified dataset containing all of the following simultaneously.

- An extra fourth certificate field containing `["merge",[-1,0]]`.
- Exception statistics `[false,true]` in place of `[0,1]`.
- A floating-point violator count.
- An altered `sealed_dmax`.

The **full verifier** returned exit code zero, empty stderr, and byte-identical reference stdout.

```text
checks: 14907 failures: 0
RESULT: PASS
```

The external checksum manifest detects changed file bytes, but standalone semantic verification remains permissive.

**Required fix:** Validate exact record arity, genuine integer types, metadata, and the complete input structure before normalization.

### B2. Required verification coverage can silently disappear

**Evidence:** `verify_mprig.py:86–95,840–857,932–947`.

Deleting the \(K_{17,8,6,5}\) wedge case returned `73 checks, 0 failures`. Replacing it with a duplicate of the \(d=13\) four-part case preserved **all 82 S7 checks** and still passed.

Similarly, suppressing the rational and first-prime exception ranks by returning `None` caused S5 to skip their comparisons and report success.

**Required fix:** Independently enforce the expected wedge graph identifiers, uniqueness, assignment counts, and mandatory rank-computation coverage.

### B3. Invalid section selection returns success

**Evidence:** `verify_mprig.py:713–724,1057–1059`.

The unmodified verifier accepts `--only S4x` and returns exit code zero.

```text
checks: 0 failures: 0
RESULT: PASS
```

**Required fix:** Reject unknown options and section names, invalid dimension ranges, and empty verification runs.

### B4. Proposition 6(a) assumes an unproved general implication

**Evidence:** `MANUSCRIPT.md:244–245,309–311`.

The proof assumes that every exception violates STAR or TRI. For unrestricted dimensions, that implication depends on the unresolved sufficiency conjecture.

The proposition itself has a direct repair. Adding a part of size two while increasing \(d\) by two preserves \(m\). Every existing Gale dependency extends by zero on the two new vertices. Therefore the dependency dimension cannot decrease, and flexibility persists. The existing Maxwell and pair-bound arguments then finish the proof.

This gap does not affect Theorem 3 through \(d=16\).

## 5. Remaining warnings

| Warning | Finding |
|---|---|
| W1. Truncated notation | Resolved. |
| W2. Lemma E stopping and pruning | Resolved. |
| W3. Non-tautological checks | Partially resolved. S5c assigns the expected rank directly before comparing it, and 67 S8 family-membership checks pass automatically outside the sealed range (`verify_mprig.py:853–854,984`). |
| W4. Mutation coverage | The advertised 151/151 result is correct. Fresh surviving mutations require additional regression tests. |
| W5. Exact documentation | Corrections remain necessary below. |

### Specific documentation and diagnostic corrections

- **Incorrect correction count.** `verify_mprig.py:369` includes the center itself when counting nonzero truncation corrections. Independent recomputation gives **50,447** qualifying center representatives. The published output reports **58,179** (`verify_mprig.out.txt:101`). The identity itself passed all 156,825 tested representatives.
- **Unpinned whole-split lists.** `MANUSCRIPT.md:347` overstates the fixed-list coverage. `verify_mprig.py:878–882` checks the standalone whole-split list only at \(d=10\), with counts elsewhere. A substituted \(d=14\) list entry passed with identical criteria-only stdout.
- **Misleading criteria-only output.** `verify_mprig.py:843,853–854,887` reports second-configuration verification even when S5c performs no rank computations.
- **Small-dimension diagnostic.** `--only S10 --dmax 2` fails because line 1012 demands coverage of dimension 3 as well. I independently found 4,174 genuine correction cases at dimension 2.
- **Arithmetic hygiene scope.** The AST scan detects floating-point literals. A mutation introducing `26 / 2` in place of the integer threshold passed S0 (`verify_mprig.py:751–758`). The actual distributed arithmetic remains exact.

## Conclusion

The revised manuscript's central classification, rank formula, enumeration, wedge calculations, and Split-Q identity withstand independent re-audit. The recorded computational results are reproducible, and the original seven concrete attacks or defects have been addressed.

The surviving malformed-input and missing-coverage mutations prevent a strict fail-closed certification. Proposition 6(a) also needs the short general proof repair identified above.

No files were modified.

**VERDICT: PASS_WITH_FIXES**
