# Independent audit report

**Recommendation: PASS_WITH_FIXES.** Both mathematical results are sound within their stated scope. Independent exact recomputation reproduced every field of `CERTIFICATES.json`. I found two important verification gaps and two minor hardening or presentation issues.

The audit covered all nine files. The snapshot remained unchanged throughout testing.

## P0 (Blocking Mathematical / Soundness Defects)

**None found.**

### Part I — Mixed integral cap

The argument in `MANUSCRIPT.md:11–106` is mathematically valid.

- **Gauge action.** The adjacent basis transformations cancel, and the per-label scalar products equal one. The trace invariant remains unchanged throughout the specified rational gauge orbit.
- **Integrality obstruction.** Regrouping each trace monomial by label correctly establishes integer-valuedness from outer-product integrality. Individual factor integrality is unnecessary.
- **Completeness.** The two cyclic representatives cover every U ordering up to rotation. Independent permutations of V and W exhaust the assignments.
- **Subset exhaustion.** The inclusion/exclusion recursion correctly partitions admissible subsets, including empty integral selections and singleton exclusions.

I independently reconstructed the scaled multiplication identity, classified the 48 terms, evaluated all 216 orderings per triple before quotienting by cyclic rotation, and enumerated admissible integral subsets using a separate bitset construction.

| Check | Independently reproduced |
|---|---:|
| Scaled tensor identities | 4,096/4,096 |
| Integral / fractional labels | 32 / 16 |
| Pair tests | 1,024 |
| Pair conflicts | 256 |
| Graph components | Two \(K_{16,8}\) |
| Forbidden AAB triples per component | 384 |
| Forbidden ABB triples per component | 256 |
| Forbidden BBB triples per component | 0 |
| AAB / ABB witnessing words | 576 / 576 |
| Nonzero triple residue | 32 modulo 64 |

All four illustrative trace values in `MANUSCRIPT.md:74–81` equal exactly 32.

The independent subset calculation reproduced `MANUSCRIPT.md:93–102` in both components.

| Selected B labels | Maximum A labels | All surviving pairs | At maximum |
|---:|---:|---:|---:|
| 1 | 10 | 10,208 | 8 |
| 2 | 8 | 6,148 | 24 |
| 3 | 8 | 4,136 | 16 |
| 4 | 8 | 1,090 | 4 |
| 5 | 0 | 56 | 56 |
| 6 | 0 | 28 | 28 |
| 7 | 0 | 8 | 8 |
| 8 | 0 | 1 | 1 |

**Scope qualification.** Twelve is the exact maximum of the stated trace relaxation and a proved upper bound for actual simultaneous integrality. Attainment by a rational gauge remains unresolved. `README.md:7–10` and `MANUSCRIPT.md:104–106` correctly preserve this distinction.

### Part II — Core tensor rank

The proof in `MANUSCRIPT.md:112–169` is sound.

The coordinate selections and integer embeddings satisfy \(L_mD_m=I_8\). I independently checked every core coordinate and all 4,096 ambient embedding identities.

The support-counting argument gives

\[
7\cdot8\leq4r,
\]

so \(r\geq14\). Equality forces every first factor to restrict nontrivially on every qualifying three-dimensional subspace, with exactly eight active terms at every point of their union.

The inverse condition follows correctly from

\[
M_x=B_xC_x^{\mathsf T},
\qquad C_x^{\mathsf T}M_x^{-1}B_x=I_8.
\]

For independent verification, I enumerated subspaces using unique echelon bases and directly tested all \(89\cdot255^2=5,787,225\) eligible triples.

| Check | Independently reproduced |
|---|---:|
| Nonzero contractions | 255 |
| Invertible contractions | 72 |
| Qualifying three-dimensional subspaces | 16 |
| Distinct tight points | 52 |
| Eligible first factors | 89 |
| Passing triples | 6,216 |
| Distinct passing first factors | 41 |
| Dimension of their span | 6 |
| Nonzero annihilator bytes | 19, 167, 180 |

The target contraction at byte 19 has rows

`[132, 122, 98, 24, 132, 24, 55, 156]`.

Its entry at row 0, column 2 is one. This contradicts the vanishing forced by every candidate first factor.

Reduction modulo two preserves a decomposition with at most its original length, establishing the integer lower bound. Selection and embedding transfer the bound to the ambient remainder.

**The rank lower bound of 15 is established over both rings.** No exact-rank-17 claim is required by the proof.

## P1 (Important Verification / Spec Gaps)

### P1-1 — AST scanner permits floating-point arithmetic

**Locations:** `verify_bundle.py:32–42,146–200,307–321`; `verify_fmm_obstructions.py:294–295`.

The scanner rejects floating-point literals, ordinary division, prohibited identifiers and selected imports. Its accepted syntax still permits floating-point computations.

I experimentally confirmed acceptance of all these expressions.

| Accepted expression | Runtime result type |
|---|---|
| `2 ** -1` | `float` |
| `pow(2, -1)` | `float` |
| `json.loads("1.2")` | `float` |
| `sys.float_info.epsilon` | `float` |
| `os.stat(".").st_mtime` | `float` |

I also tested in-memory variants of the primary verifier's parity calculation containing floating-point intermediate arithmetic. The scanner accepted them, and their Part II output matched the original certificate exactly.

This establishes a real enforcement gap. Certificate equality cannot guarantee arithmetic exactness.

**Impact.** The shipped mathematical implementations use exact integer arithmetic. The defect concerns the scanner's ability to enforce that property against future source changes.

**Recommended fix.** Restrict exponentiation and numeric-producing calls to demonstrably exact operations, check permitted module attributes, and introduce live negative controls for the demonstrated cases. Document the scanner's precise guarantee.

### P1-2 — Several paired mutations implement different mathematical errors

**Locations:** `mutate_fmm_obstructions.py:19–33,46–49,65–79`; `verify_fmm_obstructions.py:124–145,199–237`; `independent_oracle.py:140–162,189–237`.

The suite states that each pair specifies the same semantic change. Several pairs fail that requirement.

| Pair | Primary mutation | Oracle mutation |
|---|---|---|
| 1 | Replaces one output-index comparison, leaving one coordinate unconstrained | Transposes the output coordinates |
| 2 | Accepts a term if any numerator is divisible by four | Requires every factor's content to be divisible by four |
| 7 | Removes AAB adjacency constraints | Removes ABB singleton exclusions |
| 13 | Replaces intersection with union | Corrupts affine right-hand-side elimination |

The differences are experimentally observable.

- Pair 1 produces two altered tensor supports differing by 48 positions in each direction.
- Pair 2 classifies 48 terms as integral in the primary program and zero in the oracle.
- Pair 7 produces different maximum profiles in the two programs.

For pair 7, the respective first-component profiles were

```text
Primary   [16, 16, 16, 16, 0, 0, 0, 0]
Oracle    [10,  8,  8,  8, 8, 8, 8, 8]
```

**Impact.** All 28 mutations genuinely trigger live mathematical checks. The stronger claim of 14 semantically matched mutation pairs is insufficiently supported.

I tested corrected in-memory counterparts for pairs 1, 2 and 7. All three produced the intended mathematical rejection.

**Recommended fix.** Define each mutation through a precise mathematical predicate or transformation, then implement that same transformation in both programs. Verify equivalence of the altered intermediate quantities where practical.

## P2 (Minor Polish / Hardening Improvements)

### P2-1 — Expand permanent dynamic crash coverage

**Locations:** `mutate_fmm_obstructions.py:94–101,180–195,208–215,243–270`; `BUNDLE_RECEIPT.json:4–15`.

The permanent crash controls omit `ValueError`, `KeyError`, `IndexError` and `RuntimeError`. Furthermore, the semantic crash counter recognizes only exception names present in `CRASHES`.

The current implementation correctly rejects unexpected failures through its strict exit-code and diagnostic checks. I independently injected six exception classes into both mathematical and certificate stages.

| Exception | Primary math | Oracle math | Primary certificate | Oracle certificate |
|---|---|---|---|---|
| `OSError` | Crash | Crash | Crash | Crash |
| `ValueError` | Crash | Crash | Crash | Crash |
| `TypeError` | Crash | Crash | Crash | Crash |
| `KeyError` | Crash | Crash | Crash | Crash |
| `IndexError` | Crash | Crash | Crash | Crash |
| `RuntimeError` | Crash | Crash | Crash | Crash |

All 24 controls were correctly separated from mathematical kills and certificate refusals.

**Recommended fix.** Incorporate these additional classes into the permanent controls and generalize unexpected-crash accounting. Update the receipt and documented counts accordingly.

### P2-2 — Narrow the description of automated manuscript verification

**Locations:** `README.md:3`; `MANUSCRIPT.md:74–81,91–102`; `verify_fmm_obstructions.py:90–113,279–291`; `independent_oracle.py:88–124,312–334`.

The README states that both programs independently recompute every finite check.

The programs recompute the underlying numerical certificates, but they do not explicitly bind every displayed manuscript example and aggregate table entry to its corresponding computed value. Their mathematical inputs come from the numerical JSON block.

I independently verified the displayed examples and aggregate tables, finding no numerical discrepancy.

**Recommended fix.** Describe the programs as independently recomputing the complete certificates, or add explicit checks for the displayed examples and aggregate summaries.

## Independent oracle and exactness assessment

The oracle satisfies the substantive zero-shared-helper-code requirement.

| Operation | Primary verifier | Independent oracle |
|---|---|---|
| Integrality | Exhaustive numerator divisibility | Product of factor contents |
| Remainder | Subtract integral summands | Sum fractional numerators |
| Trace evaluation | Dense matrix multiplication | Sparse closed walks |
| Components | Neighbourhood verification | Graph traversal |
| Subsets | Recursive branching | A-first subset enumeration |
| Invertibility | Binary elimination | Exhaustive linear-map evaluation |
| Subspaces | Independent triples | Lines and cosets |
| Candidate counting | Integer bitset intersections | Affine equation solving |

Relevant implementations appear in `verify_fmm_obstructions.py:128–388` and `independent_oracle.py:140–435`.

Both programs independently parse the manuscript tables. Certificate comparison occurs after mathematical recomputation, using canonical byte equality.

I additionally ran pure-math mode with certificate reads prohibited by an audit hook. Both programs succeeded, including separate Part I and Part II runs.

No floating-point reliance or optimization-dependent assertions were found in the shipped mathematical code.

## Verification engineering and replay results

| Property | Result |
|---|---|
| Exact nine-file inventory | PASS |
| SHA-256 coverage | 8/8 |
| Binary manifest CRLF rejection | PASS |
| Duplicate, missing and extra manifest entries | PASS |
| Symlink component walks across four entrypoints | PASS |
| Temporary-directory containment | PASS |
| Additional no-write containment probes | 36/36 |
| Live semantic mutation kills | 28/28 |
| Semantic pairing equivalence | **P1-2** |
| Certificate refusals | 28/28 |
| Built-in crash controls | 14/14 |
| Additional injected crashes | 24/24 |
| Crashes counted as kills | 0 |
| Built-in guard controls | 58/58 |
| AST enforcement completeness | **P1-1** |
| Bare assertions in shipped programs | 0 |
| Absolute workspace-path leakage | None found |
| Snapshot modifications or generated bytecode | None |

The relevant manifest and path implementations are in `verify_bundle.py:59–143,224–322`, `verify_fmm_obstructions.py:34–77`, `independent_oracle.py:35–85`, and `mutate_fmm_obstructions.py:108–162`.

### Three-mode stdout parity

Executed on Python 3.14.8 with the snapshot directory at `0555` and all nine files at `0444`.

| Interpreter flags | Exit code | Receipt digest match |
|---|---:|---|
| `-I -B` | 0 | Yes |
| `-I -O -B` | 0 | Yes |
| `-I -B -W error` | 0 | Yes |

All three bundle runs produced byte-identical stdout with SHA-256

```text
f311c061cb170d013a319bf7dfeda4ffc9961e00f755cc3ffed5e857f3a865df
```

Both mathematical programs also produced byte-identical pure-math output in all three modes, matching the certificate digest

```text
47bf9de0dedd3a983bbe7d955455c6e88868ba4e4dcbd9069a88ecf1d2604064
```

All eight manifest digests passed again after testing.

The audit was confined to the supplied standalone snapshot. External formula provenance and compatibility across other Python versions were not independently tested.

## Final assessment

The mathematical conclusions are supported by the proofs, the two independent implementations and a third exact recomputation. Neither P1 finding invalidates the current numerical results.

The bundle merits acceptance with targeted verification fixes, particularly the AST enforcement gap and the semantic mismatch between paired mutations.

VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:2
