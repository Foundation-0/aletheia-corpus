# Independent re-audit verdict

## 1. OVERALL VERDICT — `PASS_WITH_FIXES`

**Release recommendation: HOLD pending corrections.**

The revised package passes all four prescribed replay commands. The Lemma 6 repair is mathematically sound, and Proposition 10’s necessary threshold is correct.

However, **two blockers remain open**. The exact threshold attainability claim is stronger than Proposition 9 currently proves, and adversarial testing exposed weaknesses in subprocess and JSON validation. Two of three fresh semantic mutations survived.

All audit work was performed read-only.

## 2. POINT-BY-POINT CLOSURE TABLE

| Item | Status | Independent finding |
|---|---|---|
| **B1** | **CLOSED** | Correct outside-only trace encoding, separate accounting for vertices in \(A\), corrected constant, and valid induction. |
| **B2** | **OPEN** | Read-only execution succeeds. Malformed or inconsistent child results can still be accepted or cause exceptions. Inventory pinning is incomplete. |
| **B3** | **OPEN** | Proposition 10 is sound. Proposition 9 does not establish the claimed exact endpoint under the stated speed convention. |
| **W1** | **OPEN** | Infeasible partitions are explicitly discarded in Case 2, but \(X\) has already been defined earlier. Minor editorial defect. |
| **W2** | **CLOSED** | Asymptotic speed family, finite multiplicative constant, and the three-vertex obstruction are correctly stated. |
| **W3** | **OPEN** | Several strengthened checks are meaningful, but structural threshold tests remain tautological and the non-dyadic inequality is incorrect. |
| **W4** | **CLOSED** | Interpreter flags propagate correctly. All six invalid/mixed CLI probes exit 2 cleanly. |
| **W5** | **CLOSED** | Source inventory and qualified provenance statements are supported. Novelty remains appropriately provisional. |

### Additional defects identified

| ID | Severity | Finding |
|---|---|---|
| D1 | Major | Exact endpoint attainability requires a stronger counting argument. |
| D2 | Major | The mutation harness accepts certain contradictory failure reports as genuine kills. |
| D3 | Moderate | The report gives an incorrect mutation inventory. |
| D4 | Moderate | The non-dyadic \(C_1\) test checks the wrong exponent. |
| D5 | Moderate | A prohibited model-associated identifier remains in `run_r4.py`. |
| D6 | Minor | The closure test overstates what its degree-one comparison establishes. |

## 3. Mathematical re-audit

### B1 — Lemmas 6 and 7, Theorem 5

**CLOSED.**

`MANUSCRIPT.md`, lines 158–184, correctly resolves the original collision.

- For \(w\notin A\), every distance to \(A\) is positive. The first occupied level recovers the distance exactly, with an empty column encoding \(r+1\).
- For \(w\in A\), the manuscript explicitly acknowledges the \(K_2\) collision.
- Such vertices contribute at most \(|A|\) additional profiles.

Consequently,

\[
|\{d_r(w,\cdot)|_A:w\in V(G)\}|
\le (K_0r+1)|A|.
\]

The auxiliary-class partition count, the representative selection, the decoding step and the division by \(s!\) all withstand inspection.

In particular, the decoder retains \(A\) itself alongside the outside representatives. This prevents the original zero-versus-one ambiguity from reappearing.

The induction establishes Theorem 5, conditional on the cited SZZ main theorem.

### B3 — Proposition 10

**The necessary threshold proof passes independently.**

| Proof component | Finding |
|---|---|
| Minimal realization | Valid by heredity and minimum vertex count. |
| Nonterminal bound | Valid because the union of selected shortest paths suffices to retain every required adjacency. |
| Essentiality | Valid because vertex deletion cannot create a new terminal adjacency. |
| Rigidity | Valid because every essential vertex lies on every shortest path for some terminal pair. |
| Labelled counting | Valid after fixing the terminal labels. |
| Logarithmic comparison | Correct for fixed \(r\) and \(\delta\). |

The manuscript could make one implicit step explicit. Every nonterminal must belong to the selected path union, since deleting a vertex outside that union preserves all selected paths.

For rigidity, a terminal-fixing automorphism preserves the set of shortest paths between the relevant terminals. The essential vertex occupies the same unique distance position on each such path, so it is fixed.

The resulting inequality is valid:

\[
\binom{\binom m2}{b}
\le
\sum_{s=0}^{(r-1)b}
\frac{C^{m+s}((m+s)!)^{1+\delta}}{s!}.
\]

Taking \(C\ge1\), consecutive summands have ratio

\[
C\frac{(m+s+1)^{1+\delta}}{s+1}\ge1.
\]

Thus the largest summand occurs at the stated endpoint. With \(b=\lceil m\log m\rceil\), the comparison gives

\[
(1-o(1))b\log b
\le
(\delta(r-1)+o(1))b\log b,
\]

and therefore

\[
\boxed{\delta\ge\frac1{r-1}}.
\]

### D1 — Exact endpoint attainability

**This is the remaining mathematical blocker.**

Proposition 9 establishes

\[
|(\mathcal S_\ell)_N|
\le C^N(N!)^{1+1/\ell}.
\]

Lines 202 and 224 subsequently use the stronger conclusion

\[
|(\mathcal S_\ell)_N|
=O((N!)^{1+1/\ell}).
\]

The exponential factor cannot simply be absorbed into a fixed multiplicative constant.

The quantifier order is correct, but the suggested choice \(\ell=\lceil1/\delta\rceil\) encounters this problem whenever \(1/\delta\) is an integer.

For the existential statement alone, choosing \(\ell>1/\delta\) resolves the issue.

**The exact endpoint can also be recovered by refining the existing proof.** Let \(a\) be the number of retained branch vertices. Record their set as part of the forest encoding. Then

\[
b\ell\le N-a,
\]

and the deleted edges have at most \(a^b\) possible endpoint maps. Hence

\[
|(\mathcal S_\ell)_N|
\le
4^N(N+1)^{N-1}
\max_{1\le a\le N}a^{(N-a)/\ell},
\]

with the branch-free case covered by the forest count.

Define

\[
q_N=\max_{1\le a\le N}\frac{a^{1-a/N}}N.
\]

For every fixed \(0<\eta<1\), splitting at \(a=\eta N\) gives

\[
q_N\le\max\{\eta,N^{-\eta}\}.
\]

Therefore \(q_N\to0\). Using \(N^N\le e^NN!\), the refined count becomes

\[
|(\mathcal S_\ell)_N|
\le
e\left(4e^{1+1/\ell}q_N^{1/\ell}\right)^N
(N!)^{1+1/\ell}.
\]

This even yields little-\(o\) of the desired factorial bound.

**The endpoint claim is repairable using the same construction. The necessary refinement is absent from the audited manuscript.**

### W1 and W2 — Slow-factorial argument

**W1:** Line 95 explicitly discards impossible partitions, but lines 71–73 have already introduced \(X\). Move the feasibility guard immediately before equation (1). The current ordering does not invalidate the substantive Case 2 argument.

**W2:** The speed-family distinction is correct. I independently recovered seven labelled three-vertex graphs in the subdivision closure. For example,

\[
6^{13}=13\,060\,694\,016
<
13\,841\,287\,201=7^{12},
\]

so \(\varepsilon=1/12\) already witnesses the stated obstruction.

I found no further substantive defect in the first-moment construction, the two-case asymptotic estimate, the simultaneous probabilistic argument or the improved upper bound.

## 4. Independent read-only replay receipt

Environment was Python 3.14.8 with `PYTHONDONTWRITEBYTECODE=1` and a read-only filesystem mount.

### Prescribed commands

| Exact command | Exit | Result |
|---|---:|---|
| `sha256sum -c SHA256SUMS.txt` | 0 | All six entries matched |
| `python3 -I -B verify_szz_powers.py` | 0 | 18 checks, 240,172 cases |
| `python3 -I -B mutate_szz_powers.py` | 0 | 60 killed |
| `python3 -I -B run_r4.py --check` | 0 | Runs PASS, receipt match True, sums match True |

**Filesystem integrity:** Before-and-after content and metadata fingerprints matched exactly. No `__pycache__` was created. No workspace files were created, modified or deleted.

### Independently recomputed verifier counts

| Check | Cases | Check | Cases |
|---|---:|---|---:|
| decode | 167,008 | relabel | 2,048 |
| partitions | 1,830 | auxiliary | 5,783 |
| binomial_sum | 3,075 | subdivision_power | 216 |
| closure | 52 | forest_bound | 64 |
| first_moment | 296 | case_one | 32,608 |
| case_two | 3,091 | dyadic_sum | 4,004 |
| edge_moments | 518 | traces | 6,420 |
| upper_distinct | 2,368 | falling | 2,400 |
| constants | 3,055 | fixed_r_threshold | 5,336 |
| **Total** | **240,172** | **Checks** | **18** |

These are the actual reported case counts. Some cases have limited mathematical content, as detailed below.

### Mutation inventory

I recomputed the inventory directly from the JSON results.

| Category | Actual |
|---|---:|
| Semantic | **41** |
| Pinned-count | **18** |
| Manifest | **1** |
| Total | **60** |
| Killed | 60 |
| Survived | 0 |
| Misattributed | 0 |
| Crashed | 0 |
| Bad anchors | 0 |
| Checks with semantic coverage | 18/18 |

The report at line 40 incorrectly states **43 semantic, 17 pinned-count, 1 manifest**, which sums to 61.

R4 pins the overall total and outcome tally. It does not independently pin the three mutation-kind counts or the identities of individual mutations. The stored output hashes provide additional regression protection.

### R4 interpreter parity

| Mode | Arguments | Result |
|---|---|---|
| Plain | `-I -B` | PASS |
| Optimized | `-I -O -B` | PASS |
| Warnings | `-I -B -W error` | PASS |

All three modes reproduced the stored outputs.

I also directly observed actual mutant child launches under plain, optimized, warnings-as-errors and combined optimized/warnings modes. The child interpreter settings matched the parent settings in all four experiments.

### CLI rejection probes

| Script | `--bogus` | `-h --bogus` |
|---|---:|---:|
| `verify_szz_powers.py` | 2 | 2 |
| `mutate_szz_powers.py` | 2 | 2 |
| `run_r4.py` | 2 | 2 |

All six probes produced usage output, empty stderr and zero tracebacks.

### Fresh adversarial mutations

All three mutations were executed from modified in-memory source using `python3 -I -B - --json`.

| Fresh mutation | Exit | Outcome |
|---|---:|---|
| Change outside auxiliary trace membership from \(d\le i\) to \(d<i\) | 1 | **KILLED** at `auxiliary` |
| Remove the \(a^{b_1}\) factor from the larger closure-bound calculation | 0 | **SURVIVED** all 240,172 cases |
| Replace the structural nonterminal bound by \((r-2)b\) | 0 | **SURVIVED** all 240,172 cases |

**Fresh mutation result: 1/3 killed, 2/3 survived.**

The third mutation is particularly significant. The proposed mutated bound is false even for a three-vertex path with its endpoints as terminals and \(r=2\).

## 5. B2 — Adversarial subprocess and JSON validation

I injected synthetic subprocess results into the unmodified harness functions in memory.

| Injected condition | Actual behavior | Assessment |
|---|---|---|
| Invalid JSON syntax | Structured failure | Correct |
| Nonzero R4 child exit | Structured failure | Correct |
| Nonempty R4 child stderr | Structured failure | Correct |
| Explicit JSON `FAIL` with R4 exit 0 | Structured failure | Correct |
| Mutant exit 0 with matching JSON `FAIL` | `KILLED` | **Defect** |
| Mutant exit 1 with missing status and matching failure name | `KILLED` | **Defect** |
| Mutant JSON array | `AttributeError` | **Defect** |
| R4 JSON `null` | `build()` reports PASS | **Defect** |
| R4 JSON missing status with expected counts | `build()` reports PASS | **Defect** |
| R4 JSON array | `AttributeError` | **Defect** |
| Invalid UTF-8 JSON | `UnicodeDecodeError` | **Defect** |

The existing stored receipt would catch several changed outputs during ordinary `--check` execution. The underlying validation remains insufficient, particularly when generating a new receipt.

Required corrections include mandatory object schemas, explicit status/exit consistency, structured malformed-output handling and independently pinned mutation-kind counts.

## 6. W3 — Strengthened finite checks

| Check | Assessment |
|---|---|
| `auxiliary` | **Sound.** Reproduces the collision, checks outside recovery, injectivity and the corrected bound. |
| `forest_bound` | **Meaningful but limited.** All six larger parameter choices genuinely fall below the universe of labelled graphs. Direct enumeration is restricted to smaller cases. |
| `closure` | **Partial.** Direct generation agrees with the intrinsic description. The degree-one necessity claim is inadequately tested. |
| `case_two` | **Partial.** The feasibility guard and arithmetic grids are meaningful. The description overstates coverage of the full \(\gamma,C_1,C_2\) chain. |
| `dyadic_sum` | **Defective.** The non-dyadic calculation uses the wrong exponent. |
| `exp_bounds` | **Sound.** Term rejection and rational tail calculation are valid. |
| `fixed_r_threshold` | **Partial.** The numerical counting witnesses work. The structural and automorphism checks are largely tautological. |

### Non-dyadic exponent defect

At \(\varepsilon=1/2\), the stated target is

\[
(1+\log_2 y)^{3/2}y^{-1/32}\le2^8.
\]

Raising to the 32nd power requires

\[
(1+\log_2 y)^{48}\le2^{256}y.
\]

Lines 416–421 instead use \(y^3\), testing

\[
(k+2)^{48}\le2^{256+3k}.
\]

The correct sufficient inequality is

\[
\boxed{(k+2)^{48}\le2^{256+k}}.
\]

I independently checked this stronger inequality for every integer \(0\le k\le2000\). All passed.

### Closure degree-one factor

At \(N=4\), the actual comparison is

\[
38\le123<158,
\]

where 38 is the direct closure count, 123 is the encoding count without the degree-one factor, and 158 is the complete encoding count.

This establishes that the factor changes the calculation. It does not establish its necessity for the asserted upper bound.

### Fixed-radius structural checks

Lines 631–633 effectively assign

```python
max_nonterminals = (r - 1) * b_edges
```

and then compare that value with itself.

The path-position checks test integer loop indices. The distinct-family checks compare distinct input edge sets. Neither exercises an actual terminal-fixing automorphism or constructs a minimal realization.

To independently assess the underlying mathematics, I performed an additional exhaustive in-memory enumeration.

| Independent structural experiment | Count |
|---|---:|
| Graph/terminal/radius configurations examined | 402,840 |
| Deletion-minimal realizations | 25,764 |
| Realizations with multiple nonterminals | 4,386 |
| Tight nonterminal bounds | 184 |
| Distinct nonterminal labellings checked | 31,662 |
| Bound violations | **0** |
| Rigidity violations | **0** |

This supports Proposition 10 independently of the weak packaged structural tests.

I also independently recomputed the \(m=31,b=107,r=2,C=2\) counting witness. Both intended strict inequalities hold.

## 7. W5 — Source inventory and provenance

The source directory contains exactly **15 files**.

| Inventory | Count |
|---|---:|
| arXiv HTML, PDF, extracted text and source archive | 4 |
| Extracted TeX files, including five figure files | 10 |
| Zenodo API response | 1 |

Additional verification established that:

- All ten extracted TeX files match their archive members byte-for-byte.
- The PDF text matches a fresh in-memory `pdftotext -layout` extraction.
- The local Zenodo response records HTTP 410, the stated removal date, removal reason and citation.
- No Zenodo tombstone HTML file is present.

The [source paper](https://arxiv.org/abs/2611.15299) supports the stated original problem and slow-factorial gap. The public [issue #3658](https://github.com/1337isnot1337/solved-conjectures/issues/3658) confirms the earlier affirmative claim and the representative-pattern proof idea.

| Tag | Assessment |
|---|---|
| `N0` | Appropriate attribution for the powers result and distance-complexity consequence. |
| `N1` | Reasonable attribution for the refinements, subject to correcting the endpoint proof. |
| `N2_provisional` | Appropriately qualified. Independent novelty certification remains unavailable. |

The external Zenodo record could not be independently retrieved. The manuscript honestly discloses that limitation. I also could not independently establish every historical repository-absence claim.

## 8. Exact arithmetic and public hygiene

Independent AST inspection of all three Python files gave the following results.

| Criterion | Result |
|---|---:|
| Float literals | 0 |
| Float constructor references | 0 |
| Complex literals or constructors | 0 |
| Bare assertions | 0 |
| Arithmetic true divisions | 0 |
| `/home/` leaks | 0 |
| Path-joining `/` expressions | 7 |
| Model-associated identifier leaks | **1** |

The seven slash expressions are legitimate `pathlib` joins.

The remaining hygiene defect occurs in `run_r4.py:20`, which contains the literal report filename `OPUS66_SZZ_POWERS_REPORT.md`.

Rename the report to a neutral public filename, update its reference and regenerate the checksums before release. The manuscript’s public bibliographic identifiers and required novelty tags are legitimate provenance.

## 9. RELEASE RECOMMENDATION

**HOLD — `PASS_WITH_FIXES`.**

Before release:

1. Incorporate the refined branch-count argument establishing exact endpoint attainability.
2. Enforce strict subprocess exit and JSON schema validation.
3. Replace the tautological threshold tests with actual minimal-realization and rigidity checks.
4. Correct the non-dyadic exponent and strengthen closure-factor coverage.
5. Move the feasibility guard before equation (1).
6. Correct the mutation inventory to **41 semantic + 18 pinned-count + 1 manifest**.
7. Remove the residual model-associated filename and regenerate the receipt and checksums.

The main slow-factorial result and repaired Lemma 6 withstand this re-audit. Proposition 10’s necessary threshold also withstands independent mathematical and computational scrutiny. The outstanding defects are concrete and repairable.

**No files were modified.**
