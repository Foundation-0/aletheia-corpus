VERDICT: FAIL | P0:1 | P1:8 | P2:4

**The mathematical bound \(A(27,6,11)\le65719\) is sound.** I found no counterexample to the mathematical argument or defect in the 15 Lean arithmetic theorems. The release fails the requested verification standard because its supposedly read-only checker can overwrite the evidence it is checking, alongside material coverage and reporting defects.

I inspected all ten files and independently recomputed the mathematical results. No snapshot files were written or modified.

## P0 — Blocking defects

### P0.1 — Read-only verification can silently repair a corrupted certificate

**Locations:** `verify_a27_6_11.py:773–781,806`; `run_r4.py:154–158,183–196,221–230`; `run_r4.py:4–9`.

The verifier unconditionally attempts to open the certificate with `"wb"` whenever its filename ends in `.py`. The R4 runner launches three such verifier processes concurrently, including in `--check` mode.

Only the receipt and checksum file writes are guarded by `options.write`.

**Concrete failure:** On writable media, replace the certificate with `{}` while leaving the original receipt and checksum manifest intact. Running `--check` can regenerate the correct certificate before checking its digest, erase the corruption and return PASS. A missing certificate can similarly be recreated.

Concurrent truncation and rewriting also introduce an unnecessary race.

**Exact repair:** Make certificate generation a pure function returning canonical bytes. In default and `--check` modes, compare those bytes against the pre-existing file without opening anything for writing. Permit a single certificate write exclusively through an explicit generation mode, before generating the receipt and manifest.

This is a blocking verification-integrity defect, even though the mathematical certificate currently present is correct.

## P1 — Material defects

### P1.1 — The target Johnson PSD reduction is not machine-verified as claimed

**Locations:** `verify_a27_6_11.py:289–334,517–535`; `independent_checks.py:172–221,359–369`; `README.md:7–16`; `A27_6_11.lean:9–13`.

The scripts verify numerical orthogonality but do not establish that the proposed eigenvalues actually diagonalize the target Johnson adjacency matrices.

The small-scheme eigenfunction checks have a further weakness. They always select `words[0]`, making `hx` zero for most tested parameters.

| Checker | Reported identities | Identities with nonzero `hx` |
|---|---:|---:|
| Primary | 103 | 18 |
| Independent | 62 | 12 |

The remaining tests check cancellation but cannot distinguish correct from incorrect eigenvalues on their right-hand sides.

The variance-floor checks likewise sample bounded integer ranges and selected rational remainders. Their output describes these checks as exhaustive.

**Repair:** Verify the target kernels directly through the intersection numbers of \(J(27,11)\), establishing \(K_j^2=\lambda_j K_j\) with \(\lambda_j>0\). Choose nonzero eigenfunction evaluations in every small case. Describe the general variance argument as a mathematical proof supported by finite tests, or formalize it universally.

I independently checked the target kernel identities successfully.

### P1.2 — Independence is overstated

**Locations:** `independent_checks.py:95–128,342–355,430–498`; `verify_a27_6_11.py:58–90,608–667`; `run_r4.py:97–116`; `MANUSCRIPT.md:177–180`.

The independent checker genuinely uses separate integer arithmetic and does not consume the primary verifier's runtime output.

However, it repeats the complete supplied dual witness, the multiplier, expected constants, the same eigenvalue formulas, and essentially the same two-window binary-search algorithm.

The independence audit measures function names, equal long lines and a substring. It cannot establish algorithmic independence or absence of shared witness assumptions.

**Failure mode:** An identical conceptual error in the scan-window derivation could survive both implementations despite zero matching long lines.

**Repair:** Independently solve the dual linear system, recover the moment coefficients by inversion, and use a different scan argument. Otherwise qualify the claim as an independent implementation checking the same supplied witness.

Reusing a dual witness is mathematically legitimate because its feasibility is checked. It does not satisfy the stronger requested zero-witness-reuse standard.

### P1.3 — Eighteen mutations directly alter acceptance assertions

**Locations:** `mutate_a27_6_11.py:59–66,70–73,77–84,91–94,106–118,130–141,147–156,160–171,176–179,191–194`; `README.md:28–30`.

I classified all 50 substitutions. **18 directly replace `require(...)` predicates.**

For example:

- `orth-count` changes the expected identity count.
- `slope-sign` reverses the required slope signs.
- `scan-crossval` changes equality to inequality.
- `scan-ties` changes the expected tie count.
- `t-text` changes the expected string inside the check itself.

These demonstrate that deliberately falsified acceptance predicates fail. They provide considerably weaker evidence than independently detecting corrupted computations.

Four additional mutants specifically test source discipline, including an inserted bare assertion.

**Repair:** Separate assertion-integrity, lint, claim-text and argument-refusal tests from mathematical mutations. Replace the 18 predicate edits with mutations of the calculated quantities, iteration domains, signs, normalization factors or witness data while preserving the original acceptance predicates.

The reported count of 50 killed mutants is numerically correct.

### P1.4 — Unexpected exceptions can be classified as semantic kills

**Location:** `mutate_a27_6_11.py:216–241`.

The ordinary mutant classification accepts exit status 1 and a matching first `FAIL` line without examining stderr.

I reproduced a counterexample using a single in-memory substitution equivalent to:

```python
print("FAIL dual_feasibility synthetic")
raise RuntimeError()
```

The actual classification was:

```text
('probe', 'logic', 'killed', 'dual_feasibility')
```

A second probe raising an exception after a genuine diagnostic was also classified as killed.

**Repair:** Require empty stderr, the exact expected exit status and a valid terminal semantic-failure diagnostic. Use a dedicated structured result or distinct exit code for caught `VerificationError` failures. Reject unexpected tracebacks regardless of stdout.

All 50 supplied mutants completed without unexpected exceptions in my instrumented execution. The defect concerns the classifier's guarantee.

### P1.5 — Incomplete checksum coverage and noncanonical receipt acceptance

**Locations:** `run_r4.py:37–38,119–130,198–225`; `SHA256SUMS.txt:1–8`.

The manifest covers eight files. It omits `R4_RECEIPT.json` as well as itself. It also lacks a directory-inventory check rejecting additional files.

The receipt is compared as a parsed JSON object, allowing byte-level changes and even certain type changes.

**Reproduced examples:** Both of these modified receipt fragments compare equal to the expected parsed receipt:

```json
"pycache": false
```

```json
"pycache": 1, "pycache": 0
```

Python treats `False == 0`, and the JSON decoder retains the final duplicate key.

**Repair:** Compare canonical receipt bytes directly. Generate the receipt first, include its digest in `SHA256SUMS.txt`, and require an exact directory inventory. The checksum manifest itself can remain the sole self-reference exception.

### P1.6 — No host-path or internal-ID rejection gate

**Locations:** `run_r4.py:137–152,198–205`; `verify_a27_6_11.py:220–253`.

The hygiene audit checks selected Python AST constructs. It contains no host-path or internal-identifier detector and does not perform textual hygiene checks on the manuscript, README, Lean source or JSON.

I confirmed that adding a synthetic absolute host path and internal identifier to the verifier in memory still returns PASS.

**Repair:** Add an explicit release-text audit covering every distributed file, with defined forbidden patterns and positive and negative regression tests. Digest changes alone cannot enforce hygiene when regenerating the seal.

I found no actual host-path or internal-ID leakage in this snapshot.

### P1.7 — Incorrect prior-art comparison and unsupported historical attribution

**Locations:** `MANUSCRIPT.md:13–18,72–73,156–158,192–200`; `README.md:7–10`; `verify_a27_6_11.py:11–12`.

The manuscript states that the LP ceiling \(66079\) already beats the published table entry \(66078\). This reverses the comparison.

The actual sequence is:

| Bound | Value | Improvement over 66078 |
|---|---:|---:|
| Ordinary Delsarte LP | 66079 | −1 |
| Published table | 66078 | 0 |
| Single-set variance method | 65756 | 322 |
| Combined variance method | 65719 | 359 |

[Brouwer's constant-weight table](https://aeb.win.tue.nl/codes/Andw.html) confirms 66078 and attributes that entry to Kang, Kim and Toan. Their [Theorem 22](https://arxiv.org/pdf/1108.5104) explicitly reports 66078, with 66079 as the previous upper bound.

The supplied bibliography omits that primary reference.

I verified 65756 mathematically at \(t=0\). I could not independently establish its provenance as an earlier result from the supplied references or external searches.

**Repair:** Correct the reversed comparison, cite Kang–Kim–Toan directly, and cite the earlier projection argument or describe 65756 as the single-set baseline obtained here. Qualify any global record claim pending documented prior-art coverage.

### P1.8 — Certificate parameters are insufficiently bound to the theorem

**Locations:** `verify_a27_6_11.py:52–53,349–362,723–733,741–744`.

`DMIN` is emitted in the certificate but its relationship to `DELTA` and the theorem string is never checked.

I executed two independent in-memory mutations:

| Mutation | Verifier result |
|---|---|
| `DMIN = 4` | PASS |
| `DELTA = 4` | PASS |

The first produces certificate metadata incompatible with the theorem. The second weakens the dual-row coverage.

The danger is concrete. For distance 4, partition all weight-11 words by their coordinate sum modulo 27. Each residue class has minimum distance at least 4, and some class has at least

\[
\binom{27}{11}/27=482885
\]

words. Consequently a distance-4 interpretation of the claimed upper bound would be false.

**Repair:** Explicitly verify the target tuple, derive `DELTA` from `DMIN`, bind the theorem text to the actual parameters, and add both parameter mutations to the suite.

## P2 — Minor defects

1. **`MANUSCRIPT.md:37–38`** — Specify \(M>0\) before dividing ordered pair counts by \(M\). Handle the empty code separately.

2. **`MANUSCRIPT.md:143–144`** — The uncleared left-hand side is rational. At 65720 it equals \(33006596968125/68\). Say that both sides can be evaluated using cleared integer arithmetic.

3. **`verify_a27_6_11.py:57`** — The comment describing 165 as words per test set reverses the incidence relation. It is the number of test sets per word.

4. **`README.md:53–55`** — Qualify the argument-refusal statement to cover the three computational scripts. The R4 runner deliberately accepts `--check`, `--write` and help options.

## Verified Strengths

### 1. The Johnson and Delsarte reduction is mathematically valid

I independently computed the eigenvalue table using an alternative dual-Hahn expression and verified all 144 orthogonality relations.

I also checked positivity directly, without assuming the eigenbasis assertion in the manuscript.

For words \(U,V\) at Johnson distance \(s\), partition the ground set into four regions of sizes

\[
11-s,\quad s,\quad s,\quad16-s.
\]

An intermediate word taking \(u,a,b,d\) points from these regions contributes multiplicity

\[
\binom{11-s}{u}\binom{s}{a}\binom{s}{b}\binom{16-s}{d},
\qquad u+a+b+d=11.
\]

Summing these multiplicities against the two kernel entries verified, for every \(j,s\),

\[
K_j^2=
\frac{\binom{27}{11}}
{\binom{27}{j}-\binom{27}{j-1}}K_j.
\]

The scalar is positive and the matrices are symmetric. Hence every \(K_j\) is positive semidefinite and every \(D_j\ge0\).

### 2. The LP ceiling is exactly 66079

I solved the dual equations independently and recovered the supplied multipliers.

I also obtained a feasible ordinary LP primal distribution:

\[
\begin{aligned}
(B_0,\ldots,B_{11})={}&(1,0,0,1936/3,7832/3,54208/5,\\
&91168/5,19360,10758,84832/27,\\
&63184/135,848/45).
\end{aligned}
\]

Its Delsarte transform is

\[
(66079,0,0,0,0,0,0,0,0,136/75,34/15,0).
\]

Thus the primal and dual objectives agree exactly. The ordinary LP optimum is 66079.

### 3. Both moment expansions and the necessary condition are correct

I independently recovered \(f_j,g_j\) by solving the moment expansion systems and recomputed \(P_s\) by inclusion-exclusion.

All 24 target identities agree with the certificate.

For integer-valued \(Z\) of mean \(k+r\),

\[
\operatorname{Var}(Z)-r(1-r)
=\mathbb E[(Z-k)(Z-k-1)]\ge0.
\]

Applying this to \(X\) and \(X+Y\), using their stated means, gives the claimed necessary condition for every applicable code:

\[
\boxed{
(1-t)a(C-a)+\frac t2b(C-b)
\le H(t)CM(66079-M)
}
\]

for \(0\le t\le1\).

The normalization, ordered-pair counts, centering and covariance factor are correct.

### 4. The exact boundary and complete exclusion hold

At \(M=65720\),

\[
a=1963500,\qquad b=1706925.
\]

| Quantity | Exact value |
|---|---:|
| Floor side multiplied by 1156 | 561112148458125 |
| Bound side multiplied by 1156 | 560581084800000 |
| Difference | 531063658125 |
| Reduced deficit | \(531063658125/1156\) |
| Gap at 65719 | \(-180924915600/289\) |

I independently checked every size through 66079. Exactly 360 consecutive sizes fail, beginning at 65720. The minimum positive gap occurs at 65720.

Every larger size is excluded by the dual ceiling. Independently, any larger code would contain a 65720-word subcode preserving length, weight and minimum-distance requirements. No puncturing, shortening or monotonicity assumption is necessary.

### 5. Multiplier optimality is correct

The independently recovered crossing is

\[
t_*=\frac{19}{68},\qquad H(t_*)=\frac{800}{86411}.
\]

The active slopes are exactly

\[
-\frac{1280}{289731},\qquad \frac{140}{96577}.
\]

The other six ratios are strictly lower at the crossing. The opposite slope signs establish the unique global minimum of \(H\).

I also reproduced the scan using a different argument.

| Scan invariant | Verified result |
|---|---:|
| Reduced fractions | 7807 |
| Best bound | 65719 |
| Ties | 48 |
| Worst bound | 65798 |
| Worst multiplier | 1 |
| Bound at \(5/18\) | 65719 |
| Bound at \(t=0\) | 65756 |

A stronger conclusion is available for this particular necessary condition. The first ratio dominates on \([0,19/68]\), and the second dominates on \([19/68,1]\), as verified by endpoint comparisons of the affine ratios. For each fixed \(M\), the gap is consequently affine on each interval. Checking the three endpoints establishes that no real multiplier in \([0,1]\) excludes any size through 65719.

### 6. All 15 Lean theorems are genuine and axiom-free

**Locations:** `A27_6_11.lean:45–104`.

I executed Lean 4.37.1 successfully, checked `#print axioms` for every theorem, and performed an in-memory fresh kernel replay of all 69,447 declarations, including all 25 local declarations.

The replay succeeded. Every theorem reported zero axiom dependencies.

- No `sorry`, custom axioms or `native_decide`.
- Correct denominator clearing with \(691288=598\cdot1156\).
- Correct full deficit \(317576067558750\).
- `Fin 360` covers exactly 65720–66079.
- `Fin 323` covers exactly 65757–66079.
- Natural-number subtraction introduces no truncation error within the quantified intervals.

The theorems establish meaningful finite arithmetic contradictions. Their formal scope ends at the arithmetic core. The universal combinatorial reduction remains a mathematical argument outside Lean, as the Lean file itself acknowledges.

### 7. Execution, parity and snapshot integrity

I exercised the R4 logic with the primary verifier supplied through stdin, suppressing its certificate-writing branch to honor the read-only instruction. The other computational scripts and mutation subprocesses executed normally.

| Check | Result |
|---|---|
| All ten files inspected | PASS |
| Eight listed SHA256 digests | PASS |
| Certificate digest agreement | PASS |
| Three scripts × three interpreter modes | PASS |
| Byte-identical stdout per script | PASS |
| Empty stderr and zero exit for successful runs | PASS |
| Twelve bad-argument probes | PASS |
| Supplied mutants killed | 50/50 |
| Observed unexpected mutant crashes | 0 |
| Bare assertions in four distributed Python sources | 0 |
| Actual host paths or internal IDs found | 0 |

The read-only-adapted R4 execution reproduced the stored receipt. The unmodified `--check` command was deliberately not executed because source inspection established that it attempts writes.

**Final assessment:** The mathematical theorem and the Lean arithmetic certificate withstand independent hostile verification. The published verification bundle does not yet meet its claimed release-integrity, mutation-coverage and independence guarantees. The P0 defect must be repaired before accepting the release seal.
