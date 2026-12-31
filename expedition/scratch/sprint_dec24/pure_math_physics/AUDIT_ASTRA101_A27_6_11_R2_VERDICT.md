VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:3

**The mathematical bound \(A(27,6,11)\le65719\) is sound.** I independently reproduced the decisive arithmetic, verified the combinatorial reduction, and successfully replayed all 15 Lean theorems in a fresh kernel environment.

The two material defects concern release hygiene and the reproducibility of the tampering tests. Neither invalidates the mathematical result.

I inspected all 11 files present, including the additional `probe_release.py`. No files were written or modified.

## P0 — Blocking defects

**None found.**

No mathematical counterexample, unsound Lean declaration, circular numerical witness, fabricated certificate, or crash counted as a semantic mutation kill was found.

## P1 — Material defects

### P1-1. The release tampering probe inherits read-only permissions

**Location:** `probe_release.py:26–34`, `README.md:41–42,52`

The probe creates disposable copies using `shutil.copy2`, which preserves source permission bits. All 11 supplied files have mode `0444`.

The subsequent `target.write_bytes(replacement)` opens the copied file for writing. Under ordinary unprivileged POSIX permissions, this raises `PermissionError` before the intended tampering test reaches the runner.

For example, the very first case at `probe_release.py:77` attempts to overwrite the copied read-only certificate.

I verified the source permissions and the installed Python implementation of `copy2`, `copystat`, and `Path.write_bytes`. I did not execute the temporary-directory probe because the audit explicitly prohibits file creation.

**Exact repair:** Replace line 29 with

```python
shutil.copyfile(path, copy / path.name)
```

Alternatively, explicitly grant owner-write permission to each disposable copy before tampering. Keep the original release untouched and take the comparison snapshot after constructing the corrupted fixture.

### P1-2. Host-path and internal-ID rejection is incomplete

**Location:** `run_r4.py:33–35,93–115`

The filter recognizes only two Unix directory prefixes and a finite collection of case-sensitive internal identifiers.

I directly exercised `audit_release_text` in memory.

| Test input | Actual result |
|---|---|
| `[REDACTED_SECRET:unix_home_path]/x` | Rejected |
| `[REDACTED_SECRET:macos_users_path]/x` | Rejected |
| `/tmp/work/data` | Accepted |
| `/root/private` | Accepted |
| `/mnt/data/file` | Accepted |
| `C:\Users\person\data` | Accepted |
| `SOL-123` | Rejected |
| `sol-123` | Accepted |
| `Track Support` | Rejected |

The final example also demonstrates an unintended false positive.

The ten built-in refusal probes pass, but their coverage follows the same narrow pattern list as the implementation.

**Exact repair:** Define the prohibited path classes explicitly, extend detection to common Unix absolute paths, Windows drive and UNC paths, and home-directory shorthand, and apply token boundaries and the intended case policy to internal IDs. Add independent positive and negative fixtures covering these cases.

**No actual leaked host path or internal ID was found in either manuscript or README.** This finding concerns enforcement coverage.

## P2 — Minor defects

### P2-1. Fresh Lean replay is not reproducible from the supplied commands

**Location:** `README.md:33–35,44–54`, `MANUSCRIPT.md:199–200`, `A27_6_11.lean:5–7`

The bundle describes fresh kernel replay. The documented `lean A27_6_11.lean` command performs ordinary elaboration and kernel checking. No separate replay driver or invocation is supplied, and R4 does not launch Lean.

I independently performed the advertised replay successfully.

**Fix:** Include a reproducible replay invocation or driver, identify the tested Lean version, and distinguish ordinary compilation from independent declaration replay.

### P2-2. The mathematical mutation category includes a bookkeeping mutation

**Location:** `mutate_a27_6_11.py:49–50`, `README.md:29–31`

The `orth-recording` mutant changes the identity counter while leaving every orthogonality calculation intact. It is correctly killed by the identity-count check.

This is legitimate coverage testing, although calling every mutant mathematical slightly overstates the category.

**Fix:** Describe the 56 cases as mathematical, computational, and coverage mutations, or separately classify bookkeeping mutations.

The snapshot genuinely contains 56 cases in `MATH`, exceeding the 50 mentioned in the audit request.

### P2-3. Division hygiene wording is imprecise

**Location:** `verify_a27_6_11.py:4–6,139,277`

The verifier reports zero divisions, although exact integer floor division occurs at lines 51, 571, 573, 645 and elsewhere.

The AST checker correctly prohibits true division while permitting integer floor division.

**Fix:** Replace “0 divisions” with “0 true-division operators” and make the corresponding docstring wording consistent.

## Verified strengths

### 1. Mathematical derivation

**Johnson distance and positivity — verified.**

For weight-11 words,

\[
d_H(X,Y)=2|X\setminus Y|.
\]

Consequently, minimum Hamming distance six implies \(B_1=B_2=0\). The stated distance distribution uses ordered pairs and has \(B_0=1\), \(\sum_s B_s=M\).

The four-region enumeration in `verify_a27_6_11.py:318–345` correctly counts intermediate words. The independent enumeration at `independent_checks.py:202–229` gives the same scaled kernel identities.

For every \(j\),

\[
K_j^2=\lambda_jK_j,\qquad
\lambda_j=\frac{\binom{27}{11}}
{\binom{27}{j}-\binom{27}{j-1}}>0.
\]

Symmetry therefore gives

\[
MD_j=c^\mathsf{T}K_jc
=\frac{\|K_jc\|^2}{\lambda_j}\ge0.
\]

This establishes positivity for every nonempty code. The empty code satisfies the bound trivially.

**LP ceiling — verified independently.**

I reconstructed the normalized Johnson eigenfunctions using the radial three-term recurrence, independently of both supplied eigenvalue implementations. I recovered the supplied dual coefficients and the exact objective.

The dual identity is

\[
\sum_{j=1}^{11}y_jD_j
=66078-(M-1)=66079-M.
\]

All multipliers are nonnegative. Hence \(M\le66079\).

I also independently recovered a feasible primal distribution whose transform is

\[
(66079,0,0,0,0,0,0,0,0,136/75,34/15,0).
\]

Thus the ordinary LP optimum is exactly 66079.

### 2. Moment expansions and universal variance inequality

**Verified.** The constants are

\[
C=2220075,\quad
\binom{19}{8}=75582,\quad
\binom{11}{8}=165.
\]

I independently enumerated ordered disjoint test-set pairs for every distance and recovered the complete \(P_s\) table and both coefficient vectors.

The moment normalization is correct. Both constant terms equal \(165^2/C\), so centering removes precisely the \(j=0\) contribution.

For \(0\le t\le1\),

\[
(1-t)\operatorname{Var}(X)
+\frac t2\operatorname{Var}(X+Y)
=\operatorname{Var}(X)+t\operatorname{Cov}(X,Y).
\]

Applying the dual and nonnegativity gives the stated upper bound.

For any integer-valued \(Z\) with mean \(k+r\), the pointwise inequality

\[
(Z-k)(Z-k-1)\ge0
\]

implies \(\operatorname{Var}(Z)\ge r(1-r)\).

Combining these results proves the universal necessary inequality

\[
\boxed{
(1-t)a(C-a)+\frac t2b(C-b)
\le H(t)CM(66079-M)
}
\]

with the manuscript's residues. This argument requires no probabilistic independence of \(X\) and \(Y\).

The Python variance samples are supplemental checks. The manuscript supplies the valid universal proof.

### 3. Exact boundary and completeness of exclusion

My independent recomputation produced the following results.

| Quantity | Exact result |
|---|---:|
| \(a\) at \(M=65720\) | 1963500 |
| \(b\) at \(M=65720\) | 1706925 |
| Floor side multiplied by 1156 | 561112148458125 |
| Bound side multiplied by 1156 | 560581084800000 |
| Cleared deficit | 531063658125 |
| Fully reduced deficit | \(531063658125/1156\) |
| Gap at \(M=65719\) | \(-180924915600/289\) |
| Full denominator | 691288 |
| Fully cleared deficit | 317576067558750 |

All 360 sizes in \([65720,66079]\) violate the necessary condition.

**There is no exclusion gap above 66079.** The independently established dual ceiling excludes every larger size.

There is also a simpler hereditary argument. Any code with at least 65720 words contains a subcode of exactly 65720 words, obtained by deleting codewords. Length, weight and minimum-distance requirements are preserved. Thus the contradiction at 65720 alone suffices.

No puncturing, shortening, or global monotonicity assumption is needed.

### 4. Multiplier optimality

The exact independently recovered values are

\[
t_*=\frac{19}{68},\qquad
H(t_*)=\frac{800}{86411}.
\]

The active slopes are

\[
-\frac{1280}{289731}<0,\qquad
\frac{140}{96577}>0.
\]

The first two ratios coincide at \(t_*\), and the remaining six are strictly below them there. Their opposite slopes prove unique global minimization of \(H\) over real \(t\).

I independently verified the active-envelope endpoints and scanned every reduced fraction through denominator 160.

| Scan invariant | Verified result |
|---|---:|
| Reduced fractions | 7807 |
| Best bound | 65719 |
| Multipliers attaining best bound | 48 |
| Bound at \(5/18\) | 65719 |
| Worst bound | 65798 |
| Unique worst multiplier | 1 |

The affine endpoint argument correctly establishes that no real \(t\in[0,1]\) improves 65719 using this necessary condition.

The manuscript appropriately distinguishes uniqueness of the minimizer of \(H\) from nonuniqueness of the resulting integer bound.

### 5. Prior-art comparisons

The cited [Kang–Kim–Toan Theorem 22, page 6](https://arxiv.org/pdf/1108.5104#page=6) explicitly reports 66078 against the earlier 66079. [Brouwer's constant-weight table](https://aeb.win.tue.nl/codes/Andw.html) lists 66078 with attribution to KKT.

The other two bibliographic references also match the cited works by [Delsarte](https://users.wpi.edu/~martin/RESEARCH/philips.pdf) and [Schrijver](https://ir.cwi.nl/pub/14098).

At \(t=0\), I independently obtained

\[
H(0)=\frac{160}{15249},
\]

with gap \(-1137549600\) at 65756 and positive gap \(1751809950/17\) at 65757. All 323 subsequent sizes through 66079 are excluded.

Both claimed improvements are exact:

- \(66078-65719=359\).
- \(65756-65719=37\).

The prose correctly identifies 65756 as the package's single-set baseline.

### 6. Lean kernel verification

**All 15 theorems passed Lean 4.37.1.**

I performed ordinary checking, queried every theorem with `#print axioms`, and independently replayed the declarations using `Lean.Kernel.Environment.replay` against a fresh environment containing `Init`.

The replay accepted **25 declarations, including all 15 theorems**. Every theorem reported zero axiom dependencies.

| Lean statements | Verified content |
|---|---|
| `b72_even`, `c_divisible`, `lcd_relation` | Exact denominator-clearing prerequisites |
| `excluded_65720`, `deficit_65720`, `deficit_reduced`, `deficit_coprime` | Strict contradiction and reduced deficit |
| `boundary_65719`, `all_excluded` | Passing boundary and all 360 excluded sizes |
| `exclusion_1156`, `deficit_1156`, `clearing_agree` | Independent clearing and agreement |
| `prior_excluded_65757`, `prior_boundary_65756`, `prior_all_excluded` | Single-set boundary and all 323 exclusions |

No `sorry`, `admit`, new axiom, `native_decide`, unsafe declaration, or hidden theorem premise was found.

The finite domains are nonempty and have correct endpoints. Natural-number subtraction introduces no error on those domains.

**Formalization scope:** Lean proves meaningful, non-vacuous arithmetic contradictions. It does not formalize binary codes, the Johnson scheme, the universal variance theorem, or the implication from code existence to the cleared inequality. The manuscript and README substantially disclose this division of responsibility.

### 7. Independence and mutation results

The independent checker genuinely reconstructs its numerical witnesses through different algorithms. It uses integer pairs, binomial inversion, inclusion-exclusion, exact elimination, orthogonal projection and a Farey sequence.

It shares the disclosed support choice, parameters and expected results. It reads no primary witness, certificate or verifier output. There are zero bare assertions and no inexact arithmetic operations.

I separately executed and inspected every mutation result.

| Category | Passed |
|---|---:|
| Mathematical/computational/coverage | 56/56 |
| Source lint | 4/4 |
| Claim text | 3/3 |
| Argument refusal | 2/2 |
| **Total mutations** | **65/65** |
| Classifier rejection probes | 8/8 |
| Survivors | 0 |
| Crashes counted as kills | 0 |

All 56 primary mutations preserve the AST of every `require` call. Every one produced the assigned semantic diagnostic with exit status 3 and empty stderr.

Unexpected exceptions, malformed diagnostics, duplicate failures and post-failure exceptions were correctly rejected.

### 8. R4 sealing and read-only execution

All three documented runner invocations passed.

```text
R4 PASS modes=3 scripts=3 probes=12 stdout=e25ff4ed7ff0dbc8 receipt=current
```

I additionally verified:

- Byte-identical three-mode stdout for the three computational scripts, as enforced by the runner.
- All 12 argument-refusal probes.
- Canonical certificate equality.
- All six malformed-receipt rejection cases.
- Certificate parameter corruption rejection through in-memory fixtures.
- Exact 11-file inventory and regular-file requirements.
- All ten manifest hashes, including the receipt, with only the manifest itself excluded.
- Unchanged file contents and modification timestamps after execution.
- No generated cache entries.

The mutation subprocesses themselves use fixed `-I -B` flags. The three-mode guarantee applies to the three top-level computational scripts, consistent with the documented scope.

The separate filesystem tampering probe remains source-audited and subject to P1-1.

---

**Final assessment:** Accept the mathematical theorem and its exact arithmetic certificate. The Lean arithmetic core is kernel-verified and independently replayed. Repair the two P1 release defects before treating the entire verification package as release-clean.
