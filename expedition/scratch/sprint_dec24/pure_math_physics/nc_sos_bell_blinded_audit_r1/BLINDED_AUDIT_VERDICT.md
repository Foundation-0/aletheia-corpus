# Blinded NC-SOS release audit

**PASS_WITH_FIXES** · 30 December 2026 · Snapshot nc_sos_bell_blinded_r1

**The mathematics passes for all 24 submitted files.** There are eight exact equalities. I found no false operator bound or invalid state in the sealed data. Before releasing the package with its stated verification and novelty claims, fix the level and statement checks, bind the ancillary claims, and downgrade B04–B07 to **N0**.

[The independent math report](blinded_recheck_report.json) contains every exact U, L and gap. [The adversarial report](blinded_adversarial_results.json) records the outcomes and reasons for each checker. [The prior-art review](PRIOR_ART_NC_SOS_BELL.md) gives source links, conventions, arithmetic distinctions and the priority decision.

## Evidence at a glance

| Check | Result |
|---|---|
| Snapshot | 41/41 hashes matched before and after the audit. The only file outside the checksum list was SHA256SUMS itself. |
| Inventory | 12 A, 9 B, 3 C. Exactly 24 matching IDs, problems, levels, statements and certificate hashes. |
| Candidate suite | 24/24 verified, 24/24 rechecked, 1,140/1,140 killed across 202 classes, 12/12 kernel controls. Zero survivors, wrong-reason kills or crashes in that suite. |
| Candidate parity | Original and patched copies each passed all 9 runs. Exit 0, zero stderr bytes, identical stdout within each script's 3 modes. |
| External AST inspection | Both original verifiers and the new math checker had zero asserts, float or complex literals, forbidden numeric names, square-root calls, true divisions, powers or non-stdlib imports. No numpy or scipy. |
| Quotient algebra | 580 basis entries, 26,376 ordered products, 3,858 zero products. 101,325 word spellings checked across the 24 reductions, counted separately per file, with 45,150 length-decreasing or annihilating steps. No conflicting results or adjoint failures. |
| Exact identities | 24/24 zero residuals. 11,836 nonzero upper-triangle Gram entries. 6 equalities, 3 nonempty ideal multipliers, all in A10. |
| Gram PSD | 520 positive, 60 zero, 0 negative pivots. Every remaining zero-pivot row and column vanished. B03 has rank 88/88 and B07 has rank 85/85. |
| Realizations | 24 Hermitian trace-one PSD states, 158 Hermitian generators, 331 required commuting pairs including 37 exclusive pairs. All squares, omitted CGLMP outcomes, constraints and objective expectations passed. |
| Independent R4 | 3/3 passed, 41,510 bytes each, empty stderr. The six additional PSD controls all matched. |
| Audit probes | 78 input cases per checker per version, plus 7 matrix controls and 4 ideal checks per checker per version. Both patched drivers rejected 78/78 cleanly. No observed ResourceWarning. |
| Novelty | Seal contains 20 N0 and 4 N1_provisional. Recommended release has 24 N0, no priority upgrade. |

The exact sharp values are **A02 = 20/7, A03 = 52/17, A04 = 4, A06 = 1/4, A07 = 6, C01 = 12/17, C02 = 3/5, C03 = 15/29**. The remaining 16 have strictly positive gaps. Each L is attained by the enclosed realization. U is a proved upper bound on all representations satisfying the specified relations and constraints. The physical supremum and the optimum of an outer moment relaxation are distinct concepts. These data do not establish attainment of U for the 16 open intervals.

## Independent mathematical basis

[blinded_recheck_nc_sos_bell.py](blinded_recheck_nc_sos_bell.py) uses only the JSON data, with its own pinned manifest digest. It imports no candidate code and reads no candidate verdict. The exact arithmetic uses integers and Fraction, with gcd, lcm and prod as integer or exact-product helpers. The separate probe harness necessarily loads the targets from disposable copies.

1. **Definitions and levels.** I rebuilt the polynomials from events, input tables and correlators, including a directed-residue score for CGLMP. The program reconstructs every basis as a set and checks nonzero normal form and no repeats. It recomputes all deterministic maxima, matrix dimensions, ranks, constraint values, exact gaps, truncated decimals and reduced-data digests. It checks the stated analytic enclosures by signed squaring, including the double squaring for BC4. A separate rational root-isolation check compares the two CGLMP4 intervals with the literature value.
2. **Normal forms.** Noncommuting occurrences keep their relative order. The recursively chosen minimal occurrences enumerate every linear extension of this dependency order. Each extension exposes all adjacent equal-letter and orthogonality reductions. Recurse on every shorter child and require exactly one result if any child exists. Otherwise choose the lexicographically first linear extension. Commutations form equivalence classes, so the termination argument is on length after taking the class. This proves confluence on the checked domain. Reversal is tested on the reductions and on every ordered basis pair, including zero entries of Q. Both sides are expanded independently and compared as maps from words to exact coefficients.
3. **Positivity.** After a positive common-denominator scaling, permute even indices ahead of odd ones. At a positive pivot p with column v and tail D, replace the tail by \(pD-vv^T\), dividing out its positive integer content where possible. This is a positive scaling of the Schur complement. At p=0 check the entire active row and column before removal. Symmetry, sign and exact arithmetic are required at each applicable step. For a Gaussian matrix use its real quadratic form in paired real and imaginary coordinates after checking Hermiticity. Total state dimension is 224 and the sum of complex ranks is 30. This gives 60 positive and 388 zero pivots in the real embeddings.
4. **Witnesses.** Sparse Gaussian pairs are multiplied directly in the original operator order, separately from word reduction. Each omitted CGLMP projector is reconstructed as identity minus the explicit outcomes, then checked for Hermiticity, idempotence, orthogonality and completeness. The trace of each state times its objective is real and exactly the claimed L. All five successive B-family basis embeddings also passed fresh PSD and coefficient checks.

### A10 and the ideal

The success projector is \(A_0B_0\). The three constraints are \(A_0(1-B_1)\), \((1-A_1)B_0\) and \(A_1B_1\), all at zero. Each is a product of commuting Hermitian projections. The checker independently reduces \(C^*=C\) and \(C^2=C\), verifies both summands of every ideal term, and checks both \(C\rho=0\) and \(\rho C=0\) in the witness.

For any positive normalized state functional \(\omega\) with \(\omega(C)=0\), Cauchy–Schwarz gives
\[
 |\omega(fC)|^2\leq \omega(ff^*)\,\omega(C^*C)=0.
\]
The adjoint expectation is its conjugate, hence zero as well. No purity or finite-dimensional assumption enters this inference. Also, each f and C is in the 1+AB span, so the same argument is available in the corresponding PSD moment form. The JSON supplies f alone. Deleting the adjoint contribution in each test-only evaluator left exactly 19 residual words. The original secondary checker ignored an extra purported right-hand field but still computed both true summands.

### Eve and the score

E is a binary Hermitian projector commuting with all four A and B observables. The candidate label 1+AB+E denotes the 18 words in \(\{1,A_0,A_1\}\{1,B_0,B_1\}\{1,E\}\), including AE, BE and ABE. Guessing + on E gives
\[
 G=\tfrac12(1+A_0)E+\tfrac12(1-A_0)(1-E)=\tfrac12-\tfrac12 A_0+A_0E.
\]
The score is \(S=A_0(B_0+B_1)+A_1(B_0-B_1)\). The multiplier multiplies **S−s** on the upper-bound side. Its sign agrees with the derivative \(-s/[8(2U-1)]\) of the known curve at the checked points.

| ID | s | Multiplier | Two successful event weights | L = U |
|---|---:|---:|---:|---:|
| C01 | 46/17 | −23/28 | 6/17 + 6/17 | 12/17 |
| C02 | 14/5 | −7/4 | 3/10 + 3/10 | 3/5 |
| C03 | 82/29 | −41/4 | 15/58 + 15/58 | 15/29 |

These are fixed-input, exact-score statements. A binary effect commuting with both parties can also be dilated to a projector on a doubled space using the off-diagonal block \(\sqrt{E(1-E)}\), diagonal blocks E and 1−E and the original state in the first block. Functional calculus preserves the commutations. No finite-statistics or protocol-level claim was tested.

## Release blockers

**1. Both drivers can attest the wrong generating list.** Original primary lines 1037–1049 and secondary lines 585–588 check word validity or distinctness without reconstructing the announced level. In A01 replace the identity word by A0 A1. The corresponding positive diagonal entry is isolated and the new word also has squared norm 1. The bound, rank and residual are unchanged. After recomputing the reduced digest and manifest hash, both drivers report success for this degree-two list labeled level one. The sealed A01 list itself is correct. The patch reconstructs both checkers' expected sets and restricts the Hardy multiplier support.

**2. The secondary can attest the wrong problem and endpoints.** Lines 561–575 select definitions from the input. Lines 647–652 and 699–708 rely on the accompanying manifest. Replacing C01 with the C02 solution while retaining the C01 ID and refreshing claims and manifest passes the original secondary at s=14/5 instead of 46/17. Raising both U and the isolated A01 Gram entry by \(10^{-16}\) also passes it after rebinding. The primary rejects both. Its STATEMENTS guard held throughout. The patched secondary has separate commitments to ID, problem parameters, family, level, bounds and reference.

**3. Ancillary and priority claims can be false.** Primary lines 973–984 and 1001, and the secondary's partial claim checks, allow reference deletion, replacing the reference label by “1” while retaining the numerical comparison with \(2\sqrt2\), or upgrading A01 to N2_provisional with a refreshed manifest. Both accepted all three. The patch checks the reference, restricts novelty metadata and pins the original release manifest. The sealed report's own CGLMP literature conclusion also needs correction. [Ioannou and Rosset, §§VII–VIII](https://arxiv.org/pdf/2112.10803#page=15) already report exact optimal algebraic SOS proofs at 1+AB. They embed into level 2. No earlier matching all-rational files were located. The ledger's numerical-only prerequisite nevertheless fails. **Downgrade B04–B07 to N0.**

## Additional findings and controls

| Driver | Cases | Accepted | Structured rejections | Uncaught exceptions |
|---|---:|---:|---:|---:|
| Primary, original | 78 | 8 | 69 | 1 |
| Secondary, original | 78 | 36 | 41 | 1 |
| Primary, patched | 78 | 0 | 78 | 0 |
| Secondary, patched | 78 | 0 | 78 | 0 |

The 8 primary acceptances are a subset of the 36 secondary acceptances. These counts include data-integrity and packaging tests. They are separate from the candidate mutation count. The harness caches successful checks of identical inputs while re-running both main drivers, including manifest and inventory handling. It separately confirms the three principal cases (basis, weaker U, changed s) with uncached isolated command-line processes against both versions. Its JSON records every acceptance, reason and direct control.

- **Secondary parsing and shape.** Lines 77–102 lack canonical byte comparison. Extra LF, missing LF, CRLF and an equivalent ASCII escape passed. The canonical format has exactly one final LF. Both rejected duplicate keys, lone surrogates in keys and values, nonfinite or exponent numbers, malformed rational text, boolean indices, boolean dimension and boolean rank. The secondary accepted a boolean in the ignored Gram count. It accepted an extra density-matrix column, unknown fields, wrong schema, family or level, missing constraint name, wrong gap, decimal and digest. Lines 402–406 and 573–594 allowed cancelling duplicate or unknown terms, reordered Gram entries, a reducible basis spelling and surplus ordinary or ideal multipliers. The patch adds shape, arity, vocabulary, canonicalization and claim checks.
- **Manifest and filesystem.** The secondary accepted reordered entries, a false family or level, extra entry keys and trailing LF. Both drivers detected a plain unbound notes edit. Both accepted it with a refreshed hash, accepted a stray non-JSON file, and followed certificate or manifest links to identical local bytes. These are integrity-policy issues. The original primary raised IsADirectoryError for a directory at a certificate filename. The secondary raised FileNotFoundError for a missing certificate directory. The patch checks file types, rejects extra files and returns structured failures. Context-managed file reads, AST inspection, forced collection and warning-enabled runs produced no evidence of leaked handles.
- **Math controls.** Both rejected all 18 C-family commutation, normalization, sign, multiplier and improper ideal attacks. Each rejected a Hermitian trace-one state with diagonal 1/4 and imaginary coupling ±i/3, whose two-coordinate minor is negative. Both caught the A02 zero-pivot tamper preserving the polynomial, and the interior Schur-zero matrix with rows (1,1,0), (1,1,1), (0,1,1). Guard tests behind the fixed definitions rejected nonzero targets, scaled projectors and non-Hermitian constraints. The secondary's stand-alone PSD helpers accepted asymmetric or non-Hermitian input when called directly. In the certificate path the Gram is symmetrically constructed and the state separately checked. The patch enforces those preconditions in the helpers too.
- **Numerical interpretation.** B07 exceeds B06 by exactly 37529/100000000000000. A zero-padded B06 Gram certifies the tighter 2.972698267223650 on B07's 85 words. The reversal reflects slack in the individual certificates. The generation log covers 19 IDs, omitting A01 and B04–B07. It cannot attribute the entire reversal specifically to rounding. B03 has U=0.250885591036200 with L=1/4. Its logged margin is 1/100000. The RMP I3322 table uses an additive shift of 1. Numeric searches in the candidate notes do not establish impossibility or necessity of a particular relaxation or multiplier form.

## Patch scope and trust boundary

[candidate_hardening.patch](candidate_hardening.patch) is a unified diff against the two original verifier paths. I applied it to a fresh writable copy and ran the entire suite. Both verification outputs match the original sealed outputs exactly. The mutation output differs only in 12 AST diagnostic line numbers shifted by the corrected ideal-term docstring. The original suite targets the primary verifier. Its 1,140 kills do not measure the secondary's robustness.

The patch uses this snapshot's manifest hash as a release commitment, alongside semantic checks. It assumes trusted checker source and stable inputs during a run. Local hashes alone cannot establish who published the files. The two verifier changes leave the original four tags and the report files intact for regression testing. Publishing corrected tags requires revising the four notes and both release documents, rebuilding the manifest, updating the two manifest commitments after review, rerunning R4 and resealing the changed package. The independent audit script is deliberately pinned to the original snapshot. No release files were changed here.

## Reproduce

Run from the audit directory. The first block checks the original bytes, runs the three independent modes and generates the probe results. The second block runs each original and patched candidate script under all three modes through the release's run_r4.sh. All temporary directories are local and automatically cleaned.

```bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C TMPDIR="$PWD"
export S=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nc_sos_bell_blinded_r1
(cd "$S" && sha256sum -c SHA256SUMS) > snapshot_check.txt
/usr/bin/python3 -I -B -W error audit_r4.py > blinded_r4.json
/usr/bin/python3 -I -B -W error blinded_adversarial_probes.py > blinded_adversarial_results.json
sha256sum blinded_recheck_report.json
```

```bash
/usr/bin/python3 -I -B - <<'PY'
import json, os, shutil, subprocess, tempfile
from pathlib import Path
src = Path(os.environ['S'])
for version in ('candidate', 'patched'):
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        work = Path(tmp) / 'release'
        shutil.copytree(src, work)
        for path in [work, *work.rglob('*')]:
            path.chmod(path.stat().st_mode | 0o200)
        if version == 'patched':
            subprocess.run(['patch', '-p1'], cwd=work, check=True,
                           input=Path('candidate_hardening.patch').read_bytes())
        subprocess.run(['bash', 'run_r4.sh'], cwd=work, check=True)
        for stem in ('verification', 'independent_recheck', 'mutation'):
            if stem == 'mutation' and version == 'patched':
                continue
            name = stem + '_report.json'
            if (work / name).read_bytes() != (src / name).read_bytes():
                raise ValueError(name)
        data = (work / 'R4.json').read_bytes()
        print(version, json.loads(data)['summary'])
        Path(version + '_r4.json').write_bytes(data)
PY
```

The three modes are `-I -B`, `-I -O -B` and `-I -B -W error` on Python 3.14.8. Timings in the two candidate R4 records vary. The independent verification stdout SHA-256 is `06f09857039e85ec30b93061c722bc67be6b6cb9cc6f07754a95b3463d0c151c`. See [original R4](candidate_r4.json), [patched R4](patched_r4.json), [independent R4 and AST](blinded_r4.json) and [checksum results](snapshot_check.txt).
