VERDICT: PASS_WITH_FIXES | P0:0 | P1:3 | P2:4

**Method and execution limits.** I read all nine files in full, including both complete witness supports. I verified all eight manifest hashes and reproduced the complete receipt by executing both verifiers and the mutation suite under all three prescribed Python modes. I also performed additional independent mathematical computations and in-memory adversarial tests.

I did not modify any file. The complete orchestrator was reviewed statically because its check path creates temporary files. I exercised its inventory, seal validation, argument handling, and refusal logic through read-only and in-memory tests. Final inventory and hashes remained unchanged.

## P0

**None found.** The principal mathematical results survive adversarial review.

| Claim | Independent audit result |
|---|---|
| Unrestricted binary minimum | \(13\le L_2^*\le28\). The gap is explicitly and correctly left open. |
| Three-dimensional mode | Minimum 28, with both remaining spans at least seven. |
| Simultaneous lifts | All 38,813 systems consistent. Independently reconstructed actual lifts modulo four. |
| Binary global separation | Both witnesses verified, with weights 541 and 396. |
| Universal prime-cube theorem | The general proof is sound. The ternary replay succeeds. |
| Seven-label extension | Positive masses, consistent marginals, conditional cubic and projector PSD checks confirmed. |
| Trace obstruction | \(20475\equiv3\pmod4\), while every individual Seidel matrix has residue 2. |

### Mathematical audit details

**Thin-mode theorem — `MANUSCRIPT.md:28–104`.** The affine kernel characterization, alternating-arrow identities, simultaneous stabilized kernel/image decomposition, nilpotent filtration and divided-trace comparison are valid. Trace propagation forces all seven incident blocks to be nonempty. The three-summand contradiction works because duality forces all three coordinate products to equal one. Consequently every first-factor group requires at least four terms.

**Connected-span and exhaustive search — `MANUSCRIPT.md:108–170`.** The component-merging inequality follows from the two losses of dimension and the rank inequality for composition. The lexicographic normalization and tied-position restrictions preserve a globally minimizing presentation.

I compared the actual surviving basis-pair sets between implementations, obtaining empty symmetric differences at both ranks. A third computation solved the expanded lift equations with separate coefficient and factor corrections for every pure target, then reconstructed the products directly over \(\mathbb Z/4\).

| Rank | Connected pairs | Fixed lifts | Adjusted lifts |
|---|---:|---:|---:|
| 7 | 1,090 | 1,073 | 17 |
| 8 | 37,723 | 35,752 | 1,971 |
| **Total** | **38,813** | **36,825** | **1,988** |

This additionally verified 343,969 nontrivial pure-target reconstruction equations.

**Global separation — `MANUSCRIPT.md:174–255`.** Saturation preserves detection under projection. The two cross-block injections and empty corner exclude additional pure slices. Equality in the flattening bounds forces the competing pair spaces and factor spans to coincide.

Starting directly from the certificate supports, I recovered 29 pure opposite products and exactly 28 compatible triples, with distinct \(YZ\) columns. Independently constructed integer lifts reproduced the entire weight-541 support. The weight-396 support is its marker subset, with a complementary core of weight 145.

**Seven-label calculations — `MANUSCRIPT.md:257–375`.** All seven possible deletions gave the correct marginal for both laws, including deletion of a distinguished vertex. Direct evaluation of all 3,200 five-anchor conditional matrix entries gave zero residual. I also replaced the PSD calculation in memory with an exact characteristic-polynomial calculation and recovered every reported projector rank.

The trace obstruction admits an additional strengthening. The supplied six-label moments already imply
\[
E[(\operatorname{tr}S^3)^2]=419225625=20475^2.
\]
Indeed, classifying ordered triangle pairs by their intersection gives
\[
36\binom{75}{3}\left(
1+216m_{2222}
+3\binom{72}{2}m_{22224}
+\binom{72}{3}m_{222222,2}
\right).
\]
Thus any genuine 75-label extension would have zero trace variance and would contradict the individual-matrix residue. This strengthens the stated finite result without affecting its validity.

## P1

### 1. The mutation coverage requirement is insufficiently enforced

**Locations:** `mutate_witt_minimality.py:255–284`, `run_r4.py:121–128`.

Both acceptance predicates permit as few as 25 semantic mutations. The runner similarly permits only ten injected crash controls.

**Reproduced counterexample.** I restricted the mutation list in memory to its first 25 entries. The suite returned success with 25 kills per implementation, and `mutation_summary_ok` accepted the resulting summary. This removes the remaining prime, cubic, projector and trace mutations.

The existing receipt protects the current sealed configuration. The weakness matters when establishing a fresh seal or deliberately replacing one.

**Exact repair.** Require exactly 36 distinct mutation identifiers, exactly 36 kills per implementation, exactly 12 injected controls, and zero failures, survivors and crashes. Validate the expected mutation identifier inventory as well as its cardinality.

The actual submitted suite passed all 72 mutation executions. None edits a sealed certificate or disables an assertion. The `degree_only_entry` primary mutation at lines 89–92 is comparatively weak because it corrupts the computed marker after its mathematical checks. Move it into marker construction to exercise more of the verification logic.

### 2. Unconditional filesystem read-only operation is absent

**Locations:** `run_r4.py:226–291,295–312`, `README.md:23,33`.

The selected bundle is protected against ordinary check-mode writes. However, default and `--check` execution create temporary directories, copy files, change permissions, write deliberately corrupted data, create symlinks and invoke write-mode refusal probes.

Consequently, a filesystem environment permitting reads exclusively cannot complete the documented runner command. This prevented direct execution of that complete path during this audit.

The README does disclose the external temporary copies. The defect concerns the stronger unconditional purity criterion requested here.

**Exact repair.** Make default and `--check` execute the existing seal inspection and `audit` routines directly against the read-only bundle, retaining before-and-after fingerprints. Put filesystem mutation probes behind an explicit separate option. Alternatively, implement the refusal tests using in-memory filesystem substitutes.

The standalone primary `--write` also intentionally regenerates a certificate without validating the previous seal (`verify_witt_minimality.py:1315–1320`). Its documented purpose is clear, but strict tamper refusal applies only to the orchestrator.

### 3. The strongest algorithmic-independence criterion is unmet

**Locations:** `verify_witt_minimality.py:32–40,356–375,721–728,864–894`; `independent_checks.py:17–25,167–194,834–841,885–903`.

The implementations have substantial genuine independence. The census, lift solvers, tensor representations, ternary replay and cubic solving use materially different approaches. Neither imports the other.

Nevertheless, literal zero shared implementation structure and wholly distinct mathematical algorithms cannot be certified.

- The exception constructors are textually identical.
- Both dual-basis checks search for the same dual vectors by the same exhaustive criterion.
- The two mass transforms are iterative and recursive realizations of the same Walsh–Hadamard algorithm.
- Both PSD procedures use Schur-complement elimination, with different arithmetic representations and pivot handling.

These observations establish algorithmic overlap. They do not establish copying or common authorship.

**Exact repair.** Describe independence at the level actually achieved. For the stricter requirement, use characteristic-polynomial coefficients for the independent PSD verifier, a direct character-orbit calculation for masses, and inverse-transpose construction for dual bases. The characteristic-polynomial alternative reproduced the reported ranks during this audit.

## P2

### 1. Missing membership symbols

**Location:** `MANUSCRIPT.md:216`.

Both occurrences of `E(Q)in` are malformed mathematical notation.

**Repair.** Replace them with `E(Q)\in\mathcal D_L` and `E(Q)\in\mathcal W_L`, respectively.

### 2. Divided-trace lift quantifier requires qualification

**Location:** `MANUSCRIPT.md:65–69`.

The sentence concerning changes to “any lifts” is too broad when read in isolation. Replacement rank-factorization summands need not remain singular in the first mode individually. The subsequent fixed-\(x\) qualification saves the proof.

**Repair.** Explicitly restrict the invariance statement to changes of the two kernel-factor lifts while keeping the common integer lift of \(x\) fixed. Specify that the lifted kernel bases extend to ambient bases over \(\mathbb Z/4\).

### 3. Root symlinks are accepted

**Location:** `run_r4.py:61–72,369–376`.

Inventory symlinks are correctly rejected by `lstat`. The root itself is resolved before inspection. I confirmed that an existing symlink to the working directory reaches successful seal inspection.

Relative and absolute ordinary roots both worked correctly.

**Repair.** If the symlink prohibition includes the selected root, reject a symlink before resolving it and define the policy for symlinked ancestors. Otherwise explicitly document that the prohibition concerns inventory entries.

### 4. Literature attribution and scope clarification

**Locations:** `MANUSCRIPT.md:108–116,259,373–375`.

The connected-span inequality is the two-factor specialization of the publicly documented [Lovitz–Petrov splitting theorem, Theorem 4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/generalization-of-kruskals-theorem-on-tensor-decomposition/515357D904DD4AD1042F37BBCBC95B35). The manuscript supplies a valid self-contained proof but gives no attribution. I could not substantiate “Outcome II” as established literature terminology.

**Repair.** Cite the splitting theorem, identify Outcome II as local terminology unless a supporting source is supplied, and consider incorporating the zero-variance argument above to clarify the impossibility of a genuine 75-label extension.

---

**Final verification assessment.** Exact mathematical arithmetic and absence of bare assertions were confirmed. The only arithmetic true divisions operate on rational values. All 36 submitted mutations were killed by both implementations, all 12 injected exceptions were classified as crashes, and `crash_as_kill` remained zero. I independently repeated exception injection during section evaluation with the same result. No leaked host paths or residual tracking identifiers were found.

The mathematical conclusions stand. The outstanding fixes concern verification guarantees, independence precision, and presentation.
