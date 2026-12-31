VERDICT: FAIL | P0:4 | P1:8 | P2:5

**The underlying witness constructions are mathematically valid. The bundle fails as a rigorous verification and release package.** The principal defects concern the definition of the obstruction, the global-locus argument, an incomplete general vanishing proof, a vacuous verification check, and inadequate release sealing.

I inspected all nine files in the snapshot. There is no `STUDY_REPORT.md` present. I performed independent exact-arithmetic computations, including additional primes and exhaustive unnormalized binary pencils. No files were written or modified.

## P0 — Blocking defects

### P0.1 — Incorrect definition of the carry class and tangent space

**Locations:** `MANUSCRIPT.md:10–12,37–53,221–223,257–259`

The manuscript defines the lift-dependent tensor \(K\) as the carry class. The invariant obstruction is its residue
\[
[K]\in V/T.
\]

This distinction is essential to both vanishing theorems.

**Counterexample.** Over \(\mathbb F_2\), take two identical nonzero pure terms \(u=x\otimes y\otimes z\). They cancel, but their identical integer lifts give \(K=u\ne0\). Nevertheless \(u\in T\), so the obstruction class vanishes.

The abstract additionally identifies the computed differential image with the tangent space of the secant variety. At budget 28 the binary secant variety fills the ambient space by coordinate expansion. Its tangent space has dimension 147, whereas the differential image at the constructed tuple has dimension 146.

**Exact fix.** Define \(T=\operatorname{im}d\Phi\) for the ordered sum-of-pure-tensors parametrization, define \(K\) as a representative and \([K]=K+T\) as the invariant class. State explicitly that the obstruction concerns lifting the fixed cancelling tuple modulo \(p^2\). Correct the secant-variety terminology throughout.

### P0.2 — Global-locus converse refutation is missing its defining argument

**Locations:** `MANUSCRIPT.md:115–138,207–217`, `README.md:13–15`

The manuscript moves from cancelling tuples to arbitrary tensor decompositions without formally defining the two global unions. Its inference that varying the lift of a factor permits arbitrary carry adjustments because pure tensors span the ambient space is unjustified.

**Counterexample.** For the one-term decomposition \(e_0\otimes e_0\otimes e_0\), varying the first factor's lift produces only
\[
V_1\otimes e_0\otimes e_0.
\]
Even allowing variations of all three factors cannot produce \(e_1\otimes e_1\otimes e_1\) modulo the first-order lift equation.

**Exact fix.** Define the intended loci explicitly, for example
\[
U_0(\Delta)=\bigcup_C T_C,\qquad
U_1(\Delta)=\bigcup_C(K_C+T_C),
\]
where \(C\) ranges over cancelling tuples within budget.

Under the manuscript's definition permitting zero factors, there is a short rigorous proof. Use the \(3m\) terms
\[
C_*=\{(e_i,e_j,0):0\le i<3,\;0\le j<m\}.
\]
This tuple cancels, has a zero carry representative, and its third-factor variations span the entire ambient space. Consequently both unions are full whenever \(\Delta\ge3m\).

This repairs the converse refutation for both constructions. If zero-factor terms are excluded from the intended conjecture, an additional argument is required.

### P0.3 — Explicitly vacuous verification and unsupported certificate claim

**Locations:** `verify_witt_carry.py:423–459,526`, `witt_carry_certificates.json:14`

The verifier contains the following check:

```python
require(all(t % p == 0 or True for t in s),
        "coordinate tensor is a pure term")
```

This succeeds for every integer tensor. The subsequent calculation verifies a particular lift difference, without establishing membership in both global loci.

For example, when \(j\ne k\), the tested adjustment \(e_{i'}\otimes e_j\otimes e_k\) has zero pairing with the specified diagonal dual form. It does not establish the advertised carry-one condition.

Nevertheless the certificate emits `"global_union_full": true`.

**Exact fix.** Remove the tautology. Construct the cancelling tuple \(C_*\) above, calculate its carry, and independently establish that its tangent rank equals the ambient dimension. Require those properties before certifying global fullness. Implement an equivalent independent check.

### P0.4 — The universal thin-mode lifting theorem lacks its central proof

**Locations:** `MANUSCRIPT.md:225–253`, `verify_witt_carry.py:863–934`, `independent_checks.py:648–710`

The manuscript gives a proof sketch of the hardest general step. It provides neither definitions of \(W,H\) nor the argument that lifting their adapted basis simultaneously lifts all kernel vectors. The finite computations cover only binary \(3\times3\) pencils.

The theorem appears repairable. I found no mathematical counterexample.

**Exact fix.** Supply the missing pencil argument. In particular, after generic normalization over \(k=\mathbb F_p(t)\), write
\[
A=\begin{pmatrix}I&0\\0&0\end{pmatrix},
\qquad B=\begin{pmatrix}C&D\\E&F\end{pmatrix}.
\]

Prove the following steps.

1. Generic maximal rank and the Schur complement imply \(F=0\) and \(EC^jD=0\) for all \(j\ge0\).
2. Define \(W=\sum_{j\ge0}\operatorname{im}C^jD\) and \(H=\bigcap_{j\ge0}\ker EC^j\). Then \(W\subseteq H\), and both are invariant.
3. For each relevant parameter \(\lambda\), a kernel vector \((u,v)\) satisfies \(u\in H\) and \((C-\lambda I)u=-Dv\).
4. Lift an adapted basis and the induced eigenspaces of \(H/W\), preserving these block conditions over the localized integer ring.
5. Prove the correction map is surjective using
   \[
   (C-\lambda I)W+\operatorname{im}D=W.
   \]
   This follows from the definition of \(W\), since modulo \((C-\lambda I)W\), every \(C^jD\) reduces to \(\lambda^jD\).
6. Complete the simultaneous kernel corrections, handle zero-dimensional blocks and parameter normalization, and descend the vanishing pairing from the residue-field extension.

The length-seven result also depends on completing this theorem.

## P1 — Material defects

### P1.1 — Binary carry weight contradicts the stated lifts

**Locations:** `MANUSCRIPT.md:84–87`, `verify_witt_carry.py:283–291`, `independent_checks.py:249–261`

The manuscript specifies signed filler lifts, while both implementations reduce the negative filler entries modulo 2.

My independent reconstruction produced:

| Filler lift | Carry weight | Integer pairing | Tangent rank |
|---|---:|---:|---:|
| Signed negative fillers | 18 | 9 | 146 |
| Implemented 0/1 fillers | 90 | 9 | 146 |

**Exact fix.** Specify canonical 0/1 lifts for every factor when claiming weight 90. Explain that weight depends on the representative, while the quotient class and dual pairing are invariant.

### P1.2 — Universal odd-prime codimension-one claim lacks a proof

**Locations:** `MANUSCRIPT.md:14–17,192–205`, `README.md:13–15`

The pairing proof works for every odd prime. The manuscript establishes the exact tangent rank computationally only for four primes.

I independently confirmed the rank for two additional primes, and the universal rank claim admits a direct proof.

**Exact fix.** Write an arbitrary annihilating form using coefficient vectors \(L_{jk}\in(\mathbb F_p^3)^*\).

- The filler and principal terms force \(L_{jk}\) to annihilate every row incident with \(j\), and every row incident with \(k\).
- The rows incident with each normal span its two-dimensional orthogonal plane.
- Distinct normals are pairwise nonproportional. Thus \(L_{jk}=0\) for \(j\ne k\), and \(L_{jj}=c_j\ell_j\).
- The first two triple-row families force
  \[
  c_{v_i}=c_{d_i}=c_{h_0},\qquad
  c_{v_i}=c_{d_{i-1}}=c_{h_1}.
  \]
  Hence all coefficients coincide.

This proves the annihilator is exactly one-dimensional for every odd prime.

### P1.3 — Independent verifier materially misdescribes its methods and coverage

**Locations:** `independent_checks.py:4–8,80–121,279–332,467–599,648–654`, `MANUSCRIPT.md:321–323`, `README.md:26`

Three discrepancies exist.

- `bareiss_rank_sparse` performs modular Gaussian elimination with pivot inversion. It does not implement Bareiss elimination or compute integer rank.
- The purported determinant-based pencil check never computes a determinant.
- The independent odd-prime reconstruction reduces normals modulo \(p\) and never verifies the unique signed incident dot product \(-p\).

For \(p=3\), the independent representation gives incident integer dot products distributed as \(0\) nine times, \(3\) fourteen times and \(6\) once. It cannot directly certify the claimed signed-dot calculation.

**Exact fix.** Correct the algorithm descriptions, reconstruct signed normals separately for the integer incidence check, and independently test every supported incidence and its exceptional location. Use a genuinely different pencil-lifting test, such as direct mod-4 kernel lifting.

### P1.4 — Both vanishing checks permit substantial silent coverage loss

**Locations:** `verify_witt_carry.py:819–854,893–933`, `independent_checks.py:608–644,658–709`

I tested in-memory mutations that omitted parameter \((1,1)\) and discarded every triple support. Both verifiers continued reporting 2048 consistent pencils and 139 disconnected patterns.

The primary also accepted completely empty parameter and allowed-support loops.

The original loops are non-vacuous. Their counters fail to enforce the relevant internal coverage.

**Exact fix.** Require independently derived coverage totals. I obtained:

| Coverage invariant | Exact count |
|---|---:|
| Admissible pair supports across patterns | 132 |
| Admissible triple supports across patterns | 52 |
| Pencil null-pair equations | 36,480 |
| Equations with nonzero carry bit | 984 |
| Normalized pencils requiring corrections | 487 |

Check parameter-specific counts and introduce negative controls that must detect inconsistent lifting equations.

### P1.5 — Mutation suite heavily inflates semantic coverage

**Locations:** `mutate_witt_carry.py:62–169`, `README.md:61–62`, `MANUSCRIPT.md:325–327`

Of the 28 reported semantic kills:

| Mutation type | Count |
|---|---:|
| Changed verification predicates or expected constants | 23 |
| Forced refusals | 3 |
| Changed actual enumeration logic | 2 |

The two enumeration mutations are killed by outer cardinality checks. No supplied mutant corrupts the core witness arithmetic, carry computation, elimination, or kernel equations while retaining the original acceptance predicates.

**Exact fix.** Report expectation mutations and refusal tests separately. Add genuine computational mutations targeting cyclic indexing, filler signs, integer quotient arithmetic, tangent construction, elimination updates, support admissibility, kernel orientation, and carry-bit packing.

### P1.6 — Unexpected arithmetic exceptions can count as semantic kills

**Locations:** `mutate_witt_carry.py:42–52,202–215`

The harness examines the final stderr line and accepts an exception named `ArithmeticError` without establishing its origin.

I reproduced acceptance of an unrelated `ArithmeticError("unrelated arithmetic fault")` as a semantic kill. An arbitrary successful output change also qualifies as a prose kill regardless of mutation category.

**Exact fix.** Define a dedicated verification-failure exception with a stable check identifier. Require the expected identifier for each mutant. Reject unrelated exceptions, unexpected stderr, incorrect exit codes, and output-only differences from non-prose mutations. Propagate the outer interpreter mode to mutant subprocesses.

### P1.7 — `--check` is not read-only

**Locations:** `run_r4.py:247–271,281–282`, `verify_witt_carry.py:956–959`, `mutate_witt_carry.py:30–54`

The runner invokes the primary script, which unconditionally opens the certificate using `"w"`. The mutation harness creates and deletes temporary Python files directly inside the package directory. Successful mutants also execute the certificate-writing driver.

On a genuinely read-only snapshot, `--check` cannot complete. On a writable snapshot it can overwrite evidence during verification.

**Exact fix.** Add an explicit no-write certificate mode that compares serialized bytes in memory. Execute mutants through an isolated interpreter using stdin or `-c`, with certificate generation disabled. Reserve every filesystem write for `--write`. Compare the complete inventory before and after checking.

### P1.8 — Manifest and receipt verification are incomplete

**Locations:** `run_r4.py:46–54,138–175,247–291`, `SHA256SUMS.txt:1–7`

`SHA256SUMS.txt` excludes `R4_RECEIPT.json`. The runner checks a hard-coded subset, accepts unlisted files and extra manifest entries, and silently overwrites duplicate filenames while parsing.

It also compares only the aggregate stdout hash for each script instead of verifying the full recorded mode information.

Using in-memory input substitution, I confirmed acceptance of all of the following together:

- A corrupted per-mode return code.
- An empty `interpreter_modes` list.
- `"pycache_zero": false`.
- An additional receipt entry.
- An extra manifest entry and a conflicting duplicate followed by the correct digest.

The resulting check reported `R4 CHECK PASS`.

**Exact fix.** Include the receipt in the detached manifest, excluding only the manifest itself. Enforce exact inventory equality, unique canonical entries, and valid digest syntax. Reconstruct the complete deterministic receipt and compare it against the recorded receipt, including every mode and summary field.

## P2 — Minor defects

| Location | Finding and fix |
|---|---|
| `MANUSCRIPT.md:62` | Each nonzero binary point is incident with **three** nonzero normals. Replace “four” with “three.” |
| `MANUSCRIPT.md:294–295,331–333` | “Minimum separating length” ambiguously suggests global separation. Specify minimum length of a tuple with nonzero local carry class. |
| `independent_checks.py:124–157` | `sparse_rref_basis` returns previously stored echelon rows that can become stale after later row replacements. Membership remains valid, but the result need not be reduced. Return the final pivot rows or rename the function. |
| `run_r4.py:237–240,92–98` | Write-mode output includes absolute host paths, and the hygiene check only looks for cache directories. Print relative artifact names and add explicit hygiene checks. |
| `README.md:34–43` | The quick start regenerates evidence before checking it. Provide a verification-first workflow and place regeneration in a separate maintainer section. |

## Verified Strengths

### Independent witness calculations

I reconstructed the witnesses from incidence conditions and calculated ranks using exact sparse cross-multiplication on the full elementary tangent lists.

| Prime | Terms | Ambient dimension | Tangent rank | Rank after adjoining carry | Pairing mod \(p\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 28 | 147 | 146 | 147 | 1 |
| 3 | 32 | 192 | 191 | 192 | 2 |
| 5 | 52 | 432 | 431 | 432 | 4 |
| 7 | 72 | 768 | 767 | 768 | 6 |
| 11 | 112 | 1,728 | 1,727 | 1,728 | 10 |
| 13 | 132 | 2,352 | 2,351 | 2,352 | 12 |
| 17 | 172 | 3,888 | 3,887 | 3,888 | 16 |

- **Binary witness.** All 476 variations are annihilated by the dual. The 135/12 coordinate partition, integer pairing 9, and implemented carry weight 90 are correct.
- **Odd-prime obstruction.** The row and column identities hold universally. The divisibility argument uses \(p\mid p(p-1)/2\) for odd primes. The sole exceptional signed incident product is \(-p\), establishing the universal nonzero pairing.
- **Length-seven combinatorics.** The count \(1+12^2-6=139\) is correct. The six exclusions correspond to proportional basis matrices and are justified. Independent exhaustive cut enumeration confirmed disconnection in every case.
- **Thin-mode finite computation.** I exhaustively tested all \(512^2=262,144\) ordered binary \(3\times3\) pencil pairs directly through mod-4 kernel corrections, without symmetry reduction. All were consistent. This independently validates the finite pencil result.
- **Arithmetic.** AST inspection found zero floating-point literals, true-division operations, or bare assertions in all four scripts. The actual rank computations use exact integer modular arithmetic.
- **Source independence.** The two verifier files share no function names or identical source lines of at least 30 characters. Their witness rank implementations provide meaningful independent confirmation.
- **Reproducibility.** All seven listed SHA-256 digests match. The unchanged independent verifier and read-only in-memory replays of the primary and mutation harness reproduced all three recorded stdout hashes across the requested interpreter modes. The recomputed certificate matched byte-for-byte.
- **Snapshot hygiene.** No embedded local machine paths, internal tracking identifiers, cache directories, or unexpected artifacts were found in the supplied snapshot.

**Release decision:** Reject the current bundle. The core all-prime obstruction survives independent scrutiny, and the intended converse counterexample is repairable under the stated zero-factor convention. The present proof, certification, mutation, and sealing defects preclude a clean mathematical-verification pass.
