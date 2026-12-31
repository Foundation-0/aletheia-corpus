# Independent re-audit

**The mathematics passes. The verifier has two remaining adversarial coverage gaps.** Both allow specific reductions in test coverage while still reporting `102/102` with byte-identical stdout.

No files were modified.

## 1. Mathematical findings

| Item | Result | Evidence in `MANUSCRIPT.md` |
|---|---|---|
| G1 — Simultaneous reduction | PASS | Lines 89–110 |
| G2 — Maximiser orbits and stabilisers | PASS | Lines 168–220 |
| Master factorisation and antisymmetry | PASS | Lines 112–126 |
| Sharp global bound | PASS | Lines 128–150 |
| Corollary 3 — Exact \(1/54\) | PASS | Lines 152–164 |
| G5 — Necessity versus sufficiency | PASS | Lines 236–247 |

**G1.** The revised construction is valid, including both zero-slot cases, real \(w=\pm1\), and vanishing imaginary part of \(x_3\). Choosing an imaginary unit \(b\perp w\) makes \(a=-bw\) an imaginary unit. Consequently,
\[
a(bx_2)=-|x_2|(bw)^2=|x_2|.
\]
The two transformations preserve the already-real first slot. No cube-root, open-orbit or division-by-zero gap remains.

**G2.** Equality forces \(A=A_0\) and \(N=\sqrt3M_B\in U(3)\) with \(\det N=i\varepsilon\). The residual \(SU(3)\) action is transitive for each sign. The stabiliser fixes \(e_1,e_2,e_4\), hence fixes all octonions. I independently computed that both canonical triples generate the full 27-dimensional Jordan algebra. The two simply transitive orbits and their exchange under \(B\mapsto-B\) follow. The identification with compact \(F_4\) agrees with [Baez, The Octonions](https://math.ucr.edu/home/baez/octonions/node15.html).

**Sections 3–5.** An independent exact expansion using explicit octonion matrices and unpacked polynomial monomials reproduced all 576 coefficients of \(128Q\), including 288 coefficients of each sign \(\pm256\), and confirmed antisymmetry.

**Corollary 3.** The fixed-frame divisibility argument is sound. Evaluating at the same three frames gives
\[
8|\Phi|\leq \frac4{27}
\quad\Longrightarrow\quad
|\Phi|\leq\frac1{54}.
\]
Repeated eigenvalues introduce no division problem.

**G5.** Both counterexamples are valid. Complex independence and noncommutativity are necessary but insufficient. The revised discussion correctly distinguishes \(Q=0\) from \(G_8=0\).

## 2. Independent execution

| Interpreter flags | Exit | Stderr | Checks |
|---|---:|---:|---:|
| `-I -B` | 0 | 0 bytes | 102/102 |
| `-I -O -B` | 0 | 0 bytes | 102/102 |
| `-I -B -W error` | 0 | 0 bytes | 102/102 |

All three stdout streams were byte-identical at 9,097 bytes. Separate JSON executions also reproduced `verify_report.json` byte for byte.

| Artifact | Independently reproduced SHA-256 |
|---|---|
| stdout | `5c58a78d680c453a80727ebc23b4756191a7c7a9e2af9871de106abdea16c6a0` |
| JSON | `6c49e303134b13c75d150170231543d6c8fa10c58d0ec1f4f539eb9a1bbd8992` |
| Ordered check IDs | `840e027adf926bcede5f6efc4b6c5a6df63182589b097427d333b1f1a82d2d10` |

All match `R4_PARITY.json`.

- **G3 manifest:** PASS. Exactly 102 distinct IDs across 12 sections, with 102 corresponding `CHECK` sites. Ordering, completeness and strict Boolean enforcement are genuine. See `verify_glennie_global_j3o.py:23–202,2016–2048` and `run_r4.py:24–25,52–60`.
- **G4 integrity:** PASS. `sha256sum -c SHA256SUMS.txt` exited 0 for all nine files, before and after the audit.
- **Source hygiene:** Zero floating-point or complex literals, zero bare assertions, zero true divisions and zero floating-point constructor calls.
- **Packaged mutation suite:** Independently replayed all 96 mutations through stdin in standard isolated mode. All 96 failed at their assigned checks, covering 73 mathematical and 23 guard mutations. The results agree with `mutation_report.json`.

## 3. Remaining blockers

I tested **17 additional adversarial edits** independently. Twelve were detected correctly, including deleted checks, duplicated IDs, an omitted final check, incorrect zero-slot handling, reversed canonical signs and an incorrect frame constant.

Five survived.

### B1 — Zero-slot coverage can silently collapse

**Evidence:** `verify_glennie_global_j3o.py:1439–1441,1460–1475`.

| Adversarial edit | Result |
|---|---|
| Line 1439, replace `(a,b,c)` with `(a,b,b)` | SURVIVED |
| Line 1440, replace `generic_A(rng,m)` with `generic_A(rng,(m[0],m[1],m[1]))` | SURVIVED |

The second mutation survived all three interpreter modes with the original stdout hash.

Direct instrumentation confirmed that the original verifier exercises all eight patterns. The mutated verifier exercises only four distinct generated patterns and misses `010`, `101`, and `110` even after including the hand-crafted cases.

Nevertheless, it reports:

```text
PASS S3.step2_normal_form_reached  -- all 8 zero-slot masks, ...
SUMMARY 102/102 checks passed, 0 failed
```

The existing mutation at `mutate_glennie_global_j3o.py:209–210` detects reduced cardinality but misses duplicated patterns that preserve cardinality.

**Required fix:** Derive the actual presence masks from the generated elements, require all eight distinct masks, and compare them with their declared labels.

### B2 — Orbit-sign and spectrum-order coverage can silently collapse

**Evidence:** `verify_glennie_global_j3o.py:1883–1896,1912–1952`.

| Adversarial edit | Result |
|---|---|
| Line 1885, replace `(1,-1)` with `(1,1)` | SURVIVED |
| Line 1918, replace `n % 6` with `n % 3` | SURVIVED |
| Line 1934, replace `(1,-1)` with `(1,1)` | SURVIVED |

All three produced the original stdout hash. The coverage descriptions at `verify_report.json:323–325,343–345` consequently remain successful even when the claimed sign or permutation coverage is absent.

**Required fix:** Independently count the observed determinant phases, signed witness values and distinct initial spectral orders. Require the announced coverage and add corresponding mutation tests.

### Fix feasibility

I tested both proposed guard improvements entirely in memory. The strengthened verifier rejected all five surviving mutations at their relevant checks, while the unmodified mathematical baseline retained `102/102` and its original stdout hash.

## 4. Conclusion

The sharp supremum \(4/27\), master factorisation, two-orbit theorem, trivial stabilisers, Hessian certification and \(1/54\) constant withstand re-audit. The original G3 defect concerning missing named checks is repaired.

The remaining blockers concern fail-closed enforcement of the coverage claimed *within* those named checks. They do not undermine the mathematical theorem, but they prevent an unconditional pass under the requested strict adversarial standard.

**VERDICT: PASS_WITH_FIXES**
