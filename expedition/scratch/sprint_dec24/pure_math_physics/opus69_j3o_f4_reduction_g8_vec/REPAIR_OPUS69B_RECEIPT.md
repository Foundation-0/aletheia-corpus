# Repair receipt: F₄ 81D → 29D reduction and the Glennie G₈ vector supremum

Every audit item was tested before any edit, with a separate exact evaluator (Cayley–Dickson doubling, honest 3×3 matrices, `Fraction`; no code shared with the verifier). The scratch scripts are not part of the package.

**Outcome: 18 of 19 findings confirmed and fixed. P2.9 is wrong for this directory, and was hardened anyway.** The constants 8/81, 4/27, 2/27, 8/9, 8/27 and 2, the orbit classifications, the Gram inequalities and the completeness of the reduction are unchanged.

Files: M = `MANUSCRIPT.md`, V = `verify_f4_glennie_reduction.py`, U = `mutate_f4_glennie_reduction.py`, R = `run_r4.py`, O = `OPUS69_MATH0_523_REPORT.md`. Line numbers refer to the final files.

## 1. Findings

| ID | Verdict | Exact witness or proof | Edits |
|---|---|---|---|
| P0.1 | CONFIRMED_FIXED | C = diag(2,2,−1), A = ((1,4,7) \| 2,1,a₃): dimensions (21, 3) for a₃ = 2 and (14, 0) for a₃ = 3, by exact rational rank. New criterion: with V ≠ 0, S ≠ 0, the group is Spin(7) iff κ = v²(s²+t²)²+(st(d₁−d₂)−u(t²−s²))² = 0, else G₂. It agrees with the exact rank on 98 slice triples in the independent code | M:91–128, V:922, V:981, V:994–1070, O:15 |
| P0.2 | CONFIRMED_FIXED | A = diag(1,0,−1), B = (0 \| 1,1,e₁), C = (0 \| e₂,e₄,0): ‖G₈‖² = 8. The bound (2/27)n_A³n_B³n_C², n_X = ½‖X₀‖², equals 8 there | M:130–134, V:1252, O:14 |
| P0.3 | CONFIRMED_FIXED | dim Stab = 36 at diag(1,1,−2) and 52 at I. The primitive idempotents span all 27 dimensions, so the collision set is singular at scalars. The coefficients F_k are polynomial in (c,c₃), so c ≠ c₃ decides them | M:245–258, V:1509, O:16 |
| P0.4 | CONFIRMED_FIXED | F = 1. New hypothesis: homogeneous of degree ≥ 1 in C; then F(A,B,C) = Φ(A,B,0) = F(A,B,0) = 0 at collisions. Otherwise Φ(A,B,0) = 0 must be required | M:264, V:1991 |
| P0.5 | CONFIRMED_FIXED | Kernel on spin-1 labels after dividing by Δ^m, r = n−3m: dimension max(0, r−2), exact for m ≤ 2, r ≤ 6. So r = 1, 2 are determined. For r ≥ 3 the ambiguity is real: Q₈·det C₀ | M:296–304, V:1618, O:40 |
| P0.6 | CONFIRMED_FIXED | Common zero: A = B = C = diag(1,0,−1). Separating points with Q₈ = 0: ‖G₉‖² = 128 (control 2, a spin-1 triple after scaling), 96 and 2592 | M:343–351, V:1764, O:39 |
| P1.1 | CONFIRMED_FIXED | Division by the relation leaves a+b·Re δ; both signs of Re δ occur over an open set (exact differential rank 10), so a = b = 0. Descent: a proper continuous bijection onto a closed set is a homeomorphism | M:76, M:81–87, V:1092 |
| P1.2 | CONFIRMED_FIXED | Every Δ^m divides 0; example Q₈(A,A,C) = 0 identically. Theorems 7 and 9 and the parity rule now need F ≠ 0; the parity proof is written out | M:241, M:250–256, V:152, V:1536 |
| P1.3 | CONFIRMED_FIXED | n = m = 0 gives ∇_CF = 0. For m ≥ 1 the factor Δ^m/(cᵢ−cⱼ) is a polynomial, so the slot formula continues to collisions | M:274–276, V:1495 |
| P2.1 | CONFIRMED_FIXED | U_{X,Y}Z = U_{X+Y}Z−U_XZ−U_YZ = {X,Z,Y}; three expressions for Q₈ agree exactly | M:34–43, V:612 |
| P2.2 | CONFIRMED_FIXED | A ↦ A+τB, B ↦ B+τA, C ↦ C+αA+βB and scalar shifts preserve G₈. B ↦ B+C does not (exact example). Singular Gram matrices are treated before dividing. Tangent argument and rank-2 path written for arbitrary M | M:219–223, M:229–235, V:1305, V:1319 |
| P2.3 | CONFIRMED_FIXED | Only the SU(3) quotient is bijective at every rank. V = ((d₁−d₂)/2, a₃) makes V·(V·S) = \|V\|²S | M:81, M:111–113, M:126–128, O:15 |
| P2.4 | CONFIRMED_FIXED | χ_a = ⟨P_a(C₀),e_V⟩ and the orbit-span step are given. 273 = 3276−(1+26+324+2652) = 325−52 = dim V(ω₃) by Weyl's formula; the wedge coordinates have rank 273 | M:260–266, M:288–290, V:1982, V:1991 |
| P2.5 | CONFIRMED_FIXED | The obstruction is stated for separated arguments in the three gauges only. L_X has eigenvalues λᵢ, (λᵢ+λⱼ)/2, so norm 1 on spin-1 X. The four optimised words are named | M:17, M:336–352, O:17, O:39 |
| P2.6 | CONFIRMED_FIXED | The plane is orthogonal to iK (K is not Hermitian). The Gram dependence has degrees {0,1}, so it is affine. Universal equality cases are listed and tested | M:380–389, M:405, V:1880, V:1893, O:18 |
| P2.7 | CONFIRMED_FIXED | All six survivors were reproduced on the old verifier. See §2 | V:603, V:1217, V:1385, V:1465, V:1675, V:2106, U:213 |
| P2.8 | CONFIRMED_FIXED | `"²".isdigit()` is true but `int("²")` raises. A 5000-digit string raises too. Both programs exited with 1 and a traceback | V:2141, U:224, R:124, R:108 |
| P2.9 | **AUDITOR_ERR_DISPROVED** | See §3 | M, O:62, R:39, R:94 |
| P2.10 | CONFIRMED_FIXED | Fox's bound is cited. It implies the operator corollary, and with Cauchy–Schwarz the inequality of Theorem 11, so that inequality is now N1. See §3 for the theorem number | M:20, M:391–400, M:439–451, V:1921, V:1954, O:18, O:60 |

## 2. Mutation classes that survived in the audit

| Old survivor | Now caught by | Mutants |
|---|---|---|
| first phase repeated seven times | seven distinct (Q₈, tr C³) values | M065 |
| η₁ used for every octonion direction | one test for each of the nine axes | M091 |
| only the first octonion component kept | same | M092 |
| (A,C) in place of (B,C) | the set of six pair labels, and six different values ⟨X,Y⟩ | M114, M115 |
| BACK replaced by the standard order | argument order compared with its label; evaluation uses the label | M081–M084 |
| powers ≥ 6 return zero | binomial expansions for powers 0 to 12 | M021 |

M114 is a gap found during this repair: a first version pinned only the labels and let that mutant survive.

Attribution is local to a group. A kill needs exit code 1, the assigned check as first failure, and a failed assertion. A failure by any other exception is counted separately (0 cases).

## 3. Where the audit is wrong or imprecise

- **P2.9.** The original `SHA256SUMS.txt` verified, and all five digests embedded in the original report matched it. The auditor's "actual" digests (`08ded67b…`, `94878564…`) are not those of the original files here (`1105bd98…`, `56c09fa3…`). The audit names the report `REPORT.md`, so its snapshot had been altered; that is the likely cause. The design was still fragile, so the report now has no digests and the runner rejects embedded ones.
- **P2.10.** The audit cites Fox's Theorem 6.5. In the preprint arXiv:2211.01073v3, which I read, the statement is **Theorem 6.1**: 0 ≤ K ≤ n/2 in the metric tr/n. The journal page could not be opened, so its numbering is unchecked. The manuscript cites the preprint number and says so.

## 4. Final verification

| Item | Result |
|---|---|
| Verifier | ALL PASS: 82 of 82 checks, 2669 items; full certificate |
| Mutation test | mutants 158 (mathematics 140, workload 11, guard 7): killed 158, survived 0, misattributed 0, killed only by an exception 0; checks with a mutant 82. Eight further fresh mutants, not in the bundled set, were also caught by the intended checks |
| `--jobs ²` | exit 2, message on stderr, no traceback, for all three programs; also tested: `٣`, `0`, `x`, missing value |
| `run_r4.py --write` | exit 0; R4 write: 3 modes, identical output, empty stderr; gate passed |
| `run_r4.py --check` | exit 0; R4 check: 3 modes, identical output, empty stderr; gate passed |
| `sha256sum -c SHA256SUMS.txt` | exit 0, 6 of 6 OK |
| `assert` statements, bytecode files, forbidden names and host paths | 0 in all cases, for M, V, U, R and `R4_RECEIPT.json` |

All runs used at most 4 workers; the runner's default is now 4 in total (it was up to 15).

```
f5774797a91603e8f6a04ad66914a79438eeb32c3862031c7c39cc8222950d00  MANUSCRIPT.md
1def665f70f28041a8eb99351e6f942ecb18acef0e8e407338a3109fe3b58980  OPUS69_MATH0_523_REPORT.md
dfa1a52e3ae539cc8c5099d628a349d20c718cae156ba4123f32ab012b58b81b  R4_RECEIPT.json
623f1fbcca710bd68fcb37aece78fdbf0633d49415af37bca22107bc51eb5ef5  mutate_f4_glennie_reduction.py
fea6e97cc78d2cc07c894a2bd6b7f681fc11507fe96e3fce18180fa95e85f912  run_r4.py
61b1b69ec3a74e0e0ada698ce449027fe29ea13b8196fd7fbb9370fb971b8109  verify_f4_glennie_reduction.py
```

## 5. Limits

- The connecting arguments are written proofs. They have not been formalised or externally reviewed; the forthcoming delta audit should check M:91–128 and M:264–266 first, since they contain new mathematics.
- The quoted G₉ value v and the bound 3v come from the companion study and were not reproved.
- Literature was checked only for Fox's paper. All novelty tags remain provisional.
