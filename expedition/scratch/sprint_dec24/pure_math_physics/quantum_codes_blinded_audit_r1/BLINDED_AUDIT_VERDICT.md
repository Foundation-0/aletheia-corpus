# Blinded Audit Verdict — CANDIDATE-QEC (distance-two odd-length upper bounds, controls)

**Audit date:** 30 December 2026 · **Snapshot:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/quantum_codes_blinded_r1/` (read-only, never modified)

## Verdict: **PASS_WITH_FIXES**

| Axis | Result |
|---|---|
| Operator-algebra reduction (Eqs. 1–11) | **Survives.** Every step was re-derived from first principles; no gap, sign error, or hidden assumption found. |
| Explicit-matrix stress test (n = 3, 5) | **2640 checks, 0 failures**, on 16 projectors (10 exact Gaussian-rational, 6 floating). A non-code negative control is correctly rejected. |
| Exact arithmetic (14 certificates) | **14/14** independently re-verified (zero shared code). Byte-identical output in all 3 modes, 0 stderr. |
| Candidate baseline | SHA256SUMS 27/27 OK. 4 scripts × 3 modes byte-identical, 0 stderr. |
| Checker soundness | No soundness defect. Six malformed inputs crash with an uncontrolled exception (low); two logs are stale (low). Both fixed in `candidate_hardening.patch`. |
| **Novelty** | **Downgraded.** Earlier public general-code claims equal (n = 9) or beat (n = 11–19) the candidate. Tally **9 N2 / 0 N1 / 5 N0 → 3 N2 / 0 N1 / 11 N0**. N2 remains only for n = 21, 23, 25. |

The mathematics is correct and the certificates are valid, so the nine general upper bounds K_max(n,2)_2 ≤ 108, 449, 1835, 7453, 30159, 121737, 490511, 1973833, 7934974 are proven. Fixes are needed for priority (six N2 rows → N0), for the stale logs and for JSON-intake hardening. All three are delivered and tested in the patch.

---

## Part 1 — Snapshot integrity and baseline reproduction

`sha256sum -c SHA256SUMS`: **27/27 OK.** Environment: CPython 3.14.8, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. Log: `logs/candidate_parity.txt`.

| Script | `-I -B` | `-I -O -B` | `-I -B -W error` | stderr |
|---|---|---|---|---|
| verify_quantum_codes.py | `42f4b3381b8ed771f36574f8130a3ba93226ffdebe16c5f0a3ceb36526311cfa` | identical | identical | 0/0/0 |
| mutate_quantum_codes.py | `d39c771830eb68e210b20174993440ae10058e1c60f504cb436ad9dddcd1629f` | identical | identical | 0/0/0 |
| audit_comparisons.py | `1244cc2cd78ca52dc1243e0afe7cde45c9975dbe45182b712464cb4518bb72a5` | identical | identical | 0/0/0 |
| crosscheck_balance.py | `13c757cf55fa449c7aa08db8aeb65eab210af88ae05f0c65257567e60653c56f` | identical | identical | 0/0/0 |

**Finding B1 (low, logs).** The verifier's stdout hash does not match the `2c5ec7a9…` recorded in `parity.txt`. The only differing line is `portfolio_sha256`: the actual value is `ddfab7d9…`, while `verification.txt` logs `c0be724b…`.

The current certificates regenerate byte-for-byte from `generate_quantum_codes.py`, which I checked in a temporary copy. So the logs were produced from an earlier build of the certificate files. The timestamps agree: the logs are 08:19 and the code/certificates 08:22. The other three hashes match the logs, and all gaps are unchanged, so this is a log-integrity defect, not a mathematical one.

---

## Part 2 — Line-by-line audit of the operator-algebra reduction

Notation is the report's: τ = 2^{-n}Tr, W = 2^nP/K, w_F = τ(WF), a_i = Σ_{|F|=i} w_F², h = 2^{n-2}/K, N = n−1.

### 2.1 Normalisation, MacWilliams, shadow, rotation, subcodes (Eq. 1)

| Claim | Independent verification | Status |
|---|---|---|
| Σa_i = 4h | τ(W²) = 2^n/K = 4h. | ✔ |
| B_j = K²2^{-n}ΣM_{ji}a_i | Tr(PEPE) = (K/2^n)²2^n Σ_F w_F² χ(E,F). Summing χ over \|E\| = j gives the q² = 4 Krawtchouk value. | ✔ |
| Σ i a_i = 3nh − hs | B_1 = K a_1 under detection, with M_{1i} = 3n − 4i. | ✔ |
| e = τ(WW̃) = Σ(−1)^i a_i ≥ 0 | YF̄Y = −F on each nonidentity site, so W̃ = Σ(−1)^{\|F\|}w_F F. W̃ ⪰ 0 because W̄ ⪰ 0. The trace of a product of two PSD operators is ≥ 0. | ✔ |
| Local rotation to (0,0,r_j), 0 ≤ r_j ≤ 1 | A local unitary acts by SO(3) on each site's traceless Paulis. It preserves supports, so it is orthogonal on each weight shell's coefficient space and every a_i is preserved. U E U† for single-site E is again single-site, so PEP = c_E P is preserved. r_j ≤ 1 because it is a Bloch length; the sign is fixed by the rotation. | ✔ |
| Higher ranks contain rank-K₀ codes | P′ ≤ P gives P′ = P′P = PP′, hence P′EP′ = P′(PEP)P′ = c_E P′ with the same c_E. Then w′_E = Tr(P′E)/K₀ = c_E. | ✔ |
| h ≥ 1 | Checked by the verifier. Also follows from (1): nh + hs = Σ(n−i)a_i ≥ n + Ns. | ✔ |

### 2.2 Biased complement (Eqs. 2–3)

- **Split-site blocks.** Write V = \|0⟩U₊ + \|1⟩U₋. The matrix units give U₊†U₊ = ⟨Π₀⟩I = (1+r)/2·I and U₋†U₋ = (1−r)/2·I. U₊†U₋ = ((⟨X⟩+i⟨Y⟩)/2)I, which is 0 in the rotated frame. ✔
- **Ranges.** Q₊ = 2U₊U₊†/(1+r) is a projector. Q₋ = 2U₋U₋†/(1−r) for r < 1, and 0 at r = 1 (U₋ = 0). Q₊Q₋ ∝ U₊(U₊†U₋)U₋† = 0. ✔
- **T and V.** T = (1+r)Q₊ + (1−r)Q₋ and V = (1+r)Q₊ − (1−r)Q₋. ✔
- **R.** R = (1−r²)I − T + rV = (1−r²)I − (1+r)(1−r)Q₊ − (1−r)(1+r)Q₋ = (1−r²)(I − Q₊ − Q₋) ⪰ 0. I − Q₊ − Q₋ is a projector. The boundary cases hold:
  - r = 0 gives R = I − Q₊ − Q₋.
  - r = 1 gives R = 0, a trivially valid shadow.
  - Q₊ + Q₋ = I gives R = 0.
  - Inhomogeneous r_j is harmless because each site is treated separately. ✔
- **Coefficients.** hT = h·2·(K/2^n)·2Σ_{F∌j}w_F F = Σ t_F F, and similarly hV = Σ u_F F with u_F = w_{Z_jF}. ✔
- **Eq. 3.** τ_N((hT)²) = 2^{-N}h²K[(1+r)² + (1−r)²] = h(1+r²), using rank Q_± = K (rank 0 only with coefficient (1−r)² = 0). Also τ_N(h²TV) = 2^{-N}h²K·4r = 2hr, and (t_I, u_I) = (1, r). ✔
- **Shadow of hR.** The identity coefficient of hR is (h−1)(1−r²). Nonidentity coefficients are −(t_F − ru_F). The N-site weight-one shadow Σ_{\|E\|=1}Tr(X E X̃ E) ≥ 0 equals 2^NΣλ_{\|F\|}x_F² with λ_i = (−1)^i(3N − 4i). This gives the displayed inequality. Dropping (1−r²)² ≤ 1 is valid. ✔
- **The −N term.** −NΣ_{F≠I}(−2rtu + r²u²) = −N[−2r(2hr − r) + r²(h(1+r²) − r²)] = N(3h−2)r² − N(h−1)r⁴. This is ≤ N(3h−2)r² exactly because h ≥ 1. ✔
- **Odd Gram block.** [[P_i, f_i],[f_i, C−f_i]] on (t, ru) expands to P t² + C r²u² − f(−2rtu + r²u²). The off-diagonal is +f, as stated. ✔
- **Even Gram block.** [[B, f_i],[f_i, P_i]] on (rt, u) plus (C − f_i)r²u² ≥ 0, which needs C ≥ f_i (checked). ✔

### 2.3 Summation over sites and the boxed inequality (Eq. 4)

- **Nonidentity square sums.** Σ_{F≠I}t_F² = h(1+r²) − 1 ≤ 2h − 1 and Σ_{F≠I}u_F² = h(1+r²) − r² = h + (h−1)r² ≤ 2h − 1 (uses h ≥ 1, r ≤ 1). Partial sums over one parity are smaller, so the bias-scaled costs are ≤ (B+C)(2h−1)r_j². Summed over sites this gives (B+C)(2h−1)s. ✔
- **Shell sums.** Σ_jΣ_{\|F\|=i}t_F² = (n−i)a_i exactly. Σ_jΣ_{\|F\|=i}u_F² ≤ (i+1)a_{i+1}, since each weight-(i+1) word has at most i+1 Z positions. Both odd-shell charges are applied. P_N = 0 because f_N = 0. ✔
- **Base-term identity and b.** These were re-derived. b equals Xiang's pure quadratic: substituting x = 2/h gives 4mx² − (6m²+15m−2)x + 6m(2m+1). So (4) extends the pure obstruction to all codes. ✔
- **ψ_i.** ψ₁ = Φ₁ + βh − N(3h−2) − NP₁ − (B+C)(2h−1); even ψ_i = Φ_i; odd ψ_i = Φ_i − (n−i)P_i − iP_{i−1}. Consistent with the summed inequality. ✔
- **Hidden assumptions.** None found. No step assumes equal r_j, s small, a₁ = 0, or purity. The only global hypotheses are h ≥ 1 (checked) and the parity of n (checked). The h ≤ 6/5 window is used only in the expository sign check.
- **Expository claims.** These were verified algebraically: Φ₁ = 6N² − 8N, ψ₁ ≥ 5N² − 157N/5 + 24/5, ψ_i ≥ (N−8)k + 12k²/7, b(1) = −4(N−1), b(6/5) = 2(9N² − 71N + 60)/25. ✔

### 2.4 Projector identity and moment argument (Eqs. 5–11)

| Step | Verification | Status |
|---|---|---|
| T_jP = (I + r_jZ_j)P | T U₊ = (1+r)U₊ and T U₋ = (1−r)U₋, by orthogonal ranges. | ✔ |
| hΣT_j = Σ(n−i)W_i; W_ev = (W+W̃)/2; WP = 4hP | Direct. | ✔ |
| (5) Y_*P = (tI − W̃/2)P, Σc_ia_i = t − e/2 | Y_*P = (nh − n + 1)P − W_evP = ((N−1)h − N)P − W̃P/2. The scalar form uses τ(Y_*W) = 4hτ(Y_*P). | ✔ |
| (6) A ≤ a, upper bound, τ(R_e²) ≤ ρx, τ(R_o²) ≤ σy | Uses 8c_i ≤ ψ_i, c_i ≥ 0 and γ ≥ 4 (so e/2 ≤ γe/8). ψ₂ = ψ_N = ψ_n = 0, and ψ₄ = 8c₄ = 8(N−4). | ✔ |
| (7) τ(H³) | Only triangles and triple edges survive. Triangles contribute Σ_{i≠j}Σ_k tr(B_ijB_jkB_ki), bounded by √(2(1−Δ)(4−3S+2z)) via Hölder and Cauchy–Schwarz, using Σ_{i≠j}(m_i−b_ij²)(m_j−b_ij²) = 4−3S+2z. A triple edge gives −6 det B, with 6\|det\| ≤ 3sd² ≤ (3/2)b²d. Cauchy–Schwarz then gives τ(H³)² ≤ 8 − 6S + 25z/4. Maximised over S ≥ max(4/n, 2z), the maximum is at z = 2/n: **8 − 23/(2n)**. | ✔ |
| (7) ‖(H²)₄‖² | 12 × Σ_disjoint b_e²b_f² = 6(1 − S + z) ≤ 6(1 − 2/n). | ✔ |
| (7) ‖H²‖ | Weight-2 part ≤ √8 + 2/√3 < 4, using ‖cof B‖_F² ≤ b⁴/3. There are no odd weights because the anticommutator kills the weight-3 terms. Total ≤ 1 + 16 + C₄² < 25. | ✔ |
| (8) L ≥ I₀ − I₁x | L = 1 + (τ(H³) + τ(W₄H²))/a. Tangent bounds √z ≤ (z+v²)/(2v). Needs I₁ ≥ 0 and x₄ ≤ x ≤ b (checked). | ✔ |
| (9) X + Y ≤ 4hL − A − L², X ≤ 2hL + 2hD√e − A − L² | ‖(BH+HB)/2‖ ≤ ‖BH‖. ‖WH‖² = 4hLa. ‖W̃W‖² = τ(W²W̃²) = 16h²e. τ(W̃X) = τ(WX) for even X. The A and LH components are orthogonal projections. | ✔ |
| (10) (cL−t)u ≤ √(ρxX) + √(σyY) + √(heL) | Exact identity (cL−t)a = −τ(J_e′R_e) − τ(J_oR_o) − Re τ(W̃WH)/2. The mixed bound τ(W̃WH) = 4hτ((HP)†(W̃P)) gives ≤ 2√(hLae). L ≥ 0 because W ⪰ 0. | ✔ |
| (11) G | Young blocks, (9) weighted r(X+Y) + (p−r)X (needs p ≥ r), L² ≥ 2L₀L − L₀², M > 0, μ ≥ max(ρ/p + MI₁, σ/r), μ > ℓ, completing the square in √e. Reproduced symbol for symbol. | ✔ |

**Conclusion of Part 2.** No gap. Every inequality's direction, every sign and every boundary case (r = 0, r = 1, Q₊ + Q₋ = I, inhomogeneous r_j, impure codes) checks out. The reduction is a complete proof, conditional only on the standard facts used (KL detection, MacWilliams identity, Rains shadow positivity, Hölder and Cauchy–Schwarz).

### 2.5 Explicit-matrix stress test (`stress_operator_proof.py`, log `logs/stress_full.log`)

Every intermediate claim was evaluated directly on 2^n × 2^n matrices, with no use of the identities being tested:
- detection; B_j for all j by brute force over 4^n words; shadow S_j ≥ 0
- Eq. (1); local-unitary invariance (exact rational SU(2))
- the U_± relations; Q_± projectors and ranks; T, V, R, and R ⪰ 0 by exact Hermitian LDL
- t_F and u_F against the n-site coefficients; Eq. (3)
- the weight-one shadow of hR computed directly and compared with the displayed formula; the −N identity and bound
- every per-word Gram bound; the per-site and summed bounds; the shell-sum identities
- (4), including exact equality of the slack with the summed shell bound
- T_jP, hΣT_j, W_ev, W² = 4hW, (5) operator and scalar forms
- H² weights; the three (7) bounds; the L identity; τ(J), τ(JH)
- (9a), (9b), ‖W W̃‖² = 16h²e, the (10) identity, the mixed bound, (10), and the Young-weighted (11) form at 50 random weights

| Projector | n | K | h | r_j | Arithmetic | Result |
|---|---|---|---|---|---|---|
| product \|000⟩ | 3 | 1 | 2 | 1,1,1 (maximal bias) | exact | pass |
| GHZ (+ local-unitary test) | 3 | 1 | 2 | 0,0,0 | exact | pass |
| W state | 3 | 1 | 2 | 1/3 ×3 | exact | pass |
| inhomogeneous (5,3,2,1) (+ local-unitary test) | 3 | 1 | 2 | 29/39, 19/39, 13/39 | exact | pass |
| ring-CWS ((5,6,2)), nonadditive (+ local-unitary test) | 5 | 6 | 4/3 | 0 | exact | pass (a₂ = 0, so §3 is vacuous) |
| [[4,2,2]] ⊗ \|0⟩ | 5 | 4 | 2 | 0,0,0,0,**1** | exact | pass |
| rank-2 subcode of the above | 5 | 2 | 4 | 0,0,0,0,1 | exact | pass |
| coset mixture (4/5, 3/5), impure (+ local-unitary test) | 5 | 4 | 2 | 0,0,0,0,7/25 | exact | pass |
| twisted coset mixture, nonadditive, impure | 5 | 3 | 8/3 | 0,0,0,0,7/25 | exact | pass |
| rank-4 subcode of ((5,6,2)) (P′ ≤ P) | 5 | 4 | 2 | 0 | exact | pass |
| 4 random states, rotated frames | 3 | 1 | 2 | e.g. 0.77, 0.74, 0.71 | float | pass |
| random impure codes (gradient search, residual < 1e-26) | 5 | 2, 3 | 4, 8/3 | all five nonzero, inhomogeneous | float | pass |
| **negative control**: non-converged K = 4 projector (not a code) | 5 | 4 | — | — | float | correctly **fails** detection (26 expected failures, isolated) |

**Totals: 2640 checks, 0 failures.**

Transparency note: the first quick run exposed a bug in *this audit's* harness. The Pauli-coefficient routine used the wrong matrix element, which flips the sign of every word with an odd number of Y's. That bug alone caused every early failure; even rank-1 states failed detection, which they satisfy trivially. After the one-line fix, everything passes.

`locality_adversarial.py` (log `logs/locality_adversarial.log`) checks the closed forms for τ(H³), ‖(H²)₄‖² and ‖H²‖² against explicit matrices (maximum deviation 6.7e-16). Hill climbing for n = 3..12 found no violation of 8 − 23/(2n), 6(1 − 2/n) or 25. The near-extremal complete-ZZ family reaches τ(H³)² = 8(n−2)²/(n(n−1)), for example 7.05 against a bound of 7.54 at n = 25. The hill climbing is a sanity check only; the constants rest on the analytic proof above.

---

## Part 3 — Independent exact-rational recheck (`independent_quantum_codes_recheck.py`)

**Construction.** Pure stdlib with zero imports from the candidate. The AST audit (`ast_audit_recheck.py`) finds 0 float literals, 0 `/` operators, 0 asserts, and no float/eval names; imports are fractions, hashlib, json, math, sys.

**Own derivation route:**
- Krawtchouk and MacWilliams rows from explicit polynomial products, cross-checked by the involution M² = 4^n I at all portfolio lengths and by brute-force Pauli character sums for n ≤ 5.
- γ and ψ obtained by **solving** for the two MacWilliams multipliers and the spin multiplier from the summed shell form under ψ₂ = ψ_N = ψ_n = 0, rather than by reusing Φ. The result is checked against the dual's `spin` and the closed form of b.
- G computed **twice**: by the closed form, and by an exact sum of the certified inequalities in formal coordinates (1, L, L², X, Y, x, y, e, √e). The L, L², X, Y coefficients must cancel exactly.
- The C₃² and C₄² maxima re-derived; the D = 5 bound checked rationally.
- Every Gram block re-derived, PSD-checked by exact LDL^T, and compared entry by entry with the certificate.

| Cert | Route | n | K₀ | U | Blocks | G (exact; ⌊10⁹G⌋) |
|---|---|---|---|---|---|---|
| detect09 | moment | 9 | 109 | 108 | 15 | 17418487 (48/49-digit fraction) |
| detect11 | shell | 11 | 450 | 449 | 10 | 848/3375 → 251259259 |
| detect13 | moment | 13 | 1836 | 1835 | 19 | 706042883 |
| detect15 | moment | 15 | 7454 | 7453 | 21 | 153300961 |
| detect17 | moment | 17 | 30160 | 30159 | 23 | 4011747 |
| detect19 | moment | 19 | 121738 | 121737 | 25 | 17254981 |
| detect21 | moment | 21 | 490512 | 490511 | 27 | 6685940 |
| detect23 | moment | 23 | 1973834 | 1973833 | 29 | 1286867 |
| detect25 | moment | 25 | 7934975 | 7934974 | 31 | 633965 |
| code05 | LP + shadow | 5 | 7 | 6 | 1 | 1 |
| code10 | LP + shadow | 10 | 25 | 24 | 1 | 1 |
| ame04 | two-copy | 4 | 1 | 0 | 1 | 1/2 |
| ame08 | two-copy | 8 | 1 | 0 | 3 | 32/81 |
| ame12 | two-copy | 12 | 1 | 0 | 6 | 81/1024 |

**Result: 14/14 PASS.** Every recomputed G equals the certificate's `gap`, and all 212 blocks match.

3× R4 parity (`logs/independent_parity.txt`): `-I -B`, `-I -O -B` and `-I -B -W error` all exit 0 with 0 stderr bytes and stdout SHA-256 `f3eba056fa3775943d5468ca11d6cc4688522923590f5a935cb67353e813b12d`.

---

## Part 4 — Boundary and soundness audit, hardening patch

`check_boundaries.py` ran 62 tests (logs `logs/check_boundaries_original.log` and `logs/check_boundaries_patched.log`). Its 3× parity is `cf4e657e304a5dbfb5c63dc2c62e87e87239c2ea438be7ca825f37fda6c6c0db`, 0 stderr.

| ID | Finding | Severity | Status |
|---|---|---|---|
| B1 | `verification.txt` / `parity.txt` carry a stale portfolio digest (`c0be724b…` against the actual `ddfab7d9…`; verifier stdout `2c5ec7a9…` against `42f4b338…`) | low (logs) | fixed: logs regenerated, SHA256SUMS updated |
| B2 | Six malformed inputs (invalid UTF-8, BOM, trailing garbage, empty input, nesting depth 10⁵, a 5000-digit integer) are rejected only by an uncontrolled `UnicodeDecodeError` / `JSONDecodeError` / `RecursionError` / `ValueError`, not by the checker's `Invalid`. Never accepted; not a soundness hole. | low (guard) | fixed: decoding is wrapped and re-raised as `Invalid` |
| B3 | Prior-art ledger and report omit two earlier public general-code claims (Part 5). The tally and "Prior U" column are out of date. | **medium (doc / novelty)** | fixed: report, table and ledger amended |
| — | Other guards behave correctly: h ∈ [1, 6/5], odd n ≥ 9, d = q = 2, AME parameters, K = 1 for swap, canonical rationals, booleans, floats/NaN/exponent tokens, `\u0055` duplicate keys, spin ≠ γ, indefinite or coupled-null blocks, u² > A, r > p, a small μ, ℓ = 0, ρ = 0, v = 0, header and U tightening, an overstated gap, a real code (K = 6 at n = 5) | — | 0 unexpected outcomes |
| N1 | Report remark: the (B+C)(2h−1)s cost and the D = 5 constant are loose but valid. The h ≤ 6/5 window is only needed for the expository sign check. | nit | none needed |

**`candidate_hardening.patch`** (124 lines; SHA-256 `9023412042fa4f8be4ec993d2efd366bbcded45e1a505cac4ecc5e6855c1d729`). Apply with `patch -p1` inside a copy of the snapshot. It touches `verify_quantum_codes.py`, `CANDIDATE_REPORT.md`, `PRIOR_ART_QUANTUM_CODES.md`, `verification.txt`, `parity.txt` and `SHA256SUMS`.

Tested on a fresh temporary copy (log `logs/patch_verification.log`; `_tmp/` deleted afterwards):
- applies cleanly; `sha256sum -c` all OK
- the verifier gives identical stdout `42f4b338…` in all 3 modes with 0 stderr
- `reproduce.py` regenerates all 14 certificates byte-identically, and all four scripts again give 3 identical streams
- mutation suite unchanged (`d39c7718…`)
- boundary tests: 0 uncontrolled rejections, logs no longer stale
- independent recheck still 14/14

---

## Part 5 — Prior art and novelty

**Located and confirmed directly** (GitHub API and raw files at pinned commits):

1. **C. Xiang, aiXiv 2612.03867 v2 (27 Dec 2026), Table 2.** General bounds 109, 450, 1837, 7461, 30184, 121815, 490771, 1974718, 7938031. Pure-only bounds 109/449/1836/… (two-copy) and 108, 446 (three-copy, n = 9, 11). Section 6(i) leaves general ≤ 108 at n = 9 open. The candidate's transcription is correct.
2. **Physics Commons issue 4203 (created 2026-12-20, labelled accepted).** Claims a general K_max(9,2)_2 ≤ 108, including impure, asymmetric and nonadditive codes, by a signed partial-trace complement and 24 integer Gram factors. Unrefereed.
3. **Z. Nie, "Dimension bounds for odd-length binary quantum codes of distance two", v2.0 (commit d1613a88, 2026-12-27).** Covers codes "with arbitrary one-qubit marginals" and allows nonadditive codes. Combined bounds: **108, 444, 1815, 7379, 29879, 120669** at n = 9, 11, 13, 15, 17, 19. No finite bound at n ≥ 21. Unrefereed, with exact integer certificates in the repository (not replayed here).
4. **Physics Commons issue 12435 (2026-12-29).** Pure or low-bias only, K ≤ 107 at n = 9. It states the unrestricted bound remains 108, so it does not affect the general scope.
5. **Controls, confirmed in the primary sources:**
   - K(5,2) = 6: Rains, quant-ph/9704043, with ((5,6,2)) from Rains–Hardin–Shor–Sloane.
   - ((10,24,3)) optimal by the LP bound: Yu–Chen–Oh, 0709.1780.
   - AME(4,2) nonexistence: Higuchi–Sudbery, cited in Huber–Eltschka–Siewert–Gühne.
   - AME(8,3) and AME(12,4) nonexistence: arXiv 1708.06298, whose lists match the candidate's two-copy scan exactly.
6. **Other tables:** the Huber online SDP table (no update since March 2026), the qiqc-op entry (100–111, edited 27 Nov), and codetables.de (stabilizer scope only). None pre-empts.

**Not opened directly:** the PDFs of arXiv 2408.10323 and 2603.19901. Their status rests on the Huber table and on Xiang's paper. No search can certify global absence of competing work.

| Row | Candidate U | Strongest located prior (general scope) | Classification |
|---|---|---|---|
| detect09 | 108 | 108 (issue 4203, 20 Dec; Nie v2.0, 27 Dec) | **N0** (equal; independent proof) |
| detect11 | 449 | 444 (Nie v2.0) | **N0** (weaker) |
| detect13 | 1835 | 1815 (Nie v2.0) | **N0** (weaker) |
| detect15 | 7453 | 7379 (Nie v2.0) | **N0** (weaker) |
| detect17 | 30159 | 29879 (Nie v2.0) | **N0** (weaker) |
| detect19 | 121737 | 120669 (Nie v2.0) | **N0** (weaker) |
| detect21 | 490511 | 490771 (Xiang) | **N2** (provisional; −260) |
| detect23 | 1973833 | 1974718 (Xiang) | **N2** (provisional; −885) |
| detect25 | 7934974 | 7938031 (Xiang) | **N2** (provisional; −3057) |
| code05 | 6 | 6 (Rains 1999) | N0 |
| code10 | 24 | 24 (LP; Yu–Chen–Oh) | N0 |
| ame04 | nonexistence | Higuchi–Sudbery / HESG 2018 | N0 |
| ame08 | nonexistence | HESG 2018 shadow exclusion | N0 |
| ame12 | nonexistence | HESG 2018 shadow exclusion | N0 |

**Final tally: 3 N2 (n = 21, 23, 25), 0 N1, 11 N0.**

**Caveats.**
- The pre-empting n = 9–19 sources are unrefereed and were not replayed in this audit. They are nonetheless dated public claims, which is enough to remove priority.
- The candidate's certificates remain valid independent proofs of the stated (weaker or equal) bounds.
- At n = 21–25, Nie's method might extend, but no such bound is stated, so the N2 tags are provisional.
- In every row the candidate correctly separates general from pure-only and stabilizer scopes; there is no scope confusion.

---

## Reproduction (from the audit directory)

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
(cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/quantum_codes_blinded_r1 && sha256sum -c SHA256SUMS)
./run_parity.sh                                   # candidate 3x parity
python3 -I -B independent_quantum_codes_recheck.py   # 14/14 exact recheck
python3 -I -B ast_audit_recheck.py
python3 -I -B check_boundaries.py                 # 62 adversarial/boundary tests
python3 -I -B -u stress_operator_proof.py         # 2640 explicit-matrix checks (~10 min)
python3 -I -B -u locality_adversarial.py          # two-body constants
```

Files: `independent_quantum_codes_recheck.py`, `ast_audit_recheck.py`, `check_boundaries.py`, `stress_operator_proof.py`, `locality_adversarial.py`, `run_parity.sh`, `candidate_hardening.patch`, and `logs/` (candidate_parity, independent_parity, independent_recheck, check_boundaries_{original,patched,parity}, patch_verification, stress_full, stress_quick, locality_adversarial, ast_audit_recheck).
