# CANDIDATE — Exact-Rational Higher-Distance & Qutrit Quantum-Code Bounds: Report

**Bottom line.** 23 exact-rational nonexistence certificates for general (non-stabilizer, impure allowed)
quantum codes `((n,K,d))_q` all verify with zero floats (q = 2: d = 3, 4, 5; q = 3: d = 2, 3, 4). All 23 carry a conservative N0 tag.
Two are rational G1 reproofs of bounds already certified exactly over Q(√3) in
[Anglès Munné and Huber, §§4.1–4.2](https://arxiv.org/pdf/2603.19901#page=9).
The negative solver scans below describe this search only. Use the hardened verifier on the
migrated release after running `python3 -I -B refresh_release.py` once on a newly patched copy.
Verify the external release digest before trusting the local manifest.

---

## 1. Diagnosis of `scan1.log` (`c* ≈ −1e-8` on ((7,3,3)), ((9,13,3)), ((11,7,4)))

**SDP feasibility remains unproved by these runs.** A near-zero dual optimum,
a failed interior search and unsuccessful rationalisation do not certify a feasible primal.
The following test is for the weaker LP.

All three points are **LP-feasible with exact rational witnesses**, e.g. ((7,3,3)): A = (1,0,0,0,7,14,56/3,2);
   ((9,13,3)): A = (1,0,0,0,0,4/13,136/13,252/13,107/13,0); ((11,7,4)): A = (1,0,0,0,0,0,1122/49,3300/49,4455/49,2200/49,330/7,900/49).

This agrees with the literature: Rigby et al. Table III still lists ((7,3,3))₂ as open (2–3) and ((11,·,4))₂ as 4–7. The LP points do not settle SDP feasibility.

**Real defects found and fixed while resuming** (each would have undermined a claim):

| defect | effect | fix |
|---|---|---|
| `K = 1` rows: no purity `A_j = 0 (1 ≤ j < d)` and no `A = B` | ((7,1,4)) could not be refuted at all. ((n,1,d)) codes are pure by definition (Rains, MNH) | added `PU_j` / `PS_j` rows to the LP and SDP models and the verifier |
| shadow coefficient `(q−1)**(n−i−j+s)` with a negative exponent | for q = 2 it evaluates `1**(−k) = 1.0`, a **float** that leaked into "exact" rows (value correct, type wrong) | summation restricted to `s ≥ i+j−n`; the verifier now checks at runtime that every row coefficient is an `int` |
| least-norm exactification via `(AAᵀ)⁻¹` | every Y entry gets ~thousand-digit rationals: 7 MB for 3 certificates | new `solver/sdpexact.py`: round in normalised ψ-space (den 2⁴⁶), map back by an exact rational diagonal congruence, cancel the residual on a QR-pivoted subset of single symmetric entries plus equality multipliers (exact `flint` rref). Total size is now 380 KB (gz: 204 KB for the whole `certificates/`) |
| full G1–G4 dual nearly singular (`t ≈ 6e-9` for ((8,9,3))) | rationalised Y not PSD | certificates use the **G1-only** dual (margins `t = 2.5e-5, 2.2e-6, 1.4e-4`). It needs fewer model assumptions, which is a feature |
| certificate field `implies` for K₀ = 1 | claimed `K_max ≤ 0`, but a 1-dim subspace of a larger code need not be pure | text corrected: "no pure state …; says nothing about K ≥ 2" |
| `solver/gtilde.py` (stabilizer Γ̃ control) | `KeyError` (odd t−p key produced by mislabelled pairs) | **not fixed**, abandoned; replaced by float random-projector checks (§2.5) and SDP non-refutation of six real codes (§4) |

## 2. Theory (all statements for general codes; any restriction is stated explicitly)

**2.1 Enumerators.** For a projector P of rank K on (ℂ^q)^{⊗n} and a nice error basis {E} (Paulis for q = 2,
Heisenberg–Weyl X^aZ^b for q = 3): A_j = K⁻² Σ_{wt E=j} |Tr EP|², B_j = K⁻¹ Σ_{wt E=j} Tr(EPE†P), so A₀ = B₀ = 1 and
0 ≤ A_j ≤ B_j. **MacWilliams:** B_j = (K/qⁿ) Σ_i K_j(i;n,q²) A_i, with K_j(i;n,Q) = Σ_s (−1)^s (Q−1)^{j−s} C(i,s) C(n−i,j−s).
**Knill–Laflamme:** B_j = A_j for 1 ≤ j < d. For **K = 1**, A ≡ B holds identically, and by definition A_j = 0 for 1 ≤ j < d.

**2.2 Monotonicity in K (K₀ ≥ 2).** If a ((n,K,d)) code with projector P exists and K' < K, take any K'-dim subspace with
projector P' ≤ P. Then P'EP' = P'(PEP)P' = c_E P', so a ((n,K',d)) code exists. Hence refuting ((n,K₀,d)) gives
K_max ≤ K₀ − 1 for K₀ ≥ 2. (For K₀ = 1 this argument fails because purity is not inherited, see §1.)

**2.3 General-q shadow (re-derived).** On two copies, SWAP = q⁻¹ Σ_{E single-site} E ⊗ E†, and
Tr[(E⊗E†)(P⊗P)] = |Tr EP|². The site operators Π_± = (I ± SWAP)/2 are PSD, so
Tr[(⊗_{m∈T} Π_− ⊗_{m∉T} Π_+)(P⊗P)] ≥ 0 for every subset T. Expanding each site, a weight-0 letter contributes
((q−1)x + (q+1)y)/(2q) and a weight-1 letter contributes (y − x)/(2q), where x marks Π_− and y marks Π_+. Summing over |T| = n−j gives
**S_j := Σ_i R_j(i) A_i ≥ 0 with R_j(i) = [yʲxⁿ⁻ʲ] ((q−1)x+(q+1)y)^{n−i}(y−x)^i.**
For q = 2 this is Rains' S(x,y) = A(x+3y, y−x). Checked: (i) `solver/check_conventions.py` with random projectors for
q = 2 (n ≤ 4) and q = 3 (n ≤ 3): |B − MacWilliams(A)| ≤ 7e-14, min S_j ≥ −5e-14, min(B−A) ≥ −4e-15;
(ii) exactly, in the verifier, on ten explicit stabilizer codes (§4); (iii) exactly, as an identity against a
second, polynomial-expansion implementation (q = 2, 3; n ≤ 12).

**2.4 LP certificate (Farkas).** Rows: KL_j (eq), BA_j ≥ 0 (j ≥ d), SH_j ≥ 0, plus PU_j/PS_j for K = 1, with
A_i ≥ 0 implicit. A certificate is a set of exact multipliers y, with y_r ≥ 0 on inequality rows, such that
Σ y_r row_r = c₀ + Σ_{i≥1} c_i A_i where c_i ≤ 0 and c₀ < 0. Any feasible A then gives 0 ≤ c₀ + Σ c_i A_i ≤ c₀ < 0, a contradiction.

**2.5 SDP certificate (Terwilliger / MNH).** MNH (arXiv:2408.10323, Thm 22 / Eq. 141) symmetrise the moment matrix
Γ_{a,b} = Re(x_a x_b w_{ab} x_{ab}), with x_a = Tr(ρσ_a), ρ = P/K, and σ_aσ_b = w_{ab}σ_{ab}, over the automorphisms of the Pauli
basis that fix the identity. The result Γ̃ lies in the Terwilliger algebra of H(n,4) and is block-diagonalised (GST 2006) into blocks
(a,k) of size n+a−2k+1. Constraints used by our certificates:
**G1 blocks ⪰ 0**; row sums Σ_b Γ_{a,b} = (2ⁿ/K) x_a² (rows RS_k); A_i = 3ⁱC(n,i)·x_{(i,0,0,0)} ≥ 0; all LP rows of §2.4.
The certificate is exact PSD matrices Y_b and multipliers ν with Σ_b⟨Y_b, M_b(x)⟩ + Σ ν_r row_r(x) ≡ c·x₀ and c < 0. With x₀ = 1,
weak duality gives 0 ≤ c < 0. The verifier also proves that every block coefficient map is symmetric.
**Trust surface (stated honestly):** we did not re-derive MNH Thm 22 from first principles in this sprint. Our evidence is:
(a) `solver/check_terwilliger_model.py`: for random projectors with (n,K) ∈ {(2,1),(2,2),(3,1),(3,2),(3,3),(4,1),(4,3)}, the full
(unsymmetrised) G1–G4 matrices have min eigenvalue ≥ −8e-15 and row-sum error ≤ 5.3e-15; (b) the previous session checked
numerically that the (a,k) block eigenvalues match the full matrices; (c) the SDP is **not** refuted at six existing codes
(§4); (d) exact identities Σ_v γ(v) = |W_i||W_j| and Σ size² = dim A_{4,n} (n ≤ 10) are checked in the verifier.

**2.6 Qutrit SDP: not attempted, deliberately.** The qutrit local Clifford group acts on the 8 non-identity
Heisenberg–Weyl letters as a proper subgroup of S₈ (it preserves the symplectic structure of F₃²). So symmetrising over
the H(n,9) Terwilliger algebra (full S₈ ≀ S_n) is **not** justified. A qutrit extension would need a separate proof of the symmetries it uses.
Regime C is therefore LP-only.

## 3. Master table (generated from `certificates/`; every row verified exactly)

| # | regime | refuted code | method | ⇒ K_max | comparison lower | comparison upper | LP-feasible witness | tag |
|---|---|---|---|---|---|---|---|---|
| 1 | A | ((4,1,3))_2 | LP Farkas (KL0, KL1, PU1, PU2, SH0) | no pure state | none (K_max(4,3)_2 = 0) | LP+shadow (Rains 1999); MNH Example 11 | — | **N0** |
| 2 | A | ((5,3,3))_2 | LP Farkas (KL0, KL2) | ≤ 2 | 2: [[5,1,3]] | 2 (LP; Laflamme et al./Rains) | — | **N0** |
| 3 | A | ((6,3,3))_2 | LP Farkas (KL0, KL1, KL2) | ≤ 2 | 2: [[6,1,3]] | 2 (Rigby-Olivier-Jarvis, PRA 100, 062303 (2019) [arXiv:1907.04537], Table III, verbatim row n=6) | — | **N0** |
| 4 | A | ((7,4,3))_2 | LP Farkas (KL0, KL1, KL2, SH0, SH1) | ≤ 3 | 2: Steane [[7,1,3]] | 3 (Rigby-Olivier-Jarvis, PRA 100, 062303 (2019) [arXiv:1907.04537], Table III, verbatim row n=7: "2-3") | — | **N0** |
| 5 | A | ((8,9,3))_2 | Terwilliger SDP dual (G1, 25 blocks) | ≤ 8 | 8: [[8,3,3]] | 8 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1) | A = (1, 0, 0, 0, 0, 0, 196/9, 16/3, 1/3) | **N0** |
| 6 | A | ((8,10,3))_2 | LP Farkas (KL0, KL1, KL2) | ≤ 9 | 8: [[8,3,3]] | 9 (LP), 8 (MNH SDP) | — | **N0** |
| 7 | A | ((9,14,3))_2 | LP Farkas (KL0, KL1, KL2, SH0) | ≤ 13 | 12: Yu-Chen-Lai-Oh ((9,12,3)) | 13 (LP) | — | **N0** |
| 8 | A | ((10,25,3))_2 | LP Farkas (KL0, KL1, KL2, SH1) | ≤ 24 | 24: Yu-Chen-Oh ((10,24,3)) | 24 (Rigby-Olivier-Jarvis, PRA 100, 062303 (2019) [arXiv:1907.04537], Table III, verbatim row n=10) | — | **N0** |
| 9 | A | ((11,54,3))_2 | LP Farkas (KL0, KL1, KL2) | ≤ 53 | 32 | 42 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1), LP 53 | — | **N0** |
| 10 | B | ((6,2,4))_2 | LP Farkas (KL0, KL1, KL2, KL3) | ≤ 1 | 1: hexacode state [[6,0,4]] | 1 (LP) | — | **N0** |
| 11 | B | ((7,1,4))_2 | Terwilliger SDP dual (G1, 20 blocks) | no pure state | none | no ((7,1,4))_2: Huber-Guhne-Siewert PRL 118, 200502 (2017); MNH Sec. 9.1 + App. B certificate | A = (1, 0, 0, 0, 35, 42, 28, 22) | **N0** |
| 12 | B | ((7,2,4))_2 | LP Farkas (KL0, KL1, KL2, KL3) | ≤ 1 | none | LP | — | **N0** |
| 13 | B | ((10,5,4))_2 | Terwilliger SDP dual (G1, 36 blocks) | ≤ 4 | 4: [[10,2,4]] | 4 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1) | A = (1, 0, 0, 0, 0, 0, 54, 48, 63, 16, 114/5) | **N0** |
| 14 | B | ((10,6,4))_2 | LP Farkas (KL0, KL1, KL2, KL3, SH0, SH1) | ≤ 5 | 4: [[10,2,4]] | 5 (LP) / 4 (MNH) | — | **N0** |
| 15 | B | ((11,8,4))_2 | LP Farkas (KL0, KL1, KL2, KL3, SH0, SH1, SH2) | ≤ 7 | 4: [[11,2,4]] | 7 (Rigby-Olivier-Jarvis, PRA 100, 062303 (2019) [arXiv:1907.04537], Table III, verbatim row n=11: "4-7") | — | **N0** |
| 16 | B | ((12,3,5))_2 | LP Farkas (KL0, KL1, KL2, KL3, KL4, SH0, SH1, SH2) | ≤ 2 | 2: [[12,1,5]] (codetables.de) | 2 (LP) | — | **N0** |
| 17 | C | ((3,4,2))_3 | LP Farkas (KL0, KL1) | ≤ 3 | 3: [[3,1,2]]_3 | 3 (quantum Singleton, Rains 1999 nonbinary) | — | **N0** |
| 18 | C | ((5,28,2))_3 | LP Farkas (KL0, KL1) | ≤ 27 | 27: [[5,3,2]]_3 | 27 (quantum Singleton) | — | **N0** |
| 19 | C | ((4,2,3))_3 | LP Farkas (KL0, KL1, KL2) | ≤ 1 | 1: AME(4,3) [[4,0,3]]_3 | 1 (Singleton) | — | **N0** |
| 20 | C | ((5,4,3))_3 | LP Farkas (KL0, KL1, KL2) | ≤ 3 | 3: [[5,1,3]]_3 | 3 (Singleton) | — | **N0** |
| 21 | C | ((6,10,3))_3 | LP Farkas (KL0, KL1, KL2) | ≤ 9 | 9: [[6,2,3]]_3 | 9 (Singleton; Huber-Grassl 2020 Table 2 lists [[6,2,3]]_3) | — | **N0** |
| 22 | C | ((7,2,4))_3 | LP Farkas (KL0, KL1, KL2, KL3, SH0) | ≤ 1 | 1 not established here | <=1 by LP+shadow (Singleton gives 3) | — | **N0** |
| 23 | C | ((9,16,4))_3 | LP Farkas (KL0, KL1, KL2, KL3, SH0) | ≤ 15 | not established here | <=15 by LP+shadow (Singleton gives 27) | — | **N0** |


Terms: "LP" means Shor–Laflamme + MacWilliams + Knill–Laflamme + Rains shadow, as in §2.4. "LP-feasible witness" is an exact
rational A satisfying every LP row at the *same* (n,K,d) and is verified by the verifier. It proves that LP+shadow **cannot**
reproduce that SDP refutation. The 19 LP exclusions with K > 1 have LP-feasible neighbors at K − 1
(independently checked). A failed mutation alone cannot establish this. The K = 1
exclusion has no positive lower neighbor.

**Regime summary**
* **A (q=2, d=3):** LP values 2, 2, 3, 9, 13, 24, 53 for n = 5…11, matching Rigby Table III wherever it was read verbatim.
  This scan improved only n = 8 (9 → 8, MNH). It did not improve n = 7 (3), 9 (13), 11 (53) or 12 (89).
* **B (q=2, d=4,5):** LP values 1, 1, 1, 1, 5, 7, 20, 40 for n = 6…13 (d = 4). The original scan improved only ((7,1,4)) (pure state) and
  n = 10 (5 → 4, MNH and Anglès Munné–Huber, matching [[10,2,4]]). The scan produced no certificate at
  ((11,7,4)), ((12,20,4)), ((13,40,4)) (inconclusive: c* = −1.6e-6 with t < 0 and exact c > 0), ((13,3,5)) or ((14,10,5)).
* **C (q=3):** d = 2: LP = quantum Singleton 3^{n−2} for n = 2…10, so there is **no odd-length gap for qutrits**, unlike Rains' binary
  odd-n bound; explicit [[3,1,2]]₃ and [[5,3,2]]₃ controls attain it. d = 3: LP = Singleton for n = 4…10. d = 4: LP gives
  K ≤ 1 at n = 7 and K ≤ 15 at n = 9, strictly below Singleton (3 and 27). Both are tagged `N0` by default (literature not verified verbatim).

## 4. Positive controls (nothing known to exist is ever refuted)

*Exact (in the verifier):* ten explicit stabilizer codes, rebuilt from generators by brute force over q^{2n} Paulis:
[[5,1,3]], [[6,1,3]] (**degenerate**, A₂ = 1), [[7,1,3]], [[8,3,3]] (Gottesman), [[6,0,4]], [[3,1,2]]₃, [[4,2,2]]₃,
[[4,0,3]]₃ (AME(4,3)), [[5,1,3]]₃, [[5,3,2]]₃. For each one the verifier checks commutation and rank, the group orders, exact
MacWilliams equality between the *independently counted* A (#S_j) and B (#N(S)_j), the code distance, and feasibility of every LP
row. It also checks that no certificate refutes a (q,n,d) at K ≤ a control's K.
*Numerical (original run, log absent from snapshot).*  the Terwilliger SDP is **not** refuted at ((5,2,3)), ((7,2,3)), ((8,8,3)),
((9,12,3)), ((10,4,4)), ((6,1,4)) (c* ∈ [−8.7e-7, −7.6e-9], margin t < 0 in every case).

## 5. Verification engineering

* `verify_qec_higher_distance.py`: stdlib only (`ast, gzip, hashlib, json, os, sys, fractions, functools, math`). An `ast`
  self-audit confirms 0 `assert`, 0 float literals, 0 `float()` calls. JSON floats are rejected at parse time. Every row,
  Krawtchouk value, shadow value and Terwilliger coefficient α, β, γ is rebuilt from integers; certificates supply only multipliers.
  PSD is checked by exact LDLᵀ with reconstruction `L D Lᵀ = M`; zero pivots are allowed only with a zero column.
  Built-in identity tests: Krawtchouk involution, shadow = polynomial expansion, Terwilliger counts and dimension,
  and LDL unit tests. Runtime is about 1.5 s.
* `mutate_qec_higher_distance.py`: **302 mutants, 302 killed, 0 survivors (100 %).** That is 264 *semantic* mutants
  (the digest is **re-sealed** after mutation, so content or schema checks can reject them: K→K−1 with recomputed combination, d→d−1, q 2→3,
  negated or perturbed multipliers, decimal literals, Y entries perturbed by 2⁻⁷⁰, asymmetry, dropped or duplicated blocks,
  wrong block family or label, a removed or corrupted LP witness, a forged objective …), 23 *manifest* mutants (digest
  binding) and 15 *kernel* mutants. The kernel mutants monkey-patch the verifier's own Krawtchouk, shadow, LDL, γ, α, β,
  canonical-key, KL-row, MacWilliams-normalisation, shadow-row, parser and G1-sign code; each one is detected by a fixed battery.
  An earlier run left one survivor ("LDL accepts everything"), which is why the exact LDL unit tests were added to the verifier itself.
* **3× R4 parity** (`CUDA_VISIBLE_DEVICES=""`, Python 3.14.8):

| script | flags | exit | stderr bytes | stdout sha256 |
|---|---|---|---|---|
| `verify_qec_higher_distance.py` | `-I -B` | 0 | 0 | `3af1697cfb5388cbe01362f34823f1377bbd5bcae9fc63c649081d189407e0ab` |
| `verify_qec_higher_distance.py` | `-I -O -B` | 0 | 0 | `3af1697cfb5388cbe01362f34823f1377bbd5bcae9fc63c649081d189407e0ab` |
| `verify_qec_higher_distance.py` | `-I -B -W error` | 0 | 0 | `3af1697cfb5388cbe01362f34823f1377bbd5bcae9fc63c649081d189407e0ab` |
| `mutate_qec_higher_distance.py` | `-I -B` | 0 | 0 | `e1552b480c2ab14bab8fcb16a3ba205ab46ba3897c37da31f3d7204ba056e263` |
| `mutate_qec_higher_distance.py` | `-I -O -B` | 0 | 0 | `e1552b480c2ab14bab8fcb16a3ba205ab46ba3897c37da31f3d7204ba056e263` |
| `mutate_qec_higher_distance.py` | `-I -B -W error` | 0 | 0 | `e1552b480c2ab14bab8fcb16a3ba205ab46ba3897c37da31f3d7204ba056e263` |

  Verifier portfolio digest: `84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6`. The manifest covers the remaining files in `SHA256SUMS` (`LC_ALL=C` sorted; `sha256sum -c SHA256SUMS` passes for all entries).
  An earlier `-W error` run emitted a `ResourceWarning` (an unclosed self-audit file handle); it was fixed before the final runs.

## 6. Novelty accounting

The audited classification is N0 = 23, N1 = 0, N2 = 0. These are replication
and implementation results. MNH Observation 25 was numerical, but the 2026 follow-up
gives exact algebraic certificates for all three SDP cases. This release uses rational
G1 matrices and exact LP witnesses. No priority is claimed for this representation.
Huber–Grassl Table 2 covers ternary QMDS families. It does not establish the two
general ternary d = 4 thresholds verbatim. Their tags follow the conservative default.

## 7. What the original sprint omitted (versus the original brief)

* `independent_qec_recheck.py` (a zero-shared-code re-verifier), `check_boundaries.py` and a separate `THEORY_DERIVATION.md`
  were **not** produced in this resumed sprint. The theory is in §2, and boundary attacks are covered by the mutation suite.
* `verify_inequalities_explicit.py` was not written as such. Explicit-projector checks are in `solver/check_conventions.py`
  and `solver/check_terwilliger_model.py` (float), with exact checks via the ten stabilizer controls in the verifier.
  Exact checks on random or non-additive projectors (e.g. ((5,6,2))₂) were not done.
* No exact stabilizer-Γ̃ SDP control (`gtilde.py` bug, §1).
* No qutrit SDP (§2.6). Count of 14–24 certificates: met (23).

## 8. Reproduction

```
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_qec_higher_distance.py      # 23/23 certificates, 10/10 controls
python3 -I -B mutate_qec_higher_distance.py      # 302/302 killed (~40 s)
sha256sum -c SHA256SUMS
# solver side (floats allowed; venv ~/.venvs/qec-sdp: numpy, scipy, cvxpy+Clarabel, python-flint)
solver/gen_lp.py farkas|point q n K d   solver/sdpexact.py n K d   solver/build_certs.py   solver/scan2.py n,K,d ...
```
