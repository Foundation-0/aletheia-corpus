# Blinded Adversarial Audit — `qec_terwilliger_grassl_blinded_r1`

**Auditor date:** 2026-12-30 · **Snapshot:** `~/.cache/aletheia-snaps/qec_terwilliger_grassl_blinded_r1` (read-only, never modified)
**Manifest PIN:** `5b3139324e790628b3536dd2cea699c13dea75a7af873dbc1e4386f807661b79`
**Blinding:** evaluated solely on the snapshot contents and public literature. Two pre-existing files in the working directory (`BRIEF_OPUS56_QEC_TERWILLIGER_AUDIT.md`, `opus56_qec_terwilliger_audit.log`) were **not opened**.

## Verdict: **PASS_WITH_FIXES**

* **Mathematics: sound.** No counterexample, unsound reduction or invalid constraint row was found. An auditor-written checker that shares no code with the snapshot (int/Fraction only) re-derived every constraint family from first principles and accepts **350/350** records and **1,166/1,166** PSD blocks, matching every stored margin exactly. Every reduction was also checked numerically, exactly, on genuine codes: degenerate stabilizer codes, and non-stabilizer K=1, 3 and 5 codes.
* **Verifiers: no bypass on the release path.** Of 68 probes:
  - 21/21 file-boundary tampering probes are rejected by both checkers.
  - 6 changes to documented-unpinned ancillaries are accepted, as the report discloses.
  - Run without `-I`, both checkers execute a planted module.
  - 34/34 math-level tamper probes (pin bypassed) are rejected by both checkers; 4 positive controls are accepted.
  - The primary accepts 2 direct-API type-confusion inputs (float/bool), which files cannot reach.

  These defence-in-depth weaknesses are fixed by `candidate_hardening.patch`, which was tested against everything.
* **One release blocker (documentation only, B1):** the prior-art ledger omits the direct method precedent for the 28 AME swap exclusions. The N0 tags stay correct.

| Blocker | Location | Fix |
|---|---|---|
| **B1** Prior-art omission. The "two copies for general AME" test (products of `I ± F_i`, expectation `Σ_U (−1)^{|U∩T|} tr ρ_U²`) is exactly the *generalized shadow inequality*. Huber, Eltschka, Siewert, Gühne, *Bounds on AME states from shadow inequalities, and the quantum MacWilliams identity*, J. Phys. A 51, 175301 (2018), arXiv:1708.06298, used it to bound AME existence for D>2. It is not cited. The ledger line "The two-copy tests below use only Schmidt purity and swap positivity" (PRIOR_ART, Huber–Grassl bullet) and REPORT §"Two copies for general AME" present the test without attribution. | `PRIOR_ART_QEC_TERWILLIGER.md` Huber–Grassl bullet; `REPORT.md` lines 279–285 | Cite HESG 2018 as the method precedent for all `ame2/ame3/ame4` records. Recommended background: Rains, *Polynomial invariants of quantum codes*, IEEE Trans. IT 46 (2000) (origin of the generalized shadow inequalities), and Scott, PRA 69, 052330 (2004) (qubit AME non-existence). State that individual (n,D) exclusions may already appear in HESG 2018. No certificate, manifest or PIN change is needed; regenerate `SHA256SUMS` only. |

The non-blockers N1–N8 are listed in §6.

---

## 1. Phase 1 — integrity, reproducibility, zero-float hygiene

### 1.1 Checksums
`sha256sum -c SHA256SUMS` in the snapshot gave **360/360 OK**. The snapshot holds 361 files (360 listed plus `SHA256SUMS`). After all audit runs, still 361 files, none newer than `SHA256SUMS`, and the directory mode is `dr-xr-xr-x`. **No writes were attempted into the snapshot.**

### 1.2 R4 matrix, run directly inside the read-only snapshot
Environment: `CUDA_VISIBLE_DEVICES="" WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

| Script | `-I -B` | `-I -O -B` | `-I -B -W error` | stderr | stdout SHA-256 (identical across modes) |
|---|---|---|---|---|---|
| `verify_qec_terwilliger.py -` | exit 0 | exit 0 | exit 0 | 0 B | `686f43f8e6978e253c64f7e8a1c1b5ca7c33fc1815cfba7a7c93f15a69aaa9af` |
| `independent_recheck.py -` | exit 0 | exit 0 | exit 0 | 0 B | `95ddbc342afd4196860225b0412e7b82ad462d28895ee55f2da6c011055d37e2` |
| `mutate_qec_terwilliger.py` | exit 0 | exit 0 | exit 0 | 0 B | `12afbde3b030c3ec28b2979b3e0cbffd10c2acdbf8113761981d017db75446ea` |
| `run_r4.py -` | exit 0 | exit 0 | exit 0 | 0 B | `42fff21a17b09863456dced79fc910b4148559748eb677a662688baf3039b529` |

Outputs: primary and independent both `{"blocks":1166,...,"proofs":350,"status":"PASS"}`. Mutation harness: 605 cases, 1210 verdicts, 605 killed, 0 survivors, 0 crashed. **The `run_r4.py` stdout is byte-identical to the shipped `R4.json`** (`passes: 9`). 12/12 runs exit 0 with zero stderr.

### 1.3 Source hygiene (auditor's own AST scan, `audit_scripts/ast_audit.py`)

| File | float/complex literals | numeric `/` | `assert` | non-stdlib imports | write calls |
|---|---|---|---|---|---|
| `verify_qec_terwilliger.py` | 0 | 0 | 0 | none | `write_bytes` only when an explicit report path ≠ `-` is given |
| `independent_recheck.py` | 0 | 0 | 0 | none | same |

* Every `**` exponent in both checkers is provably nonnegative (e.g. `D ** (n//2 − min(i+j, n−i−j))`, `D ** abs(...)`), so no implicit float arises.
* `math.isqrt` and `Fraction` are used for the envelope.
* **No shared helper modules.** The primary imports {collections, fractions, functools, hashlib, json, math, pathlib, sys}; the independent imports {collections, fractions, functools, hashlib, itertools, json, math, pathlib, sys}. Neither imports the other. Only the mutation harness imports both, by design.
* The generator uses NumPy/SciPy/Clarabel and floats. It sits outside the trust boundary and no checker imports it.

---

## 2. Phase 2 — mathematical soundness (independent derivation)

The auditor's checker `audit_scripts/auditor_recheck.py` was written from scratch: its own Krawtchouk polynomials, Rains rows, moment orbits, block polynomials, Fourier/split coefficients (computed from a *different* generating function than either snapshot checker), Fraction LDLᵀ, box enumeration with its own Gauss–Jordan inverse, its own conditional LP, and its own statement of the packing lemma. It reuses only the certificates' row *labels*, to read multipliers. Run log: `auditor_recheck_full.log` (586 s).

### 2.1 Totals

| Family | Records | Auditor result | Method |
|---|---:|---|---|
| Stabilizer witnesses | 85 | **85/85** | own span enumeration, commutation, GF(2) rank, MacWilliams distance; **plus MacWilliams-free distance for all 85**: exhaustive low-weight syndrome search (78) or meet-in-the-middle (7, n=18–25); every matrix equals `grassl.json` |
| Two-point LP duals (general) | 76 | **76/76** | own Farkas check; `below` point at K−1 feasible |
| Two-point feasibility points | 68 | **68/68** | exact primal check of every row |
| CSS family exclusions | 68 | **68/68** | own binary MacWilliams rows, all r = 0..⌊(n−k)/2⌋ |
| AME swap tests | 28 | **28/28** | own subset sum; all values strictly negative |
| SDP / split duals | 15 | **15/15** | own residual + Fraction LDLᵀ on **1,166/1,166** blocks; margins identical |
| Impure LP duals | 6 | **6/6** | own Farkas check with `I` row present and positive |
| Integer boxes | 4 | **4/4** | own enumeration + own refutations |
| **All** | **350** | **350/350** | 0 failures |

Purity classification of the witnesses: 61 pure, 24 impure (minS < d), e.g. `[[6,1,3]]` has A₁=1 and `[[20,1,7]]`/`[[21,1,7]]` have minS=1. All agree with the file `minS`.

### 2.2 Rains enumerators, normalization and every LP row (first principles)
* With ρ=P/K and g_u = tr(ρE_u): A_i = Σ_{|u|=i} g_u² gives Σ A = 2ⁿ/K and A₀=1.
* B_j = K⁻¹ Σ_{|w|=j} tr(PE_wPE_w) = (K/2ⁿ) Σ_i P_j(i) A_i with P_j(i) = [zʲ](1+3z)^{n−i}(1−z)^i. Checked: Σ_j B_j = 2ⁿK = (K/2ⁿ)·4ⁿ·A₀.
* Row `D_j` = 2ⁿ(B_j − A_j): ≥ 0 always; = 0 for j<d by Knill–Laflamme; = 0 for all j when K=1.
* Row `H_j` = Σ(−1)^i P_j(i)A_i ≥ 0 (Rains shadow).
* **Purity rows `P_j`** (A_j=0, 0<j<d) appear **only** when K=1 (the release's explicit definition of a distance-d *state*; statements read "no pure state … uniform through d−1 sites") or mode = `pure` (scope `pure_stabilizer`). Confirmed in both checkers, in mine, and by probes: relabelling `p06`/`p17` as `stabilizer/all` is rejected (and a real impure `[[6,1,3]]` exists).
* **Impure row `I`**: Σ_{1≤j<d} A_j ≥ 1 for integer stabilizer counts. It appears only in mode `impure`, and statements say "exclude impure".
* **General-quantum and `stabilizer/all` exclusions never assume purity**, so degenerate codes are covered. Validated on the genuinely degenerate `[[6,1,3]]` (§2.6).
* **Dimension monotonicity.** "dimension ≤ K−1" uses the fact that a K-dim subspace of a larger code inherits the KL conditions (K>1 only), which is correct. Additive monotonicity in k (REPORT l.19): adjoining a logical L to S gives N'∖S' ⊆ N∖S, so distance ≥ d is preserved *for positive k*. The report correctly restricts to positive k, because the k=0 notion would fail for impure codes.

### 2.3 Real projector moment, symmetry, compressions, split equations
* **PSD.** G_uv = g_u g_v Re tr(ρE_uE_v) is a real Gram form: Σ t_u t_v G_uv = tr(ρX²) with X = Σ t_u g_u E_u Hermitian.
* **Triple symmetry.** For commuting u,v, E_uE_v = εE_{u+v} with ε=±1, so G_{uv} = εg_ug_vg_{u+v} = G_{u,u+v} = G_{v,u+v}. Hence the orbit average depends only on sorted(a,b,c) and h, and is zero for odd h. The auditor also **verified the equality of all permuted-orbit averages numerically, exactly, on real codes**.
* **Averaging.** Simultaneous permutation of the index set preserves PSD, so the orbit-averaged matrix is PSD, and all linear rows are invariant sums. Orbit size m = multinomial·3^{a+b+c}·6^h was re-derived.
* **R rows.** K Σ_v G_uv = 2ⁿg_u² follows from Σ_v g_vE_v = 2ⁿρ and tr(ρ²E_u) = g_u/K.
* **Compressions.** Per-site monomial matrix M = [[1,Y,Y,Y],[X,Z,W,W],…]:
  - contrast vector → Z−W;
  - antisymmetric pair on {e₀, e₊} → det [[1,√3Y],[√3X,Z+2W]] = Z+2W−3XY;
  - free site → 1+3X+3Y+3Z+6W.

  So block (r,s) is the Gram matrix of explicit tensor vectors, which is PSD with no completeness claim needed. **Checked independently by explicit vector construction for n=2,3,4: 120/120 block entries equal the polynomial coefficients** (`real_code_validation.log`). X↔Y symmetry of the polynomial justifies the "upper-triangle ×2" pairing in the primary.
* **Split (F) rows.** For |w|<d, K Σ_v (−1)^{[w,v]} G_uv = 2ⁿ G_uw (uses PE_wP = g_wP). The auditor re-derived the signed w-count per site: (1+s+2z) for u-only, (1+s−2z) for equal, (1−s) for distinct, (1+3τ)/(1−τ) outside. This reproduces 2^y P²_y(c;a+c)·P²_x(h;i−y)·P⁴_t(b;n−i). Odd y is valid but unused; injecting odd-y or undetected (x+y+t ≥ d) rows is rejected by both checkers.
* **Margin / envelope.** |x_o| ≤ min(1, 2ⁿ/(K√(V_iV_j))) by |g| ≤ 1, uniform marginals on shells (transitivity), Cauchy–Schwarz and A_i ≤ 2ⁿ/K. ⌊√·⌋ only enlarges the bound. Negative coefficients are skipped only for provably nonnegative variables (stabilizer orbits, where G = 1_S(u)1_S(v); or diagonal orbits A_c/V_c). Valid.

**SDP records (auditor recomputation; margins equal the file `margin` exactly):**

| Record | PSD blocks | Row families used (count of nonzero multipliers) | margin (scaled, >0) |
|---|---:|---|---:|
| `q11_43_3_sdp_all` | 42 | D 12, H 12, R 11 | 4.076e+47 |
| `q13_1_6_sdp_all` | 56 | D 14, H 14, P 5, R 8 | 2.954e+49 |
| `q14_10_5_sdp_all` | 64 | D 15, H 15, R 14 | 1.474e+47 |
| `q14_296_3_split_all` | 64 | D 15, **F 78**, H 15, R 14 | 1.210e+44 |
| `q15_139_4_sdp_all` | 72 | D 16, H 16, R 15 | 3.319e+44 |
| `q16_1171_3_sdp_all` | 81 | D 17, H 17, R 16 | 1.842e+45 |
| `q17_60_5_sdp_all` | 90 | D 18, H 18, R 17 | 3.548e+47 |
| `q18_922_4_split_all` | 100 | D 19, **F 197**, H 19, R 18 | 1.720e+50 |
| `q19_250_5_split_all` | 110 | D 20, **F 352**, H 20, R 19 | 2.357e+48 |
| `q19_1_8_sdp_all` | 110 | D 20, H 20, P 7, R 12 | 7.940e+42 |
| `s16_256_4_sdp_all` | 81 | D 17, H 17, R 16 | 1.000e+45 |
| `s17_64_5_sdp_all` | 90 | D 18, H 18, R 17 | 2.032e+50 |
| `p17_64_5_sdp_pure` | 90 | D 18, H 18, **P 4**, R 13 | 1.000e+45 |
| `s18_4096_3_sdp_all` | 100 | D 19, H 19, R 18 | 5.283e+47 |
| `p06_2_3_sdp_pure` | 16 | D 7, H 7, **P 2**, R 4 | 1.000e+45 |
| **Total** | **1,166** | P rows only in K=1 or `pure` records ✔ | all strictly positive |

Each record's `point` (feasible at the excluded rank for the scalar test with the same mode) was verified exactly, so the claimed "moment improves on two points" separations hold.

### 2.4 Integer enumerations, shadow collisions, conditional refutations

| Record | Auditor tuples | Survivors (auditor = file) | Refutation (auditor) |
|---|---:|---:|---|
| `s14_8_5_box_all` `[[14,3,5]]` | 9,072 | **47** | 2 weight-two branch, 8 two weight-1 shadow words, 21 weight-1 translation, 16 label capacity |
| `s15_128_4_box_all` `[[15,7,4]]` | 1,890 | 0 | — |
| `s16_32_5_box_impure` `[[16,5,5]]` impure | 82,944 | **3** (all A₄>0) | auditor's own conditional LP accepts all 3 file Farkas duals |
| `s19_8192_3_box_all` `[[19,13,3]]` | 8 | 1 (A₁=A₂=0, **T₁=3** as stated) | two weight-1 shadow words differ by an N-word of weight ≤ 2 |

* **Box completeness.** The Farkas caps are valid under the general Rains LP. The square system {A₀=1, D_j=0 (j<d), selected a_i/t_i} is nonsingular; the auditor inverted it independently. So every integer spectrum is enumerated. The filters are integrality of B_j = (K/2ⁿ)Σ… and T_j = H_j/2^{n−k}, B_j ≥ A_j, T_j ≥ 0, and the `I` row for impure.
* **Shadow-packing lemma for `[[14,3,5]]`, re-proved by the auditor.** S is closed under translation, and T = y+N is a coset. Translation by S preserves parity in T, since wt(x+s) ≡ wt(x)+wt(s)+[x,s] and [x,s] ≡ wt(s).
  - **A₂>0 branch.** A₂ = A₄ = 1 and A₆ = 0. Then s₂+s₄ is an even-weight element of S with weight in {2,4,6}, a contradiction.
  - **A₂ = 0 branch (min wt S ≥ 4):**
    - T₁ ≤ 1, since two such words differ by an N-word of weight ≤ 2.
    - If T₁ = 1 then T₃ ≤ A₄, via the injection t ↦ e+t into S₄.
    - Weight-3 words avoid the support of any weight-2 shadow word (parity).
    - Two weight-3 words sharing a (site,label) pair differ by exactly one weight-4 s ∈ S, which induces a pair-partition of supp(s). The same partition cannot recur, so there are ≤ 3 partitions per s, and ≤ 1 when A₄ = 1: two distinct partitions yield a second weight-4 stabilizer avoiding a shared site.
    - Hence 3T₃ ≤ 3n′ + (A₄ if A₄ ≤ 1 else 3A₄).

  All steps are valid, and degenerate (A₂>0) codes are handled. The independent checker applies label capacity only when T₁ = 0, which is stricter and still sound.
* **Conditional LP for `[[16,5,5]]`, re-derived.** Fix u ∈ S with |u| = 4.
  - The unordered pairs {v,u+v} partition S. The origin pair is the homogeneous coordinate.
  - Type filter: a pair type needs the multiset {wt v, wt(u+v), wt u} ≤ A.
  - N rows: for output types of weight <d, (1/M)Σ_s χ = #S in the type.
  - S rows: the signed shadow count is ≥ 0, and = 0 on empty shadow shells.
  - The auditor computed both pair members' characters exactly for all y, with no parity shortcut.
* **`[[17,3,6]]` impure** (and the 5 other impurity records): a plain Farkas combination including the `I` row, valid for impure codes only, as stated.

### 2.5 Swap / AME and CSS
* Swap: ∏(I±F_i) is PSD, tr(F_U ρ^{⊗2}) = tr ρ_U², and for AME this equals D^{−min(|U|,n−|U|)}. Auditor values (scaled by D^{⌊n/2⌋}): e.g. AME(13,2) t=12 → −36, AME(18,3) t=16 → −1520, AME(16,4) t=16 → −6714, AME(25,4) t=24 → −11688. All 28 are negative and equal the file. A probe claiming AME(6,2), which exists, is rejected.
* CSS: for C₁ (dim r) ⊆ C₂^⊥ and C₂ (dim n−k−r) ⊆ C₁^⊥, distance d = min(d_X, d_Z) gives A^{C₁⊥}_j = A^{C₂}_j for j<d (degenerate CSS allowed) and ≥ otherwise. The normalization row forces |C_i| = 2^{r_i}, and r ≤ ⌊(n−k)/2⌋ suffices by X↔Z symmetry. Sound. Scope is CSS only, as stated.

### 2.6 Reductions validated on genuine codes (exact; `real_code_validation.log`)
The auditor built each projector from state vectors and computed g_u, G_uv and the orbit averages. It then checked orbit symmetry, every LP row, every R row, every F row of both y-parities, all compressed blocks (PSD), and the envelope.

| Code | n | K | d | negative orbit averages | F rows | PSD blocks | Result |
|---|---:|---:|---:|---:|---:|---:|---|
| `[[5,1,3]]` | 5 | 2 | 3 | 0 | 37 | 12 | ✔ |
| non-stabilizer state 3a+4b in `[[5,1,3]]` | 5 | 1 | 3 | 0 | 37 | 12 | ✔ |
| **degenerate `[[6,1,3]]`** (A₁=1), as a general code | 6 | 2 | 3 | 0 | 46 | 16 | ✔ |
| non-stabilizer state in `[[6,1,3]]` | 6 | 1 | 1 | 0 | 0 | 16 | ✔ |
| generic rational K=3 subspace of `[[6,4,2]]` | 6 | 3 | 2 | 0 | 17 | 16 | ✔ |
| generic rational K=5 subspace of `[[6,4,2]]` | 6 | 5 | 2 | **1** | 17 | 16 | ✔ |
| report's signed control (4 qubits) | 4 | 3 | 2 | **1** | 11 | 9 | ✔; x₍₀,₀,₀,₂₎ = **−1/486** exactly as stated |

So the general-quantum moment correctly **does not** assume nonnegativity: genuine codes have negative orbit averages, and all rows still hold.

### 2.7 Table bookkeeping (recomputed from `grassl.json`)
* 77 attained lower endpoints (n ≤ 25, d=3..7), of which **45 sharp and 32 gapped**, all with witnesses, plus 8 extra states giving 85.
* **68** open (n,k,d) tuples, **35** of them at n=8–22. Each has exactly one point record and one CSS record, and no extras.
* Headline cells match the snapshot: (14,3)→[4,5], (16,5)→[4,5], (17,5)/(17,6)→[4,5], (17,3)→[5,6], (6,1)→[3,3].

The snapshot was not compared against the live codetables.de site; the report correctly says it cannot authenticate the external server.

---

## 3. Phase 3 — adversarial tampering and bypass audit
Harness: `audit_scripts/adversarial_probes.py`, run on fresh writable scratch copies per probe. Logs: `adversarial_probes.log` (shipped verifiers) and `adversarial_probes_candidate.log` (patched).

| Class | Probes | Shipped primary / independent | Notes |
|---|---:|---|---|
| File boundary: non-canonical JSON, duplicate key, 200k-deep nesting, float literal, 5000-digit int, extra / hidden / missing / swapped certs, manifest statement & novelty edits, cert novelty edit, symlinked cert, cert as directory, cert as FIFO, symlinked `certificates/`, symlinked manifest, 9 MB cert, `grassl.json` edit, CRLF and reordered `SHA256SUMS` | 21 | **21/21 rejected by both** | no crash, no hang |
| Documented unpinned ancillaries: REPORT, PRIOR_ART, R4.json, mutation harness replaced (SHA256SUMS regenerated); unlisted top-level file; planted `json.py` under `-I` | 6 | accepted (expected) | see N4/N5/N6 |
| Planted `json.py`, run **without** `-I` | 1 | **planted code executes** | standard Python behaviour; documented commands use `-I` (N4) |
| Math level, pin bypassed: minimally negative PSD pivot (exact Schur threshold − 1), asymmetric / omitted / extra block, margin+1, negative shadow multiplier, unknown row, stabilizer→general, pure→all (×2 incl. `[[6,1,3]]`), impure→all (×2), CSS→stabilizer, missing CSS rank, LP K lowered, point→exclusion, non-commuting / rank-deficient / wrong-minS / missing-generator witness, distance raised / lowered, `[[9,3,3]]` claimed d=4, AME sector change, claim AME(6,2), box candidate dropped / cap lowered / inverse corrupted, conditional dual corrupted, F multiplier perturbed, odd-y and undetected F rows injected, string multiplier | 34 | **34/34 rejected by both** | |
| Positive controls (direct API) | 4 | accepted by both | |
| Direct API type confusion: float LP multiplier, bool in primal vector | 2 | **primary accepts**, independent rejects | unreachable via files (`decode` rejects floats/bools), but a float-rounding false Farkas is possible at the API (N1) |
| Overclaimed statement text carried consistently in cert and meta (pin bypassed) | 1 | primary rejects; **independent accepts** | statement binding rests on PIN + primary (N3) |

**No release-path bypass exists.** Every certificate byte is pinned through `manifest.json`, whose digest is embedded in both checkers, and the certificate directory inventory is exact.

### 3.1 `candidate_hardening.patch` (169 lines, both checkers)
1. **Isolation guard** before any shadowable import: `if __name__ == "__main__" and not sys.flags.isolated: REJECT`.
2. **Strict `type(v) is int`** at math entry points. Primary: PSD entries, SDP multipliers and margin, Farkas multipliers, primal vectors, box integers, swap fields. Independent: SDP multipliers and margin, box caps and denominator, swap fields.
3. **Independent statement/id regeneration** (`claim_text`, written independently of the primary's `describe`), with parameter-range checks.

Test results for the patched release (snapshot + patched checkers + regenerated `SHA256SUMS`; manifest and PIN unchanged):

| Test | Result |
|---|---|
| R4 hygiene (AST) | 0 floats, 0 numeric `/`, 0 asserts, stdlib only |
| verifier stdout, 3 modes each | **byte-identical** to shipped digests `686f43f8…`, `95ddbc34…` |
| mutation harness, 3 modes | 605/605 killed, digest `12afbde3…` identical |
| `run_r4.py -` | exit 0, `passes: 9`, **receipt identical to shipped `R4.json`** |
| auditor probes (68) | all behave as intended. API float/bool now rejected by both; overclaimed statement rejected by both; non-isolated run now prints `REJECT` instead of executing planted code. The single "unexpected" line in the log is that planted case, whose expectation label described the unpatched behaviour. |

The patch is **optional defence in depth**. It is not required for the soundness of the shipped release.

---

## 4. Phase 4 — Law-4 novelty and prior-art audit
* **N0 tagging is correct for all 350 records.** The text consistently disclaims priority: "Both have prior proofs. No research priority … is claimed"; "We claim no priority for these tools or the purity restrictions"; "no N1 or N2 promotion". The only Grassl-table improvements, `[[14,3,5]]` and `[[17,6,5]]`, are attributed to Lai (2026) and, for length 17, to Anglès Munné–Huber (2026). **No overreach beyond N0 found.** The phrasing "Two unrestricted stabilizer bounds improve the retrieved Grassl table" is accurate as a statement about the retrieved page and is immediately qualified.
* **Citations checked against arXiv abstract pages (fetched):**

| Citation | Exists, title/authors/date match | Ledger content |
|---|---|---|
| Anglès Munné–Nemec–Huber, arXiv:2408.10323 (v1 19 Aug 2024, v2 10 Sep 2025) | ✔ | ✔ abstract names ((7,1,4)), ((8,9,3)), ((10,5,4)), as the ledger says |
| Anglès Munné–Huber, arXiv:2603.19901 (20 Mar 2026) | ✔ | abstract: rational certificates, "improve upon 18 upper bounds … 6 ≤ n ≤ 19". Specific values (42, 249, 13/19-qubit states) **not in abstract; unverified** (N8) |
| Lai, arXiv:2610.37894 (27 Oct 2026) | ✔ | abstract mentions "nonexistence results for specific code parameters". `[[14,3,5]]`, `[[17,6,5]]` and section numbers **unverified** (N8) |
| Huber–Grassl, arXiv:1907.07733, Quantum 4, 284 | ✔ | ✔ n ≤ D²+d−2 |
| Huber–Gühne–Siewert, arXiv:1608.06228 (PRL 118, 200502) | ✔ | ✔ seven-qubit AME |
| Bierbrauer–Marcugini–Pambianco, arXiv:0908.1348 | ✔ | ✔ `[[13,5,4]]` non-existence |
| Rains 1998/1999; Gijswijt–Schrijver–Tanaka JCTA 113 (2006) 1719–1731 | consistent with auditor knowledge | theorem numbers not re-checked |
| Singh (Zenodo, Aug 2026), Sanchez (alphaXiv, Dec 2026), PR #509 | not verifiable offline | ledger frames them as precedents, no priority claimed |

* **Omission: B1** (see top). The same group's 2018 generalized-shadow AME bounds are the direct precedent for all 28 swap records.

---

## 5. What was not done
* No proof-assistant formalization. All checks are exact computer arithmetic plus hand-verified reductions.
* Full texts of the 2026 papers were not read, only abstracts.
* The Grassl snapshot was not compared against the live website.
* The generator was not re-run (it needs numerical packages and is untrusted by design).

## 6. Non-blockers
* **N1** — Primary math API (`farkas`, `feasible`, `check_moment`, `fracfree`, box) lacks strict int typing; float/bool accepted when called directly. Only `decode()` protects the release. *Patched.*
* **N2** — Independent `inspect_sdp` linear multipliers and margin, `integer_test` caps and denominator, and swap fields are not type-checked; rejection is only incidental. *Patched.*
* **N3** — Independent `verify_one` does not regenerate `statement`/`id` from parameters, so statement semantics are bound only by the PIN and the primary. *Patched.*
* **N4** — Non-isolated invocation (`python3 verify_qec_terwilliger.py`) imports planted modules from the release directory. `mutate_qec_terwilliger.py` also prepends ROOT to `sys.path`. `run_r4.py` is immune because it copies only listed files. *Guard patched in both checkers.*
* **N5** — Unlisted top-level files are ignored. Not patched, because strict inventory would break on `__pycache__` or user report files; a packaging note is recommended.
* **N6** — REPORT.md, PRIOR_ART, R4.json, run_r4.py, the mutation harness and the generator are covered only by the regenerable `SHA256SUMS`, not by the PIN. This is disclosed in REPORT §Verification. Recommend publishing the `SHA256SUMS` digest out of band.
* **N7** — Files are fully read before the 8 MB size check (memory DoS on huge inputs); `stat()` first.
* **N8** — Add page- or table-level quotations for the 2026 precedents. The specific numbers attributed to 2603.19901 and 2610.37894 could not be confirmed from the abstracts.

## 7. Artifacts (this directory)
`audit_scripts/{auditor_recheck.py, real_code_validation.py, mitm_distance.py, adversarial_probes.py, ast_audit.py}` · `auditor_recheck_full.log` · `real_code_validation.log` · `mitm_distance.log` · `adversarial_probes.log` · `adversarial_probes_candidate.log` · `r4_runs/` · `candidate_hardening.patch` · `hardening/{orig,patched,release_patched,r4_patched.json}`.
