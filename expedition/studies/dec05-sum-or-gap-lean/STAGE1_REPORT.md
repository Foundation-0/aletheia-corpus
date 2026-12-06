# Stage-1 Report: `EXP-DEC05-MATH-1` — Clean-Room Pure-`Init` Lean `4.36.0` Certificates for `SumOrGap` (`arXiv:1304.0513` Q1) & `UlasStern18` (`arXiv:1909.10844` Conj. 4.2)

- **Study ID:** `EXP-DEC05-MATH-1` (`EV=42/1`)
- **Date (UTC):** `2026-12-06`
- **Verdict:** **`STAGE1_VERIFIED_CLEANROOM`**
- **Novelty Classification (Law-4):**
  - **Target A (`SumOrGap.lean`):** `N0` clean-room Pure-`Init` Lean `4.36.0` formalization of the disproof of Find et al. (`arXiv:1304.0513`) Question 1, plus **`N1` sharper clean-room 24-rectangle disjoint partition** of `B ⊗ B` achieving `|P| + |Q| = 89 + 65 = 154 < 157` (strictly reducing per-block wire overhead by `3` wires per `N`, enlarging the certified `q = 157` wire gaps by `4x` while strictly implying the `|P|+|Q| = 157` reference bounds).
  - **Target B (`UlasStern18.lean`):** `N0` clean-room Pure-`Init` Lean `4.36.0` formalization of the unconditional `k = 18` refutation of Ulas (`arXiv:1909.10844`) Conjecture 4.2 monotonicity for all `n >= 4` (with sharp threshold at `n = 3`).
- **Execution Regime:** Strict `H4` (0-Claude), `$0.00` spend, CPU-only, peak Python RSS `16.75 MiB` (`< 500 MiB` budget), zero external Lean packages (`lake-manifest.json` empty), zero reads from `license: null` external repositories.

---

## 1. Kernel & Axiom Verification Summary (`KG-1` PASS)

All formal proofs compile cleanly in Pure-`Init` Lean `4.36.0` (`leanprover/lean4:v4.36.0`) with **zero `import`s** in `SumOrGap.lean` and `UlasStern18.lean`, **zero warnings**, **zero `sorry`**, **zero `native_decide`**, **zero `Classical.choice`**, and **zero custom axioms**.

| Module | Lines | Public Theorems | `[]` | `[propext]` | `[propext, Quot.sound]` | `Classical.choice` / `sorryAx` / `ofReduceBool` | `leanchecker --fresh` RC | SHA-256 (prefix) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `SumOrGap.lean` | 4,797 | 204 | 20 | 62 | 122 | 0 / 0 / 0 | `0` | `73d7acb0900a07a6` |
| `UlasStern18.lean` | 1,300 | 127 | 7 | 56 | 64 | 0 / 0 / 0 | `0` | `842baba3ceaf32b8` |
| `VerifyAxioms.lean` | 339 | 331 printed | — | — | — | 0 / 0 / 0 | `0` | `a9bd8ab8f7153f0f` |
| **Total** | **6,436** | **331** | **27** | **118** | **186** | **0 / 0 / 0** | **`3/3 RC=0`** | `axioms.log`: `c3eeee6e2d0d5c23` |

- `lake build` (`10` jobs): `RC=0`, `0` errors, `0` warnings.
- Exhaustive fail-closed coverage gate (`verify_lean_axioms_coverage.py`): confirms `331/331` public theorems (`0` private theorems) have exact 1-to-1 coverage in both `VerifyAxioms.lean` and `axioms.log`, with `0` disallowed axioms and `4/4` R5 controls caught.

---

## 2. Target A (`SumOrGap.lean`): Disproof of Find et al. (`arXiv:1304.0513`) Q1

### Mathematical Architecture (5 Verified Sections)
1. **Kronecker & `SUM`-Rank Foundations:** Exact `Mat`, `kron`, `IsK22Free`, `Rect`, `IsRectPartition`, `HasSumRankLe`, `rectPWeight`, `rectQWeight`, and exact block-diagonal `SUM`-rank additivity `rank_sum_id_kron_upper` / `rank_sum_id_kron_lower` (`rank_SUM(I_N ⊗ B) = N * rank_SUM(B)`).
2. **Watson `5 x 5` Witness & Exact `rank_SUM(B) = 5`:**
   - Top `4 x 5` submatrix `watsonT` is the vertex-edge incidence of `K_4 \ {(2,3)}`, with `det4 watsonTLeft4 = 2` (`watsonT_left4_det`) and `IsK22Free watsonT` (`watsonT_k22_free`).
   - Row 4 is all-ones (`matWeight watsonB = 15`, `matWeight (kron watsonB watsonB) = 225`), satisfying the integer identity `∑_{i<4} B_{i,j} = 2 B_{4,j}` (`watsonB_row_sum_eq_two_row4`).
   - Using universal fraction-free integer Gaussian elimination (`exists_nonzero_right_ker`, `left_ker_trivial_of_right_ker_trivial`), `watsonB_no_4_partition` rules out any `4`-rectangle disjoint partition, certifying `watsonB_rank_sum_ge_5` and `watsonB_rank_sum_le_5`.
3. **Clean-Room 24-Rectangle Disjoint Partition (`|P|+|Q| = 154`):**
   - An original defect-focused WalkSAT search discovered a 24-rectangle disjoint partition `watsonBB_rects24` of `watsonB ⊗ watsonB` with `|P| = 89` (`watsonBB_P_weight`), `|Q| = 65` (`watsonBB_Q_weight`), and `|P| + |Q| = 154` (`watsonBB_PQ_sum`), verified directly by the Lean kernel (`watsonBB_partition24`, `watsonBB_rank_sum_le_24`).
   - Because `154 < 157`, this strictly reduces per-block wire overhead by `3` wires per `N` (crossing over at `q >= 154`; since `154, 155, 156` are non-prime-powers, `q = 157` remains the minimal prime-power crossover for both `154` and `157`).
4. **Universal Projective Plane `PG(2, p)` Construction:**
   - Constructive primality (`NatPrime`, `prime_2`, `prime_3`, `prime_5`, `prime_7`, `prime_157`), Bézout/extended GCD (`extGcdAux_spec`, `prime_dvd_mul_int`, `modInv_mul`), and canonical `PG(2, p)` incidence matrix `pg2Mat p` of size `pg2Size p = p^2 + p + 1`.
   - Proves universally for all primes `p`: `pg2Mat_symm`, `pg2Mat_k22_free` (via Lagrange triple product mod `p`), `pg2Mat_col_weight` (`= p + 1`), `pg2Mat_row_weight` (`= p + 1`), and `pg2Mat_weight` (`= (p + 1) * pg2Size p`). At `p = 157`: `N = 24,807` (`pg2Size_157`) and `|H_157| = 3,919,506` (`pg2Weight_157`).
5. **`SUM`-Circuit Model, Cylinder-Cut Lower Bound, 3-Layer DAG Upper Bound, & Disproofs:**
   - `SumCircuit` (acyclic DAG with exact path count `pathCount`, `ComputesSum`), constructive `cylinder_cut_lower_bound` (`r * matWeight H ≤ C.wires`), constructive `threeLayerDAG` (`wires = r * matWeight H + (|P|+|Q|) * N`, `threeLayerDAG_computes`), `reindexCircuit` (`kron_assoc_circuit`, `kron_id_assoc_circuit`), and `blockDiagCircuit`.
   - **Universal disproofs (`∀ prime q >= 154`):** `find_q1_unequal_disproof` and `find_q1_equal_size_disproof` give strict wire separation `C_BA.wires + (q - 153) * N ≤ 5 * C_A.wires` and `C_eq.wires + (q - 153) * N^2 ≤ 5N * C_A.wires`, approaching `24/25` asymptotically (`asymptotic_squeeze_24_25`).

### Certified `q = 157` Integer Bounds (`N = 24,807`, `5N = 124,035`, `|H_157| = 3,919,506`)

| Regime | Clean-Room UB (`|P|+|Q|=154`) | Ref. UB (`|P|+|Q|=157`) | Lower Bound (`25 * |H_157|`) | Clean-Room Gap (`4N` / `4N^2`) | Ref. Gap (`1N` / `1N^2`) | Exact Ratio | Lean Theorem |
|---|---:|---:|---:|---:|---:|---|---|
| Unequal `(B, A_157)` | `97,888,422` | `97,962,843` | `97,987,650` | **`99,228`** | `24,807` | `1973/1975` | `find_q1_q157_unequal_certified` |
| Equal `(I_N ⊗ B, A_157)` | `2,428,318,084,554` | `2,430,164,246,301` | `2,430,779,633,550` | **`2,461,548,996`** | `615,387,249` | `1973/1975` | `find_q1_q157_equal_certified` |

Sharpness bounds `crossover_sharp_154` (`q = 153` ties, `q = 154` separates) and `crossover_sharp_157` (`q = 156` ties, `q = 157` separates) are kernel-certified without external oracles.

---

## 3. Target B (`UlasStern18.lean`): Unconditional `k = 18` Refutation of Ulas Conjecture 4.2 Monotonicity

- Formalizes exact cross-product rationals `RatQ`, the Stern polynomial recurrence `sternB`, `2 x 2` zero-run and one-run transfer matrices (`M0Pow`, `M1Pow`), the exact binary-run decomposition of `p_{k,n}` (`ulasIdx_eq_ulasRunIdx`), and the 7-stage closed form (`sternB_ulasIdx_closed`).
- Specializes at `k = 18`, `tA = -4/5 < tB = -2/3` to prove exact closed-form rational quadratics in `u_n = t^{n-1}` for all `n >= 2` (`sternB_ulas18_tA_quad`, `sternB_ulas18_tB_quad`).
- Combines constructive tail dominance for all `n >= 12` (`quad_lt_of_ge_11`, limiting gap `27859681043284508/6568408355712890625`, `n = 12` margin `7161668462518448034121051494922196/16774382661692699901759624481201171875 > 0`) with 8 finite kernel checks `n = 4..11` (`quad_lt_r3`..`quad_lt_r10`) to prove:
  - `ulas_k18_nonmonotone_all_ge_4`: `∀ n >= 4, B_{p_{18,n}}(-2/3) < B_{p_{18,n}}(-4/5)`
  - `ulas_k18_not_eventually_increasing`: unconditional refutation of eventual monotonicity on `[-1, 0]` at `k = 18`
  - `ulas_k18_n3_sharp_threshold`: `B_{p_{18,3}}(-4/5) < B_{p_{18,3}}(-2/3)` (sharp onset!)
  - `ulas_k18_n2_witness`: `B_{p_{18,2}}(-2/3) < B_{p_{18,2}}(-4/5)`

---

## 4. Independent Pure-Python Parity & Adversarial R5 Controls (`KG-2` PASS)

Zero-shared-code pure-Python (`int` and `fractions.Fraction` only, `0` floats, `0` bare `assert`s, `0 B` stderr, `PYCACHE=0`) scripts executed across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`):

| Script | 3x `-I` Bit-Exact SHA-256 | Peak RSS | R5 Controls | Coverage |
|---|---|---:|---:|---|
| `verify_sum_or_gap.py` | `67c3220b3cdd1fe875c283039965d1a98c3e725d13dcce89d6f421697b85d71f` | 16.45 MiB | `8/8` caught | Watson `5x5` exact-cover DFS, 24-rect (`154`), `PG(2,q)` (`q ∈ {2,3,5,7,11,157}`), explicit 3-layer DAG DP (`q=2,3`), exact `q=157` bounds |
| `verify_ulas_stern18.py` | `c308347da0cb3183e1aba5ef02f3409a8131c525ddcb53225443a51ed4e00be7` | 16.75 MiB | `6/6` caught | 55 bit-run decompositions, 96 matrix-vs-recurrence checks, exact quadratic `n=2..16`, `n=3` threshold, `n=12` tail dominance |
| `verify_lean_axioms_coverage.py` | `7ed375922d914d0d77bdb82bcc354863544a1ad19372be29c064f85f8aedab54` | 15.28 MiB | `4/4` caught | `331/331` public theorem coverage in `VerifyAxioms.lean` & `axioms.log`, `0` banned tokens, `0` disallowed axioms |

**Total R5 adversarial controls caught: `18/18` (`100%`).**

---

## 5. Honest Scope Boundaries (Law-4)

1. **Circuit Model & Prime Parameter:** Target A certifies strict cancellation-free `SUM` DAGs with source inputs and sink outputs for all primes `q >= 154` (smallest prime `q = 157`). General prime powers `q = p^e` (`e >= 2`) are not needed for the minimal crossover or asymptotic `24/25` ratio.
2. **Main Open Problem Status:** Target A refutes Question 1 of Find et al. (`arXiv:1304.0513`) by a constant factor (`1973/1975` at `q = 157`, tending to `24/25`); the main open conjecture `gap_{SUM/OR}(n) = n^{1 - o(1)}` remains open.
3. **Ulas Conjecture Scope:** Target B refutes the monotonicity part of Ulas (`arXiv:1909.10844`) Conjecture 4.2 at `k = 18` for all `n >= 4`; part 1 of the conjecture (counting real roots) is outside the scope of this certificate.
