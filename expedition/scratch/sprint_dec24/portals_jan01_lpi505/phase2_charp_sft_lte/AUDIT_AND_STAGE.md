# Phase-1.5 Adversarial Audit & Phase-2 Formalization: Fixed-Characteristic-p Walsh Divided-Power Obstruction & Universal SFT `k >= 3` 2-Adic LTE Theorem

**Target Audited:** `portals_jan01_lpi505/M4_FLASH_ALMAN_SFT_RUDD.md` (`probe1_fixed_char.py` + `probe3_sft_qutrit.py`)
**Stage Directory:** `portals_jan01_lpi505/phase2_charp_sft_lte/`
**Routing:** Neon Primary audit & formalization (ZERO Grok, ZERO Astra, ZERO Mathlib, NO live GitHub push/PR)
**Verdict:** Both core theorems **SURVIVE AND STRENGTHEN** under adversarial audit after repairing **4 real bugs/overclaims** caught in the Flash draft. All 38 public theorems formalized in pure-`Init` Lean 4.37.1 (`lean -DwarningAsError=true` 3.86s RC=0, `leanchecker --fresh` RC=0, 0 non-standard axioms) and independently verified by a zero-shared-code 3-mode R4 exact Python verifier (`0` bare asserts). **`READY_TO_STAGE_MATH0_PR`** on coordinator go.

---

## 1. Phase-1.5 Adversarial Audit of `M4_FLASH_ALMAN_SFT_RUDD.md`

| # | Section / Claim in M4 Flash Report | Audit Verdict | Exact Mathematical Finding & Repair |
|---|---|---|---|
| **1** | **§1.3** `a_p = ceil((sqrt(1+2p)-1)^2)`: *"for p=3 the formula gives a_p=3 but u(3)=2 < 3; first actual obstruction is at a=4... The formula is exact for p >= 5."* | **CODE BUG CAUGHT & REPAIRED** | `probe1_fixed_char.py:33` implemented `u_of_a(a) = min(a, int(a//2 + sqrt(a)))`, using integer floor division `a//2` *before* adding `sqrt(a)` instead of true `u(a) = min(a, floor(a/2 + sqrt(a))) = min(a, (a + isqrt(4*a)) // 2)`. At `a=3`, `3/2 + sqrt(3) = 3.232...`, so true `u(3) = 3 >= 3` and `u(2) = 2 < 3` (`a_3 = 3`, NOT `4`). Flash's `a//2` bug misses **24 of the 54 odd primes `<= 257`** (`p = 3, 11, 23, 29, 37, ...`). We proved **universally for every `p >= 1`** (`first_obstruction_threshold_exact`) that `a_p = 2*p + 2 - isqrt(8*p + 4) = ceil((sqrt(1+2p)-1)^2)` is exact (`p <= uBand a_p` and `uBand (a_p - 1) < p`). |
| **2** | **§1.2** *"So `D_-^{[p]} = 0 mod p` **iff** `p^2 | a`. For `p=3`: `D_-^{[3]} != 0` for `a in {3,4,5,6,7,8,12,...}`, `= 0` for `a in {9,10,11}`."* | **DOUBLE BUG CAUGHT & REPAIRED** | **(2a) Operator vs. scalar confusion:** On the subset space `oplus_{S <= [a]} V_S`, each `p`-subset `J` maps `V_S` to a *distinct* target subspace `V_{S \ J}` with invertible block `prod_{j in J} R_j` (unit coefficient `+1`). Thus **`D_-^{[p]} != 0 (mod p)` for EVERY `a >= p`**, including `a = 9, 10, 11` for `p = 3` (`divPowOp_nonzero_all_ge`, `char3_a10_counterexample`). The divided-power obstruction never vanishes! **(2b) Wrong divisibility criterion for the scalar row-sum / trace `choose(a, p)`:** Even for the scalar count `choose(a, p) mod p = (a // p) mod p` (`lucas_choose_prime_mod`), the exact vanishing criterion is **`p | (a / p) <-> a % (p * p) < p`** (`lucas_choose_prime_dvd_iff`), NOT `p^2 | a` (at `p=3, a=10`, `3 | 120 = choose(10, 3)` while `9 ∤ 10`; §1.2 contradicted its own `p^2 | a` statement on the next line). |
| **3** | **§1.4 & §1.6** *"Neither Lucas theorem, Frobenius splitting, nor CRT lifting over `Z/p^e` can rescue sub-`N log N` Walsh circuits in fixed characteristic `p`... The only escape is growing primes."* | **OVERCLAIM SCOPED HONESTLY** | **Proved:** `D_-^k = k! * D_-^{[k]}` (`dminus_pow_eq_fact_mul_divpow`), so `p | D_-^k` for all `k >= p` (`dminus_pow_dvd_mod`), `u!` has no inverse mod `p^e` for `u >= p` (`fact_not_unit_mod_prime_pow`), and **no univariate polynomial `P(D_-)`** (including any Frobenius power, Lucas reweighting, or `Z/p^e Z` lift) can agree with `D_-^{[p]}` or the projected divided-power pass `E_+(D_-; uBand a)` modulo `p^e` whenever `uBand a >= p` (`poly_in_dminus_misses_divpow_mod_pow`, `poly_in_dminus_misses_projected_exp`). **NOT proved (genuinely OPEN):** This obstructs the **single summed-ladder Taylor/Horner factorization**, NOT arbitrary `F_p`-linear circuits for the Walsh-Hadamard transform `H_n`. Indeed `H_n` is invertible mod every odd `p` (`det H_n = +- 2^{nN/2}`), and the underlying integral 3-pass identity `E_+(U) Z E_+(D_-) = F V E_+(U)` holds verbatim over `F_p` because every matrix entry lies in `{-2,-1,0,1,2}`. Whether fixed odd characteristic `p` admits `o(N log N)` `F_p`-linear circuits via a non-Taylor construction remains open. |
| **4** | **§3.1** Universal SFT `k >= 3` 2-adic LTE theorem: `(y+1)^k - y^k = 2^{k-1}` has no rational solutions for `k >= 3`. | **VERIFIED & COMPLETED (SIGN GAP CLOSED)** | Core parity (`2 | d | k` for odd `k >= 3`) and 2-adic LTE (`v_2(2n+d) >= 2k - r - 1 => 2^{2k-1} < 3k^2` for even `k >= 4`) arguments are **100% sound**. `probe3_sft_qutrit.py` left `0 < n < d` unproved for `n <= 0` and `n >= d`; we closed ALL signs of `n : Int` purely algebraically (`sft_even_k_bounds`, `sft_upper_region_lb`) and proved the complete universal theorem `sft_no_rational_solution` in pure-`Init` Lean 4.37.1, plus the exact `k = 3` golden-ratio reduction `(n+d)^3 - n^3 - 4*d^3 = 3*d*(n^2 + n*d - d^2)` (`sft_k3_golden_reduction`, `sft_k3_golden_no_rational`) and the `k = 2` boundary witness `y = 1/2`. |
| **5** | **§2.1 & `probe3_sft_qutrit.py`** secondary verification errata | **ERRATA RECORDED** | **(5a)** §2.1 compared squared ratios `||y||^2/||x||^2` (`2.833805, 3.516305, 5.708937, 8.062200`) directly against unsquared norm values (`1.8760, 2.3710, 2.8154`), falsely flagging `1.8760` as "too small" when the exact norm at `(N=512, k=10, s=1/26, m=200)` lies in `(1.875181, 1.875182) < 1.8760` (only `2.3710` and `2.8154` were too small; verified in `verify_charp_sft_lte.py` Suite 4). **(5b)** `probe3_sft_qutrit.py:290-295` printed `127/500 > 8/27: False` next to the contradictory string `=> unrestricted LB > 127/500 > 8/27`; the true strict chain is `127/500 < 9148459/36000000 < 8/27` (`verify_charp_sft_lte.py` Suite 4). |

---

## 2. Phase-2 Standalone Pure-`Init` Lean 4.37.1 Formalization (`CharPWalshSftLte.lean`)

- **File:** `CharPWalshSftLte.lean` (1,630 lines, **38 public theorems** + 34 private helpers, zero external imports, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- **Part I — Universal SFT `k >= 3` 2-adic LTE Theorem (14 public theorems):**
  - `diff_pow_mod_sq`, `sft_denom_dvd_k`, `sft_denom_even`: first-order expansion `(n+d)^k - n^k = d*(k*n^{k-1}) + d^2*R`, forcing `d | k` and `2 | d` (killing all odd `k >= 3` across all signs of `n`).
  - `sft_upper_region_lb`, `sft_even_k_bounds`: purely algebraic proof that `0 < n < d` for even `k >= 2`, eliminating `n <= 0` and `n >= d`.
  - `exists_pow2_mul_odd`, `pow2_mul_odd_eq_exp`, `odd_pow_diff_odd_factor`, `lte_two_pow2`, `lte_two_even`, `pow2_two_k_sub_one_gt_three_sq`: complete pure-`Init` 2-adic Lifting the Exponent proof via exact `2^e * odd` factorization plus `3*k^2 < 2^(2k - 1)` for all `k >= 4`.
  - `sft_no_rational_solution`: **universal theorem** `∀ k ≥ 3, ∀ n d : Int, 0 < d → (n + d)^k - n^k ≠ 2^(k - 1) * d^k`.
  - `sft_k3_golden_reduction`, `sft_k3_golden_no_rational`: exact `k = 3` reduction to `n^2 + n*d - d^2 = 0` (`d ≠ 0`) and irrationality of `phi^{-1}`.
- **Part II — Fixed-Characteristic-`p` Walsh Divided-Power Obstruction (24 public theorems):**
  - `uBand_ge_iff`, `first_obstruction_threshold_exact`, `obstruction_thresholds_concrete`: exact integer cutoff `uBand a = min a ((a + Nat.sqrt (4*a)) / 2)` and universal proof that `a_p = 2*p + 2 - isqrt(8*p + 4)` satisfies `p <= uBand a_p` and `uBand (a_p - 1) < p` for every `p >= 1` (with concrete checks at `p = 3, 5, 7, 11, 251`).
  - `delOp_sq_zero`, `delOp_comm`, `dminus_pow_eq_fact_mul_divpow`, `dvd_fact_of_le`, `dminus_pow_dvd_mod`: concrete commuting-nilpotent deletion algebra `B_i` (`B_i^2 = 0`, `B_i B_j = B_j B_i`), universal identity `D_-(a)^k = k! * D_-^{[k]}(a)`, and `p | D_-(a)^k` for all `k >= p`.
  - `divPowOp_eTop_exact`, `divPowOp_nonzero_all_ge`, `poly_in_dminus_misses_divpow_mod_pow`, `expDivPow_eTop_dropFirst_eq_one`, `poly_in_dminus_misses_projected_exp`: exact action on `eTop a`, non-vanishing `D_-^{[p]}(eTop a)(dropFirst p) = 1` for EVERY `a >= p`, and universal non-representability of `D_-^{[p]}` and `E_+(D_-; uBand a)` by any polynomial `P(D_-)` modulo `p^e` (`p >= 2, e >= 1`).
  - `prime_dvd_mul`, `prime_dvd_fact_iff`, `fact_not_unit_mod_prime_pow`: Euclid's lemma, `p | u! <-> p <= u` for prime `p`, and CRT non-invertibility of `u!` modulo `p^e` (`u >= p`).
  - `choose_absorption`, `prime_dvd_choose`, `vandermonde`, `choose_add_prime_mod`, `lucas_choose_prime_mod`, `lucas_choose_prime_dvd_iff`: Vandermonde's identity, universal Lucas theorem `choose a p % p = (a / p) % p` for every prime `p`, and exact trace vanishing criterion `p | choose a p <-> a % (p * p) < p`.
  - `char3_a10_counterexample`, `char3_first_threshold_is_a3`: explicit Lean witnesses refuting the two M4 Flash bugs (`p=3, a=10` and `p=3, a_3=3`).

---

## 3. Exact Verification Receipts

| Gate | Command / Scope | Result |
|---|---|---|
| Lean 4.37.1 compile | `host_resource_guard --pool lean` + `timeout 90 lean -DwarningAsError=true --root=. -o CharPWalshSftLte.olean CharPWalshSftLte.lean` | **RC=0**, 3.86s wall time, 0 warnings |
| Independent kernel check | `host_resource_guard --pool lean` + `timeout 90 env LEAN_PATH=. leanchecker --fresh CharPWalshSftLte` | **RC=0**, 42.26s wall time |
| Axiom audit (`check_axioms.lean`) | `LEAN_PATH=. lean -DwarningAsError=true check_axioms.lean` | **RC=0**, 38/38 public theorems, **0 non-standard axioms** (`1 [propext]`, `1 [Quot.sound, propext]`, `36 [Classical.choice, Quot.sound, propext]`) |
| 3-mode R4 Python verifier (`verify_charp_sft_lte.py`) | `python3 -I -B`, `-I -O -B`, `-I -B -W error` (pure stdlib `int`/`Fraction`, 0 bare asserts AST PASS) | **RC=0** across all 3 modes; byte-identical 2,126-byte JSON (`ec181b83ba0a5ae0baae307614dad29c9dae0ad9e01806d8169194f1c794145d`): 500 thresholds (24 prime misses of buggy `a//2`), 768 full matrix identities, 800 Legendre + 2,400 CRT checks, 3,000 2-adic LTE identities, 33,840 signed rational pairs, plus Suite 4 audit errata |
| Safety & static Lean audit | `aletheia audit-check . --safety-scan --include-host-hygiene --lean-audit --allow-project-import CharPWalshSftLte --scripts verify_charp_sft_lte.py` (after removing `.olean`) | **PASS** (0 findings, 0 leaks, 0 bare asserts, 0 pycache) |

---

## 4. Ready-to-Stage `Foundation-0/math0` PR Plan (Pending Coordinator Go)

- **Proposed branch:** `feat/charp-walsh-sft-2adic-lte-lean4` (cloned with `--reference` off local `Foundation-0/math0` into `publish/math0-charp-sft-lte-lean4`).
- **Proposed disjoint study path:** `studies/charp-walsh-sft-2adic-lte/` (companion follow-up to `Foundation-0/math0#663`, referencing `#663` once).
- **Files to stage:** `CharPWalshSftLte.lean`, `check_axioms.lean`, `verify_charp_sft_lte.py`, clean `README.md` (`verify_apros_gate.py --dupes --strict 0/0`), and `SHA256SUMS.txt` (with external `PR_BODY_MATH0_CHARP_SFT.md` at `apros 0/0`). No push or PR created yet.
