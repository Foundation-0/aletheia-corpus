I will audit the snapshot read-only against the Lean proofs, Python verifiers, and the pre-registration claims, starting with the project files and the formalization.## 1. Verdict

**REVISE**

The Pure-`Init` development is sorry-free, the 83 public theorems match `VerifyAxioms.lean` one-to-one, and the 10-step Bernstein chain has no uncovered gap on `[1/100000, 1]`. Two precommitted gates are not actually enforced as stated.

## 2. Severity Counts

**P0: 0 | P1: 2 | P2: 6**

Kernel execution (`lake build`, `leanchecker`, `#print axioms` output) was not re-run: this audit is source-only and the snapshot has no `.lake` artifacts.

## 3. Findings

### P1-1 — KG-3 / KG-4 / Part D pass when the PyTorch measurements are missing, and FP32/FP64 are never thresholded

`verify_p396.py:496-497`:

```python
bf16_ok = (not bf16_diag_band["available"]) or (bf16_diag_band["bf16"]["max_dev_from_1"] < 0.02)
```

`verify_p396.py:646-656` sets `bf16_exact_zero` true when `bf16_err_r is None`. `verify_p396.py:789-791` sets `torch_ok` true when `available` is false.

`KG-3` requires diagonal FP64, FP32, and BF16 spectral error `< 0.02`. `KG-4` / `H-C2.5` require BF16 orthogonality error `0.0`. An `ImportError` leaves `available: false` and those booleans stay true, so `kg3_pass`, `kg4_pass`, and `part_d_pass` can succeed with the measurements omitted. When Torch does import, only `bf16["max_dev_from_1"]` is compared with `0.02`. FP64 and FP32 are stored and ignored.

`results.json` shows a run where Torch was present and the recorded errors satisfy the bounds (`FP64/FP32 max_dev = 0.0001`, `BF16 = 0.007812`, `U_192` error `0.0`). That recorded run is not what the gate checks.

**Fix:** Treat missing Torch as a failed gate. Require `fp64`, `fp32`, and `bf16` `max_dev_from_1 < 0.02`, and require both BF16 orthogonality errors to be present and equal to `0.0`, before `kg3_pass` / `kg4_pass` / `part_d_pass` can be true.

### P1-2 — Locked `H-C2.4` states an unconditional `2×` Walsh bound that the theorems do not prove and that is false for low modes

`PREREGISTRATION.md:48`:

```text
|dot (Had.16.3 r) (H_16 c)| <= 8 (vs 16), |dot (M_64 r) (H_64 c)| <= 32 (vs 64),
and |dot (M_192 r) ((I_3 ⊗ H_64) c)| <= 32 (vs 64).
```

No restriction on `r` or `c`. The proved statements are conditional:

- `Spec.lean:1719-1725` — `Had163_walsh_coherence_rows_le_8` assumes `9 ≤ r.val`; `Had163_walsh_coherence_modes_le_8` assumes `9 ≤ c.val`.
- `Spec.lean:1795-1796` — `M64_walsh_coherence_modes_le_32` assumes `9 ≤ c.val % 16`.
- `Spec.lean:1920` — `M192_walsh_coherence_modes_le_32` assumes `9 ≤ c.val % 16`.

Counterexample at mode 0. `had163NegMask` row 0 is `0x0000` (`Spec.lean:1676`), so `Had163` row 0 is all `+1`. `hadWalsh` at column 0 is all `+1` because `popcount6(0) % 2 = 0` (`Spec.lean:1666-1667`). The dot is `16`, which is not `≤ 8`. The same Sylvester modes are exactly where the Kronecker reduction in `M64_walsh_coherence_modes_le_32` can return `4 * 16 = 64`, not `≤ 32`.

`REPORT.md:16` and `REPORT.md:76`, and the `results.json` keys `had163_walsh_mode_ge9_max_coherence` and `m64_and_m192_walsh_mode_ge9_max_coherence`, state the Class-III restriction. `H-C2.4` and `KG-4` as locked do not. Python (`verify_p396.py:619-630`) also maximizes only over `c >= 9` or `c % 16 >= 9`.

**Fix:** Change `H-C2.4` to the theorem hypotheses (`9 ≤ c` on 16D, and `9 ≤ c % 16` on 64D/192D; the row-side 16D theorem is separate). Keep `KG-4` on those quantified statements.

### P2-1 — Report mechanism “pinned below `0.00096`” does not match the simulator

`REPORT.md:36` says rare pivots with `p_old = 0.0002` are “pinned below the barrier `4 * (1 + b) * p_old_rare = 0.00096`”.

`verify_p396.py:208-211` sets stale `p_old` rare mass to `0.0002` each and boilerplate token 4 to `0.860`. The initial policy is the softmax of `logits` at `verify_p396.py:208`: `exp(3.7612) ≈ 43`, so probabilities are about `[0.02, 0.02, 0.02, 0.02, 0.86, 0.02, 0.02, 0.02]`. Total rare mass is about `0.08` and total boilerplate about `0.92`, which matches `H-A4` and the comment at `verify_p396.py:206-207`. The GRPO upper dead-zone for one rare token is `p_new > 1.2 * 0.0002 = 0.00024`. Nothing in the code or the Lean proofs pins probability below `0.00096`, and the initial per-token mass `0.02` is already above that number. The factor `4` is undefined.

The arm update itself is shared: same rewards, same `p_old`, same L2-normalized step (`verify_p396.py:247-274`). Only `eff_w` differs. That part is not an asymmetric update rule.

**Fix:** Delete the `0.00096` barrier. Describe the dead zone as `p_new > (1 + b) * p_old` with `p_old = 1/5000`, and separate it from the initial softmax mass `~0.08`.

### P2-2 — `Null-2` never runs the penalty function

`verify_p396.py:299-301`:

```python
unsafe_ver_reward = Fraction(1, 1) - Fraction(6, 5) * Fraction(1, 1)
null2_ordering_violated = unsafe_ver_reward < Fraction(0, 1)
```

That is `1 - 6/5 = -1/5 < 0`, true by arithmetic. `turn_penalized_reward_q` (`cispo_objective.py:176-177`) rejects `c_max >= 1` before returning a reward, so `C_max = 1.2` cannot be observed through the API. `KG-2`’s `null2_cmax_gt_1_ordering_violated` flag does not execute a rollout.

**Fix:** Drive `Null-2` through `turn_penalized_reward_q` (or a documented unchecked oracle) and record the rejection from `R5_05` as a separate control from the ordering identity.

### P2-3 — Strict JSON accepts underflow to `0.0`

`verify_p396.py:80-84` rejects non-finite floats after `float(raw)`. `float("1e999")` is `inf` and is rejected (`test_p396.py:154`). `float("1e-999")` is the finite value `0.0`, so it is returned. `-0.0` is finite and is returned. No digit-length limit is applied. `KG-5` requires `allow_nan=False` and `object_pairs_hook`; those parts are present (`verify_p396.py:87-97`). Underflow-to-zero is untested.

**Fix:** Reject a parsed float whose original spelling underflows to `0.0` or is signed zero, or compare the round-trip decimal before accepting it.

### P2-4 — Turn-contraction theorem does not carry the hypotheses the prose uses

`Spec.lean:555-557`:

```lean
theorem cmax_turn_budget_contraction (cMax : QRat) (T : Nat)
    (hc0 : qLt qZero cMax) :
    qLt (qMul (qSub qOne cMax) (geomSum cMax T)) qOne
```

`geomSum_identity` (`Spec.lean:499-500`) is unconditional and is the right identity. The strict `< 1` proof uses only `C > 0`. It does not assume `C < 1`, and it does not prove a drift cap `Δ / (1 - C_max)`. At `C = 0` and `T > 0`, `(1 - C) * sum = 1`, so the preregistered strict inequality (`PREREGISTRATION.md:20`, `0 ≤ C_max`) is false on that endpoint. `REPORT.md:32` attributes both the `1 - C_max` lower bound story and the drift cap to these theorems.

**Fix:** State `0 < C_max < 1`, prove `0 < (1 - C_max) * geomSum < 1`, and drop `Δ / (1 - C_max)` or define `Δ` and prove it.

### P2-5 — `R5_14` / `R5_15` do not run on `M_192`, and the codes are overloaded

`PREREGISTRATION.md:86-87` says a sign flip in `M_192`, and `M_192 @ M_192` versus `M_192 @ M_192ᵀ`. `verify_p396.py:697-700` flips `m64[0][0]` and calls `verify_scaled_orthog_int(..., use_transpose=True)`. `verify_p396.py:738` calls the same helper on `m64` with `use_transpose=False`.

`verify_p396.py:591-592` assigns `R5_14` to every transpose-gram failure and `R5_15` to every non-transpose failure. `test_p396.py:249-250` expects `R5_14` for a flipped `H4`. The gram check itself is real (a sign flip changes an off-diagonal by `2`; `results.json` reports `max_abs=2` and `80`). Lean `perturbed_M192_not_orthog` (`Spec.lean:1948-1994`) does prove the 192D sign flip. The Python control does not construct `perturbedM192`.

**Fix:** Build the 192×192 sign-flipped matrix and the product `M_192 @ M_192`, and use those codes only for those matrices.

### P2-6 — Part A boolean gate and the float `R_lex` penalty omit checks the prose treats as mandatory

`verify_p396.py:816-827` sets `overall_pass` from envelope, `R_lex`, geometric sum, Gini, and `kg2_pass`. It never reads `cispo_sign_preserved` or `grpo_dead_zone_cases`. A negative clipped weight of the right magnitude passes the absolute-value envelope and fails the sign check. A grid with no dead-zone ratios would still set `cispo_survived_all_nonzero`.

`cispo_objective.py:231-233` penalizes a reward only when `r >= 1.0`. Rewards in `(0.20, 1)` stay unpenalized and count as unverified, so a penalized verified reward `0.5` can lose to an unpenalized `0.6`. The function returns `verified_dominates_all` rather than raising. `H-D1` calls this an `R_lex` margin guard; the guard that actually rejects is `c_max >= 0.80` on the config (`cispo_objective.py:103-107`).

**Fix:** Conjoin `cispo_sign_preserved` and `grpo_dead_zone_cases == 8` into `overall_pass`. Reject rewards outside `{0} ∪ [0, 1/5] ∪ {1}` when `strict_r_lex_margin` is set.

### Verified non-issues

- **Pure-`Init`.** `lakefile.toml` has two libs and no `require`. `lake-manifest.json` has `"packages": []`. `lean-toolchain` is `leanprover/lean4:v4.36.0`.
- **Theorem inventory.** 83 public theorems, 40 private theorems. `VerifyAxioms.lean:3-85` prints exactly those 83 names, in file order. No `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `unsafe`, or `Float` in `Spec.lean`. `by decide` is kernel `Decidable`, not `native_decide`. `by_cases` is used on decidable `Int` comparisons. The claimed axiom split `4 / 13 / 66` is an execution result and was not reproduced here. Source use of `omega`, `decide`, `ac_rfl`, and `funext` is compatible with `{propext, Quot.sound}`.
- **`QRat` and Part A algebra.** `qAdd` / `qSub` / `qMul` keep `den > 0`. Order lemmas cancel a positive denominator. `grpoGradWeight` matches the PPO clip cases, including the unbounded `A < 0`, `r > 1 + b` branch. `cispoGradWeight` is `clip(r) * A`. Dead-zone dominance does not need `a < 1`. `cmax_verified_dominance` omits `phi ≥ 0`; with `phi ≤ 1` and `C ≥ 0` the dominance inequality still holds.
- **Bernstein engine and the 49-piece chain.** `homog5_bernstein_identity` is the degree-5 binomial expansion with binomial factors stored inside `b0..b5`. Endpoint `b0` / `b5` are the homogenized polynomial at the ends. `bernstein5_nonneg` lifts nonnegative coefficients and `S, T ≥ 0` through `K^5 > 0`. Piecewise splits use `qLe_total`, so knots are covered on both closed sides; `L < U` inside `checkBernsteinNonneg` forces strictly increasing knots. `quintic_band_of_bernstein` is `tLo.den * p(x) - tLo.num * den * x.den^5 ≥ 0` and the matching upper form. Step images and next inputs are equal closed intervals, not a strict subset:
  - `[1/25000, 9921/10000]`
  - `[163/1000000, 9921/10000]`
  - `[167/250000, 9921/10000]`
  - `[273/100000, 9921/10000]`
  - `[1119/100000, 9921/10000]`
  - `[917/20000, 9921/10000]`
  - `[1823/10000, 9921/10000]`
  - `[731/1250, 4961/5000]`
  - `[9541/10000, 4961/5000]`
  `pe10_universal_band_enclosure` (`Spec.lean:1377-1392`) feeds each proved image into the next hypothesis. Piece counts `5+5+5+5+5+6+8+7+2+1 = 49`. Python `verify_bernstein_chain` requires the same equalities. `|pe10 - 1| ≤ 31/10000` matches the wider side of `[0.9969, 1.0018]`.
- **Scalar versus matrix.** Lean `pe10` is the odd scalar quintic. The matrix check is diagonal `X ↦ aX + (b XXᵀ + c (XXᵀ)²) X`. `REPORT.md:68` states that dense rotated BF16 wipes `10^{-5}` singular values before step 1. Standard Muon coefficients are `34445/10000`, `-47750/10000`, `20315/10000`. `p(1) = 701/1000` and `p(1/2) = 76087/64000` match the theorems.
- **Part C algebra that is in scope.** `192 = 3*64`, `2^k ≠ 192`, and the `256 - 192 = 64` / `192 - 128 = 64` obstructions match the theorems. `M192 = blockDiag3 (kron4x16 H4 Had163)`. Right and left orthogonality are `64 I`. Roundtrip and Parseval are `Mᵀ(Mx) = 64x` and `‖Mx‖² = 64‖x‖²`, i.e. `U = M/8` is orthonormal. `M192_not_symm_not_involutive` is a concrete witness, not a vacuous negation. `popcount6` covers indices `< 64`. `H64` is unused by `W192`, which is `I_3 ⊗ (H_4 ⊗ H_16)`.
- **Python objective edges that hold.** `type(val) is int` rejects `bool`. `_require_finite_float` rejects `bool` before the `int` branch. `CISPOConfig` maps `a = 0`, `a = 1`, `b < 0`, `C_max ≥ 1`, and `C_max ≥ 0.8` with strict `R_lex` onto `R5_01`–`R5_06`. `cispo_torch_loss` detaches `ratio.clamp(1 - eps_low, 1 + eps_high)` and multiplies `logp_new`, which is the CISPO estimator. An all-zero mask uses `denom = 1` and a zero numerator. `exp` cannot produce `ratio ≤ 0`. Part D telemetry recomputes exactly: weights `[1.2, 1.2, 1.2, 1.0]`, grads `[1.8, 1.44, 1.2, -0.5]`, loss `0.3525`, three dead-zone rescues, entropy `0.35`, joint costs and excess fractions as in `results.json`.
- **R5 substance.** All 18 codes call a real checker (`validate_cispo_bounds_q`, clip, `C_max`, excess, `cispo_surrogate_step`, Bernstein, `p(1)` band, interval order, integer gram, tiling, duplicate-key hook, SHA-256). Counts: `18/18` in `results.json`, `11` unittest methods in `test_p396.py`. No bare `assert` in the three Python files. `results.json` grid `28`, `8` dead zones, downside `10` versus `12/5`, Gini floor `9/50`, and `C_max` minimum `1/2` match `verify_part_a_exact_q`.
- **Clean room, inside the snapshot.** No MiniMax source, checkpoint, or Table 3 digit table is present. Hadamard masks and the quintic schedule are local constants. Copying from outside the snapshot cannot be checked under the read-only, no-web constraint.

## 4. Verification Matrix

| Area | What was checked | Result |
|---|---|---|
| Toolchain / Lake | `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pure-`Init`, 0 packages |
| `Spec.lean` §1 | `QRat` field operations, order, abs/mul | Proof structure holds; 14 public facts |
| `Spec.lean` §2 | GRPO dead zone, CISPO envelope, `C_max`, geometric sum, Gini | Algebra holds; contraction hypotheses are short of the prose (P2-4) |
| `Spec.lean` §3 | Cubic NS, standard Muon, Bernstein identity, 10×49 chain, `pe10` enclosure | No interval gap; closed bounds chain by equality; scalar scope is explicit |
| `Spec.lean` §4 | Tiling, `H4`/`Had163`/`M64`/`M192`, roundtrip, Parseval, non-symmetry, perturbation | Orthogonality reductions are complete; Walsh bound is mode-restricted (P1-2) |
| `VerifyAxioms.lean` | 83 `#print axioms` lines versus public theorems | 1-to-1 name match; axiom multiset not re-executed |
| `cispo_objective.py` | Validators, exact-`Q` weights, quantile penalty, torch loss | Guards match `R5_01`–`R5_10`; mid-range rewards are not rejected (P2-6) |
| `verify_p396.py` | Parts A–D, JSON, R5, `overall_pass` | Main formulas match Lean; Torch gates fail open (P1-1); `Null-2` is arithmetic (P2-2) |
| `test_p396.py` | 11 methods, boundaries, CLI mismatch | Covers the stated guards; no `1e-999` case |
| `results.json` | Counts, fractions, Part D telemetry, R5 messages | Consistent with the source on the torch-present path |
| `PREREGISTRATION.md` | `H-A1`–`H-D1`, `KG-1`–`KG-6`, 18 R5 rows | `H-C2.4` overclaims Walsh scope (P1-2); `H-A4` masses match the simulator once `p_old` is separated from the initial softmax |
| `REPORT.md` | Parts A–D numbers and Law-4 BF16 note | Numbers match `results.json`; `0.00096` barrier is not in the code (P2-1); Class-III Walsh wording is the accurate one |
