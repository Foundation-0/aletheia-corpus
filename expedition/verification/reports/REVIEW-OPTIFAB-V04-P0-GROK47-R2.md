# REVIEW-OPTIFAB-V04-P0-GROK47-R2 — `aska-physical/optifab` v0.4 Phase P0 + `L0` R2 Delta Sign-Off

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/optifab-v04-p0-q-core/`
- **Branch / Commit:** `feat/v04-p0-golden-and-q-core` @ `7d879cf663b710772c7bdb40a6a44a4f54f216d8` (atop `origin/main` @ `012f8bbf757849d0fffa2057ef2bb7bbb755760d`)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** `grok-4.7` via xAI Grok CLI `1.0.92` (read-only, zero model/harness identity in prompt)
- **Verdict:** **`APPROVE`**

---

## Executive Summary

All blocking R1 defects (**`B1`** lazy safe formatting via `_short_q`, **`B2`/`N1`** relative significant-bit outward rounding via `_floor_sig`/`_ceil_sig`/`outward_round_sig`) and all **`N2`–`N9`** security/contract hardenings are **VERIFIED CLOSED** with zero blockers. One non-blocking nit (`q_to_str` uncapped on >4,300-digit integer inputs) is recorded for optional future R3 polish.

---

## 1. Git Diff, 11 Additive File SHAs, & Suite Receipts

- **`HEAD`:** `7d879cf663b710772c7bdb40a6a44a4f54f216d8` (`11` additive files, `+2261/-0`, `git status --porcelain` empty pre/post, `0` `__pycache__`, `0` `*.pyc`, `0` `/tmp` leftovers).
- **11 Additive File SHAs Verified:**
  - `optifab/__init__.py`: `056b3db65c139bd321a13dab603b73e02c03baa33c4a6fa03d7f581fd8d14762`
  - `optifab/q/__init__.py`: `139f2385bb9eaaa15ca8b0ffb0994c3fdb797978ed34df4e9abe0e75852c3093`
  - `optifab/q/canon.py`: `07a24e7a2f595ced355866b4086ae4f2d9812cc2c2e1434f9b663f4097e9abc7`
  - `optifab/q/farkas.py`: `eeb30d816845ce291e16d7c13f2b9ed3c07b24765931c957025cd6f9aaba96c7`
  - `optifab/q/inertia.py`: `bb311893ca67a8c2c715907cff827ab660a051d83f1ed1c0bb78652e77bc6a52`
  - `optifab/q/interval.py`: `e6b0e18ea823fd821a7ed4ff8727b9b2008d42b4343472e1af5e87f40b9f23b5`
  - `optifab/q/linalg.py`: `5b64b17cc48ad591a2eba7d0bf2d72679c93de0a589cbc9cb8afd1e4d5963178`
  - `tests/golden/cx6_farkas_golden.json`: `f3841f5259702e539c76544704c3cc259400a15e3b859e982fb0b804ad0a0ed0`
  - `tests/golden/s99_schur_golden.json`: `a8dfd7074b61b620b3af8a48157c38ddaed4a9864d17dad7a154fd93c890650c`
  - `tests/golden/v04_pins.json`: `ad565380cd133cbc52d81dee08260f88739e52403958da8d8b0d0b7c1d54dc18`
  - `tests/test_optifab_v04_p0_q_core.py`: `b21be704e39f5cea23bb86c65f025c36ad4853d73c4ead9b46d41740b0394e85`
- **Suites (all `rc=0`):**
  - `tests/test_optifab_v04_p0_q_core.py`: **`10/10 OK ×4`** (`-I -B`, `-I -O -B`, `-I -B -W error`, AND `env -i PATH=/usr/bin:/bin HOME=/nonexistent`).
  - `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python -B verify.py`: **`[PASS] optifab v0.3.3: 30/30 controls, Weft 15/15, ... Lean replay 3072 decisions 0 mismatches`**.
  - `tests/test_nan_and_zoneb_hardening.py`: **`11/11 OK`**.
  - `formal/tests/test_issue14_and_harness.py`: **`10/10 OK`**.

---

## 2. Live Adversarial Probe Receipts (`B1`, `B2`/`N1`, `N2`–`N9`)

- **`B1` (Lazy `_short_q`, `interval.py:25, 37-46`) — PASS:**
  - Verified live `sys.get_int_max_str_digits() == 4300` (`str(10**4300)` raises `ValueError`).
  - `ln_q(10**300)`, `ln_q(10**799)`, `ln_q(1/10**799)`, `exp_q(1/10**200)`, `exp_q(1/10**799)`, `sqrt_q(10**799)` all return valid `QI` with `lo <= hi`.
  - `Fraction(10**5000)` error paths (`QI(huge, 1)` `INTERVAL_ORDER`, `sqrt_q(-huge)`/`ln_q(-huge)`/`exp_q(huge)` `RANGE_ERROR`, `ln_q(-10**1000)` `DOMAIN_ERROR`, `qi_ln(QI(-huge, 1))`/`qi_ln(QI(0, 1))` `DOMAIN_ERROR`, `verify_farkas_ineq`/`verify_farkas_eq` with `huge`) all return typed `QError` or `(False, msg)` with zero raw `ValueError`.
- **`B2`/`N1` (Relative Significant-Bit Outward Rounding, `interval.py:154-177, 236-240, 335-363, 393-433`) — PASS:**
  - 150-digit `Decimal` check across `exp_q({-500,-100,-67,-10,-1,0,1,10,67,100,500})`: strictly `lo > 0`, `(hi-lo)/lo < 2^-80`, `lo_dec <= exp(x) <= hi_dec`; **`qi_ln(exp_q(x)).contains(x)` holds at `-67`, `-100`, and `-500`**.
  - `ln_q` across `{10^-799, 10^-100, 1/2, 1, 2, 10^300, 10^799}`: all contain exact 150-digit value with relative width `< 2^-80`.
  - `_floor_sig`/`_ceil_sig`/`outward_round_sig` verified on `0`, `±1`, `±2^k` (`k ∈ {-40,-1,0,1,10,100,400}` exact at 96 bits), `2^100-1`, `1/3`, `-7/5`, `±10^400`, sub-unit dyadics at `sig_bits ∈ {8, 96, 512}`, rejecting `{7, 513, True, 0, -1}` with `RANGE_ERROR`.
- **`N2`–`N9` — ALL PASS:**
  - `N2`: `MAX_TERMS=128`, `MAX_PREC_BITS=512`, `MIN_SQRT_TOL=10^-100`, `MAX_INPUT_BITS=4096` boundaries verified exact (`interval.py:18-22, 55-60, 292-293, 342-347, 397-402`).
  - `N3`: Escape-amplification & dict key-budget bombs (`"\\"*600_000`) -> `INPUT_TOO_LARGE`, `[0]*4097` -> `NODES_EXCEEDED` (`canon.py:43-72, 114-141`).
  - `N4`: Mixed-plane keys `{"\ue000":1,"\ud83d\ude00":2}` match documented Unicode scalar sort (`canon.py:7-9`).
  - `N5`: Depth 64 passes, depth 65 raises `DEPTH_EXCEEDED` (`canon.py:27, 94-95, 111-113`).
  - `N6`: `profile_digest` enforces prefix, non-empty suffix, ASCII-only (`canon.py:167-174`).
  - `N7`: `permute_symmetric` rejects generator/set with `PERMUTATION_ERROR` (`linalg.py:273-277`).
  - `N8`: `of_ldlt_diag([])` raises `SHAPE_ERROR` (`inertia.py:67-68`).
  - `N9`: `sha256_hex` enforces exact `bytes` (`canon.py:155-158`), `Fraction` subclasses rejected everywhere (`interval.py:49-51`), `q_from_str` rejects `"-0"/"007"/"01/2"/"1/02"/"2/4"/"3/1"` (`interval.py:104-118`), `verify_refuse_witness` contract verified across PD, singular PSD, zero, indefinite, shape, and symmetry (`linalg.py:150-164`).

---

## 3. Non-Blocking Nit

- `q_to_str` (`optifab/q/interval.py:122-127`) calls `str(val.numerator)` without a digit/bit guard, so `q_to_str(Fraction(10**5000))` raises raw `ValueError` (outside B1 error-message paths; values bounded by `MAX_INPUT_BITS=4096` (~1,233 digits) stay well under 4,300 digits).

**Final Verdict: `APPROVE`.**
