# REVIEW-OPTIFAB-V04-P0-CLAUDE-R2 — `aska-physical/optifab` v0.4 Phase P0 + `L0` R2 Delta Sign-Off

- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/optifab-v04-p0-q-core/`
- **Branch / Commit:** `feat/v04-p0-golden-and-q-core` @ `7d879cf663b710772c7bdb40a6a44a4f54f216d8` (atop `origin/main` @ `012f8bbf757849d0fffa2057ef2bb7bbb755760d`)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** Claude Code CLI `2.1.332` (`claude -p`, `--effort high`, read-only, zero model/harness identity in prompt)
- **Verdict:** **`APPROVE`**

---

## Executive Summary

All blocking R1 defects (**`B1`** lazy safe error formatting via `_short_q`, **`B2`/`N1`** relative significant-bit outward rounding via `_floor_sig`/`_ceil_sig`/`outward_round_sig`) and all **`N2`–`N9`** security/contract hardenings are **FIXED AND VERIFIED** across **553 live red-team checks**, **4-mode hermetic test runs (`10/10 OK ×4`)**, and full existing `optifab` v0.3.3 CI (`verify.py` `30/30` controls + Lean replay `3072/3072` `0` mismatches). Zero blockers remain; three small non-blocking notes are recorded for future R3 polish.

---

## 1. Scope, Purity, & Suite Receipts

- **Git Diff:** `11` strictly additive files (`+2261/-0`, `0` edits to existing files; includes package marker `optifab/__init__.py`). Merge-base equals `origin/main`.
- **Purity:** Zero `math`/`numpy`/`decimal`/`random` imports, zero `float(`, zero bare `assert` in `optifab/q/*.py`.
- **Test & CI Suites (all `rc=0`):**
  - `tests/test_optifab_v04_p0_q_core.py` (`-I -B`, `-I -O -B`, `-I -B -W error`, AND `env -i`): **`10/10 OK` ×4**.
  - `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python -B verify.py`: **`[PASS] optifab v0.3.3: 30/30 controls ... Lean replay 3072 decisions 0 mismatches`**.
  - `tests/test_nan_and_zoneb_hardening.py`: **`OK`**.
  - `formal/tests/test_issue14_and_harness.py`: **`10/10 OK`**.

---

## 2. Verification of R1 Blockers & `N2`–`N9` Hardenings (`553` Live Red-Team Checks, `0` Code Defects)

### 2.1 `B1` — Lazy Safe Error Formatting (`FIXED`)
- Verified default `sys.get_int_max_str_digits() == 4300` active.
- All 7 large-magnitude calls (`ln_q(10**300)`, `ln_q(10**799)`, `ln_q(1/10**799)`, `exp_q(1/10**200)`, `exp_q(1/10**799)`, `sqrt_q(10**799)`, `qi_pow(10**300, 1/3)`) succeed in `0.36 s`; `ln_q(10**799).lo` stays compact (`97/87` bits); `qi_pow(10**300, 1/3)` contains `10**100`.
- Every error path fed `>= 10**5000` values (`QI` order, `sqrt_q`/`ln_q` domain, `tol=1/10**5000`, `qi_ln`/`qi_sqrt`/`qi_pow`, all 3 Farkas refusal messages) returns a typed `QError` with `<Fraction num_bits=...>` preview via `_short_q` (`interval.py:37-46, 193, 291, 293, 316, 402, 430, 444`; `farkas.py:35, 59, 65, 68`). Zero raw `ValueError`.

### 2.2 `B2` / `N1` — Relative Significant-Bit Outward Rounding (`FIXED`)
- `exp_q` across all 11 points `[-500 .. 500]` and `ln_q` across all 7 points `[10^-799 .. 10^799]` verified sound (`lo <= true <= hi`) against 160-digit `Decimal`.
- `exp_q` strictly preserves `lo > 0`, relative width `< 2^-80`, strict monotonicity across points; `qi_ln(exp_q(x)).contains(x)` holds at `±67, -100, ±500`; `qi_exp([-1, 1])`, `qi_exp(ln 2) ∋ 2`, `qi_exp(ln 1e-100) ∋ 1e-100` all hold (`interval.py:236-240, 350-363, 416-422`).
- `_floor_sig`/`_ceil_sig` verified across 60 value/precision pairs (`fl <= v <= ce`, sign kept, antisymmetry, relative gap `<= 2^(1-sb)`, exact powers of 2, zero).

### 2.3 `N2`–`N9` — Caps, Canon, & Contracts (`FIXED`)
- All 18 out-of-range inputs (`terms > 128` / `< 4` / `bool`, `prec_bits` `513`/`15`, `tol < 1e-100` / `0`, `> 4096` bits, `|x| > 500`, floats) raise typed `QError` (`interval.py:18-24, 292, 342-347, 397-400`).
- `canon.py` (`:44-72, 94, 112, 125, 135-141, 155-175`): all 24 hostile cases rejected in `0.37 s` (escape bomb, `NUL × 1e6`, astral/`é` floods, key-budget bomb, `profile_digest`/`sha256_hex` strict types). Depth 64, 4,095 nodes, exact 1 MiB output pass; depth 65 & `10^5` nesting fail fast; mixed-plane sort `{"\ue000":1,"\ud83d\ude00":2}` matches `json.dumps` byte-for-byte.
- `Fraction` subclasses rejected everywhere (`linalg.py:20`, `inertia.py:56,73`, `interval.py:50,188`); `q_from_str` rejects all 19 non-canonical/malformed strings (`interval.py:70-119`); `of_ldlt_diag([])` -> `SHAPE_ERROR`; `permute_symmetric` rejects iterators/sets/bools/duplicates with `QError`; `verify_refuse_witness` contract verified across PD, indefinite, zero, singular PSD, non-symmetric, and wrong-length cases.

---

## 3. Non-Blocking Notes (R3 Follow-Up Polish)

1. **Worst-case compute latency inside allowed max limits:** Running `exp_q(500, terms=128, prec_bits=512)`, `ln_q(4096-bit, terms=128, prec_bits=512)`, and `sqrt_q(2^4095+1, tol=1e-100)` together took `42.6 s` (likely `_ln_reduced` `interval.py:375-391` carrying ~1M-bit intermediates across 129 terms; outward-rounding `r` to `work_bits` before the series preserves monotone soundness and eliminates the blowup).
2. **`q_to_str` (`interval.py:122-127`):** Uncapped vs `q_from_str`'s 800-digit cap; raises raw `ValueError` for values >4,300 digits rather than typed `QError` (still fails closed, never returns bad output).
3. **Minor nits:** `QI` arithmetic with a non-`QI` operand raises raw `TypeError` instead of `QError` (`interval.py:246, 252, 257, 275`); at `prec_bits=512`, extra guard bits get clipped by the `512` cap (`:359`), yielding ~501 good bits (containment unaffected).

---

## 4. End State

`git status --porcelain` empty pre/post, `0` `__pycache__`, zero repo mutations.

**Final Verdict: `APPROVE`.**
