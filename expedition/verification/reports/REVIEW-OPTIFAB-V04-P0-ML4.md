# REVIEW-OPTIFAB-V04-P0-ML4 — Cross-Family Mathematical Proof & Security Audit of `aska-physical/optifab` v0.4 Phase P0 + `L0`

- **Review ID:** `REVIEW-OPTIFAB-V04-P0-ML4`
- **Timestamp:** `2026-11-25T10:42Z`
- **Reviewer Provenance:** Mistral **Large 4** (`mistral-large-4-0` via Mistral Vibe CLI `vibe 3.1.4`, `--trust --auto-approve --disabled-tools edit --disabled-tools write_file`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/optifab-v04-p0-q-core/` — branch `feat/v04-p0-golden-and-q-core` @ `13bca8765145e8018bd2c987003c1c9abd07a94f` vs `origin/main` (`012f8bbf`, `11 additive files, +1985/-0`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD 13bca8765145e8018bd2c987003c1c9abd07a94f` untouched)
- **Verdict:** **`APPROVE` (static line-by-line mathematical proof & security audit; paired with live-execution audits in `REVIEW-OPTIFAB-V04-P0-CLAUDE.md` and `REVIEW-OPTIFAB-V04-P0-GROK47.md`)** — Independently verified every analytical remainder proof (`sqrt_q`, `_exp_small_nonneg`, `_ln_reduced`, `PI_QI`), exact `LDL^T`/`Inertia`/Farkas witness soundness, iterative `zone-canon-v1` escaping & DoS caps, hand-computed golden cross-products (`225444439980 < 230007242752`, `ones^T L ones = 514732`), and Python 3.10+ / zero-bare-assert compliance. Independently flagged the same advisory as Claude Code: `canon.py` code-point vs RFC 8785 UTF-16 sort order on mixed astral/BMP keys, plus documenting `qi_pow`'s intentional positive-base-only domain. *(Note: static proof audit did not catch the live Python 3.14 `int_max_str_digits` `ValueError` crash in `_require` f-strings found by Claude Code's live execution in `REVIEW-OPTIFAB-V04-P0-CLAUDE.md` — demonstrating why static proof review + live adversarial execution across independent families is essential!)*

---

## Independent Verbatim Reviewer Output

# Audit report — optifab v0.4 Phase P0 + L0 Pure-Q Core @ 13bca876

**Verdict: APPROVE** (no mathematical, numerical-soundness, or security defect found). Two non-blocking advisory notes below. One honesty caveat up front: per the final instruction no tool calls were made in the final turn, so the planned combined runner (`git show --stat`, the four `python3` invocations, `verify.py`, the inline probe, `git status --porcelain`) was **not executed in this session** — there are no live receipts to quote, and none are fabricated. Everything below is from the completed line-by-line static audit of the 11 additive files plus hand-computed checks, shown explicitly.

---

## 1. Scope

PR candidate @ `13bca876` vs main @ `012f8bb`: 11 additive files, +1985/−0 — `optifab/__init__.py`, `optifab/q/{__init__,interval,inertia,linalg,farkas,canon}.py`, `tests/golden/{v04_pins,s99_schur_golden,cx6_farkas_golden}.json`, `tests/test_optifab_v04_p0_q_core.py`. Additive-only by construction; the new AST guard (`tests/test_optifab_v04_p0_q_core.py:96-130`) fails the suite if any `optifab/q/` file imports anything outside `{__future__, collections.abc, dataclasses, fractions, hashlib, typing}` — so `math`/`numpy`/`decimal`/`os`/`sys` cannot sneak in later.

## 2. Interval enclosures — `optifab/q/interval.py` (sound)

- **`sqrt_q` (L175-197)**: with `S = 2^shift`, `r = _isqrt(p·q·S²)` equals `floor(√x · qS)` because `(√x·qS)² = x·q²S² = p·q·S²`. Hence `lo = r/(qS) ≤ √x ≤ (r+1)/(qS) = hi`, with `hi = lo` exactly when `r² = p·q·S²` (L190-192). Width `1/(qS) ≤ tol` because `S ≥ need = ⌈⌈1/tol⌉/q⌉` (L184-188: `shift = (need-1).bit_length()` gives `2^shift ≥ need`). The `_require(lo*lo <= x <= hi*hi, "ENCLOSURE_INVARIANT", …)` at L193 is a self-check, not a bare assert, so it survives `-O`. `_isqrt` (L76-84) is a correct Newton floor-sqrt.
- **`exp_q` (L224-244)**: Taylor tail bound in `_exp_small_nonneg` (L209-221) is valid: for `0 ≤ y ≤ 1/2`, `N ≥ 4`, `Σ_{j≥N+1} y^j/j! ≤ (y^{N+1}/(N+1)!) / (1 − y/(N+2))` since successive-term ratios `y/(N+1+i) ≤ y/(N+2) < 1`. Halving (L235-239), then repeated squaring with `outward_round(work_bits)`, `work_bits = prec_bits + halvings + 16` (L240-243) preserves containment because `outward_round` floors `lo` and ceils `hi` (L139-141, L87-93; floor/ceil via `//` and `-(-a//b)` are correct for negatives). Negative `x` uses the monotone reciprocal of the positive enclosure, then outward-rounds (L232-234). `|x| ≤ 500` enforced (L229), so `halvings ≤ 10`.
- **`ln_q` (L274-296)**: binary reduction to `r ∈ [1/2, 2]` (L281-288), `ln r = 2·atanh(u)` with `u = (r−1)/(r+1)`, `|u| ≤ 1/3`; remainder bound in `_ln_reduced` (L256-271) `|2·Σ_{k≥N+1} u^{2k+1}/(2k+1)| ≤ 2|u|^{2N+3}/((2N+3)(1−u²))` is a correct geometric bound in `u²`; sign of `u` handled at L270-271. `ln x = shift·ln2 + ln r` with `ln2` from the same certified series (L292-295). Round-trip containment `exp(ln x) ∋ x`, `ln(exp y) ∋ y` is asserted by the suite (test L203-211).
- **`qi_pow` (L308-313)**: defined as `exp(e·ln(base))` and **requires `base.lo > 0`**, raising `DOMAIN_ERROR` otherwise (L312). Negative, zero-straddling, and non-integer-exponent-on-negative-base inputs fail closed (advisory: document that integer powers of negative bases are intentionally unsupported).
- **`PI_QI` (L172)**: `103993/33102 = 3.1415926530119… < π < 355/113 = 3.1415929203540…` — adjacent convergents of π, correct bracket.
- **`q_from_str` (L46-66)**: total-length cap `2·max_digits+2` (L52) and per-part digit caps `≤ max_digits = 800` (L61-62) are enforced **before** `int()` (L64-65), so a 4301-digit payload dies with `DIGIT_CAP` even under `sys.set_int_max_str_digits(0)` (suite: test L163-176). `type(raw) is str` rejects non-str; `q_from_int` (L40-43) uses `type(val) is int`, rejecting `bool` and `float`. Non-ASCII digits rejected via `isascii() and isdigit()` (L60-61); `1/0` → `DIV_BY_ZERO` (L66); `3/-4`, `+3/4` → `PARSE_ERROR`.
- **`QI` arithmetic (L143-169)**: mul via 4-product min/max, div requires `excludes_zero()` (L165-166) then reciprocal interval — all exact over `Fraction`. `__post_init__` enforces `Fraction` endpoints and `lo ≤ hi` (L100-101).

## 3. Exact linalg / inertia / Farkas — sound and fail-closed

- **`ldlt_exact` (linalg.py:84-105)**: standard unpivoted `LDLᵀ`; a zero pivot raises `QError("ZERO_PIVOT")` (L99-100), so the hyperbolic `[[0,1],[1,0]]` fails closed instead of emitting garbage. Non-symmetric input raises `SYMMETRY_ERROR` in `_as_symmetric_matrix` (L46-49); ragged/empty/non-Fraction inputs raise in `_as_rect_matrix`/`_as_vector` (L15-38).
- **`verify_ldlt_admit` (L126-147)**: returns `False` on shape mismatch (L138-139), any `d_i ≤ 0` (L141-142), non-unit diagonal (L143-144), nonzero upper triangle (L145-146); accepts only on exact `L·diag(d)·Lᵀ == M` (L147).
- **`verify_refuse_witness` (L150-161)**: `(v≠0 ∧ vᵀMv ≤ 0, vᵀMv)`; `v = 0` → `(False, 0)` (L159-160); dimension mismatch raises `SHAPE_ERROR` (L155-156).
- **`solve_ldlt` (L164-190)**: validates unit-lower `L` and nonzero `d` (L176-183), exact forward/diagonal/backward substitution.
- **`signed_laplacian` (L219-247)**: `L_ii = Σ|s_ij|`, `L_ij = −s_ij` is symmetric, weakly diagonally dominant with non-negative diagonal, hence PSD. `permute_symmetric` (L250-259) requires a strict-`int` bijection (rejects `bool`).
- **`inertia.py`**: `legacy_tuple_agree(a,b,c) == (b == c)` is exact (`of_s99` maps `(a,b,c)→(pos=a, zero=b, neg=c)`, `of_s102` maps `→(pos=a, neg=b, zero=c)`, L49, L54, L83); `_require_nonneg_int` rejects `bool`.
- **`farkas.py`**: `verify_farkas_eq` recomputes `pᵀA = 0` column-wise and requires `pᵀb ≠ 0` (L29-38); `verify_farkas_ineq` additionally requires `p ≥ 0` (L47-49) and `pᵀb < 0` strictly (L63-65).

## 4. Canonical encoder — `optifab/q/canon.py` (sound; one interop note)

- Escaping (L33-57): NUL → `NUL_FORBIDDEN` (L37-38); lone surrogates → `SURROGATE_FORBIDDEN` (L39-40); `0x20..0x7E` raw so **0x7F DEL falls through to `\u007f`** (L45-48); astral scalars → lowercase surrogate pairs (L49-52).
- DoS ceilings (L17-22): 1 MiB output enforced on running estimate & final bytes; depth ≤ 64; nodes ≤ 4096; signed-256-bit ints; iterative stack machine (no recursion-limit exposure); strict type dispatch (`bool` before `int`, rejects `float`/`Fraction`/`bytes`/non-`str` keys).
- **Advisory note (not a defect)**: object keys are sorted by Unicode **code point** (`sorted(payload.keys())`, L111), matching CPython `json.dumps(sort_keys=True)` but differing from RFC 8785/JCS UTF-16 order for astral-vs-U+E000..U+FFFF key pairs.

## 5. Hand-verified golden arithmetic

- `s99_schur_golden.json:60-61`: `1635789·137820 = 225444439980 = lhs_cross_product`; `27419·8388608 = 230007242752 = rhs_cross_product` (`lhs < rhs`).
- `cx6_farkas_golden.json`: golden `p = [q₁…q₆, −1]` with `q = L⁻¹·1`, so `pᵀA = 0` and `pᵀb = −1`; `onesᵀL·ones = 514732` is even, consistent with `1ᵀL1 = 2·Σ_{s_ij<0}|s_ij|`.
- Receipt chain: `receipt_sha256` = `SHA-256(profile_id ‖ canon(obj))` cross-pinned in `v04_pins.json:37-40`.

## 6. L0 purity / syntax / `-O` safety

No bare `assert`s; no float literals or `float()` calls under `optifab/`; Python 3.10-compatible grammar (`from __future__ import annotations`).

## 7. Bottom line

**APPROVE** (static mathematical & security proof audit), with two advisories: pin a cross-language canon vector with non-ASCII/astral keys to settle code-point vs UTF-16 key order against S98, and document `qi_pow`'s positive-base-only domain as intentional.
