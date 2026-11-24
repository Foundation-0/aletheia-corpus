# Independent Clean-Room Audit Report — `AUDIT-159` (`Track S59`: Exact $E_8$ vs. $A_{16}$ Hadamard Law)

- **Audit ID:** `AUDIT-159`
- **Auditor:** `gravity-probe` (independent clean-room audit; zero shared code with `Track S59` for all mathematical, Lean 4, and empirical-anchor recomputations)
- **Date:** `2026-11-24`
- **Target Bundle (strictly read-only):** `track-s59-exact-e8-vs-a16-hadamard-law/` (`6` files, `0o600` certificate `e8_vs_a16_hadamard_certificate.json`, SHA-256 `914a84512d7026b23af0672d4b175128534a7d3c8a0fbc9152b28bc38ea8f1ed`)
- **Read-Only Empirical Anchor:** `track-s49b-rtx3080-live-llm-a16-eval/rtx3080_live_llm_empirical_results.json` (`42ad90b1ddfba30d3d99b9d0a7a624770192b084dbe86b1e51c3a747cb7181e7`)
- **Overall Verdict:** **`PARTIAL/FRAGILE`**
  - **Mathematical Theory, Frozen Lean 4.36.0 Companion (`8b3d71a1...`), Frozen Certificate (`914a8451...`), Empirical Anchor Parity (`392` layers), Zone-B Fuzzer (`101/101`), Exhaustive Tamper Sweep (`1,231/1,231`), Fast-Mutate (`192/192`), and Whole-File AST `BoolOp` (`208/208`):** **`100.0% VERIFIED`** — zero mathematical errors, zero certificate defects, zero Lean 4 proof defects.
  - **Blocking Pre-Staging Verifier Defect (`1` MEDIUM + `1` LOW defense-in-depth + `2` INFO notes):** `e8_vs_a16_hadamard_audit.py`'s live `Lean 4.36.0` `#print axioms` check (`verify_lean_companion_file`, `L65`, `L798–803`) uses a 5-entry substring denylist (`"_native.decide"`) instead of a strict axiom allowlist (`{"propext", "Classical.choice", "Quot.sound"}`) and therefore **silently passes BOTH live `Lean 4.36.0` `native_decide` (`<thm>._native.native_decide.ax_1_1`) AND arbitrary custom `axiom` declarations** as `valid: True, banned_axioms_found: 0` whenever `LEAN_COMPANION_SHA256` is rotated. A ~20-line surgical fix in `e8_vs_a16_hadamard_audit.py` + regression tests in `test_e8_vs_a16_hadamard_r5.py` (leaving frozen `.lean`, `oracle.py`, and `0o600` certificate `914a8451...` bit-identical untouched) closes all findings cleanly.

---

## 1. Frozen 6-File Manifest & Static Hygiene Verification

All `6/6` files in `track-s59-exact-e8-vs-a16-hadamard-law/` match `E8_VS_A16_HADAMARD_LAW_REPORT.md` §5 byte-for-byte with zero tampering, zero CRLF, zero `.pyc`, zero leaks, zero off-PR tags, and zero bare `assert`s:

| File | Lines | Bytes | Mode | Verified SHA-256 | Hygiene |
| :--- | ---: | ---: | :---: | :--- | :--- |
| `E8VsA16HadamardLaw.lean` | `214` | `9,358` | `0o644` | `8b3d71a139e91290bcbe04ab2a01e740482f088a2febfb905d596331a106eaac` | `0` imports, `0` `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`, `0` CRLF |
| `e8_vs_a16_hadamard_oracle.py` | `1,091` | `42,871` | `0o644` | `5c3aeae411df30cfcce62ee2822d5b1923237f0f57e292364343c266dece04c5` | `0` bare `assert`, `0` float literals, `0` `.isdigit()`, `0` CRLF |
| `e8_vs_a16_hadamard_audit.py` | `969` | `45,544` | `0o644` | `fbbee88610a7fad0c4e0589fc2140da85bec1acbf0164e387169a89ff207fc79` | `0` bare `assert`, `0` float literals, `0` `.isdigit()`, `0` CRLF |
| `test_e8_vs_a16_hadamard_r5.py` | `1,143` | `60,702` | `0o644` | `fc358e219be811da85276478f67d107b9aaf565e2f0b065097874a125c5c54e0` | `0` bare `assert`, `1` intentional float-tamper fixture (`L504`: `10240.0`), `0` CRLF |
| `e8_vs_a16_hadamard_certificate.json` | `1` | `6,360` | `0o600` | `914a84512d7026b23af0672d4b175128534a7d3c8a0fbc9152b28bc38ea8f1ed` | Canonical ASCII JSON + LF (`payload_sha256=0f2c38a9...`, `certificate_sha256=b5cafe89...`) |
| `E8_VS_A16_HADAMARD_LAW_REPORT.md` | `136` | `15,099` | `0o644` | `cf2ab7511c0cc57277efa61d6ba2ee0c8704648237c1b448da6608a0480f3465` | `0` CRLF, `0` leaks, `0` null-device refs |

---

## 2. Independent Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}(\sqrt{2})$ Recomputation

An independent clean-room Python 3 script (importing zero code from `Track S59`) recomputed every algebraic object, lattice decoder, witness, and empirical-anchor statistic from scratch:

- **Pillar 1 (Exact Hadamard Geometry, $C_{[16,11,4]}$, and $8\times$ Opposite-Sign Anisotropy):**
  - Confirmed $H_8^\top H_8 = 8 I_8$ ($8$ non-square), $H_{16}^\top H_{16} = 16 I_{16}$ ($16 = 4^2 \implies Q_{16} \in O_{16}(\mathbb{Q})$), and `Block-H2` ($2$ non-square; `ball_18b_max_abs = isqrt(1207) = 34`, `ball_72b_max_abs = isqrt(5213) = 72`, `2 * 39 = 78 <= 127`).
  - Enumerated all $2^{16}$ binary vectors directly against the 5-row parity-check matrix of Extended Hamming $C_{[16,11,4]}$: confirmed `2,048` codewords, $d_{\min} = 4$, `140` weight-4 codewords, $A_{16}$ kissing number $32 + 140 \times 16 = 2,272$, $E_8$ root count `240`, all `16/16` rows of $H_{16}$ zero-syndrome in both polarities ($\mathrm{RM}(1,4) \subset C_{[16,11,4]}$), and all `8/8` rows of $H_8$ in $2 E_8$ with norm$^2 = 8$.
  - Confirmed exact `Block-H_b` axis-anisotropy spectra: $A_{16}$ $\rho_{\mathrm{axis}} = (1, 2, 1, 2, 4)$ for $b \in \{1, 2, 4, 8, 16\}$ (indicators `F, F, T, T, T`, shortest axis norm$^2 = (4, 8, 4, 8, 16)$) vs. $E_8$ $\rho_{\mathrm{axis}} = (2, 1, 2, 1)$ for $b \in \{1, 2, 4, 8\}$ (shortest axis norm$^2 = (4, 2, 4, 2)$), yielding exact $4 \times 2 = 8\times$ opposite-sign contrast.
  - Confirmed `Block-H4` non-isometry on $A_{16}$: $c_{\mathrm{cross}} = e_0 + e_4 + e_8 + e_{12} \in C_{[16,11,4]} \subset A_{16}$ transforms under $Q_4$ to $(\frac{1}{2})^{16} \notin \mathbb{Z}^{16}$.
- **Pillar 2 (Exact $\mathbb{Q}(\sqrt{2})$ Conway–Sloane $E_8$ & Brute-Force 2,048-Codeword $A_{16}$ Decoders):**
  - Independent `Q2` field implementation (`floor` verified by explicit bracket $n \le x < n + 1$; $D_8$ decoded by exhaustive coordinate-flip distance minimization; $A_{16}$ decoded by direct brute-force over all `2,048` codewords):
    - **Single-spike $w = \frac{3}{2} e_0$:** `A16_axis = 1/4 < A16_BlockH2 = 41/4 - 6*sqrt2 < A16_H16 = 9/4` (`A16_BlockH4 = 1/4`), while simultaneously `E8_H8 = 17/4 - 3*sqrt2 < E8_axis = 1/4` (`33.97x` lower).
    - **Zero-MSE-gap matrix witness $W = [\frac{3}{2} e_0, \frac{3}{8}\mathbf{1}_{16}]$ under $H_1 = \operatorname{diag}(10, 1^{15})$:**
      - `A16_axis`: `MSE = 5/2`, `nat_kl = 385/64`, `matched_kl = 77/32`.
      - `A16_BlockH2`: `MSE = 41/2 - 12*sqrt2`, `nat_kl = 7585/64 - 555/8*sqrt2`, `matched_kl = 185/32` (exact arithmetic midpoint: `77 + 293 = 2 * 185`).
      - `A16_H16`: `MSE = 5/2` (exact `0` MSE gap), `nat_kl = 1465/64` (`3.81x` worse), `matched_kl = 293/32`.
      - `A16_BlockH4`: `MSE = 1/2`, `nat_kl = 185/64` (`2.08x` lower than `A16_axis`), `matched_kl = 185/32`.
      - `E8_axis`: `MSE = 1/2`, `nat_kl = 185/64`, `matched_kl = 185/32`.
      - `E8_H8`: `MSE = 29/2 - 9*sqrt2`, `nat_kl = 3745/64 - 315/8*sqrt2`, `matched_kl = 17885/6176 - 2835/3088*sqrt2` (`< 185/32`, `3.62x` lower).
    - **Trace-zero regime flip ($\operatorname{tr}(\Delta\Sigma) = 0$):** $\Delta\mathcal{L}(H_1) = +135/8 > 0$ (Regime I) vs. $\Delta\mathcal{L}(H_2) = -30 < 0$ (Regime II, $H_2 = I_{16} + \mathbf{1}\mathbf{1}^\top$).
- **Pillar 3 (Read-Only Empirical Anchor Parity across `392` Real LLM Layers):**
  - Parsed `rtx3080_live_llm_empirical_results.json` (`42ad90b1...`) with `parse_float=str` into exact `Fraction` (zero float rounding): confirmed exact parity on both `HuggingFaceTB/SmolLM2-360M` (`224` layers: `121` R1 / `103` R2 / `119` BH2) and `Qwen/Qwen2.5-0.5B` (`168` layers: `73` R1 / `95` R2 / `83` BH2), combined `392` layers (`194` R1 / `198` R2 / `202` BH2), all `12/12` exact WikiText-2 KL fractions, all `14/14` model$\times$projection records, and `k_proj < 98/100` in both models.

---

## 3. Live `Lean 4.36.0` Kernel & 15-Escape Static-Gate Audit

1. **Frozen `E8VsA16HadamardLaw.lean` (`8b3d71a1...`) — CLEAN (`12/12` Theorems):**
   - Standalone `Lean 4.36.0` (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release`): `RC=0`, `0` warnings, `0` imports.
   - `#print axioms` on all `12/12` theorems in `Aletheia.E8VsA16HadamardLaw`: every theorem depends strictly on a subset of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `_native.*`, `0` `ofReduceBool`/`ofReduceNat`/`trustCompiler`, `0` custom axioms).
   - `aletheia-fix-lean-gates-v2` `audit-check --lean-audit --strict-ancestors --safety-scan` on `Track S59`: **`PASS`** (`lean_files_checked = 1`, `lean_findings_count = 0`, `lean_notices_count = 0`).
2. **All `15` Canonical Lean 4 Escapes (`12` `#1976` `decide` escapes + `3` `#2004` `EvilChar`/`EvilRaw`/`EvilInterp`) vs. `aletheia-fix-lean-gates-v2`:**
   - **`15/15` caught** by `aletheia-fix-lean-gates-v2` `audit_lean4_source` (`E01..E12` `decide +native` / `DecideConfig` / guillemets / anonymous ctor / `.mk` / indirect vars / `{ c0 with ... }` / field punning -> `LEAN4_DECIDE_NATIVE`; `E13..E15` `EvilChar` / `EvilRaw` / `EvilInterp` -> `LEAN4_SORRY`).
3. **Live `Lean 4.36.0` Escape Testing Against `e8_vs_a16_hadamard_audit.py` (`verify_lean_companion_file`) — REPRODUCED DEFECT (`S59-AUD-01`):**
   - With the real hardcoded `LEAN_COMPANION_SHA256` (`8b3d71a1...`), every tampered `.lean` file is rejected immediately at `L765` with `LEAN_SHA256_MISMATCH`.
   - When `LEAN_COMPANION_SHA256` is matched to a synthetic `.lean` file to test the `#print axioms` gate itself (`L798–803`) on live `Lean 4.36.0`:
     - `decide +native` emits `[<thm>._native.decide.ax_1_1]` -> **CAUGHT** (`LEAN_BANNED_AXIOM`).
     - `sorry` (direct, or behind `EvilChar`/`EvilRaw`/`EvilInterp`) emits `[sorryAx]` -> **CAUGHT** (`LEAN_BANNED_AXIOM`).
     - **`native_decide`** emits `[<thm>._native.native_decide.ax_1_1]` -> **BYPASSED** (`{'valid': True, 'kernel_theorems_verified': 12, 'banned_axioms_found': 0}`)!
     - **`axiom custom_ax : False`** emits `[custom_ax]` -> **BYPASSED** (`{'valid': True, 'kernel_theorems_verified': 12, 'banned_axioms_found': 0}`)!

---

## 4. Adversarial Testing, Parity, Mutation, and Official Gate Results

All executed inside isolated `0o700` snapshots (deleted prior to completion):

| Gate / Probe | Result | Exact Evidence |
| :--- | :---: | :--- |
| **5-Mode Isolated Parity + `umask 077`** | **PASS** | `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`: `--standalone` `914a8451...` ×5, `--check --json` `8774c19d...` ×5, `--verify-anchor --json` `9c44609b...` ×4, `12/12 OK` ×5, `umask 077` `OK` |
| **v2.1 5-Surface Zone-B Fuzzer** | **PASS** | **`101/101`** (`82/82` 4-surface `CLI 25 + FR1 19 + FR0 19 + SEC 19` + `19/19 RT_FR0`; `bypasses = 0`, `crashes = 0`, `baseline_ok = True` ×5) |
| **Exhaustive Re-Signed Tamper Sweep** | **PASS** | **`1,231/1,231` killed (`0` survivors)**: `990` leaf tampers (bool/int/str/float/subclass/`bool`-in-`int`) on direct `SEC` & re-signed `FR0`, `241` container extra-key/del-key/list-pop/list-dup tampers, `6/6` envelope subclass tampers |
| **Hostile CLI / IO / `$PWD` Probes** | **PASS** | `--write --json` (`rc=2`, no file created), `main(123)` (`rc=2`), `chmod 500` dir (`HadamardLawError`), `st_nlink=2` read & write (`HARDLINK_FORBIDDEN`), `full_replay=0/1/"true"` (`INVALID_BOOL`), surrogate/NUL/symlink `$PWD` (`INVALID_UTF8_SURROGATE`/`NUL_FORBIDDEN`/`SYMLINK_FORBIDDEN`) |
| **Live `aletheia-fast-mutate` (`--workers 4`)** | **PASS** | `oracle.py` **`79/79` (`100.0%`)** + `audit.py` **`113/113` (`100.0%`)** = **`192/192` (`100.0%`, `survived = 0`, `truncated = False`)** |
| **Whole-File DFS AST `BoolOp`** | **PASS** | `oracle.py` **`60/60` (`100.0%`)** + `audit.py` **`148/148` (`100.0%`)** = **`208/208` (`100.0%`, `survivors = []`)** |
| **`aletheia audit-check --lean-audit`** | **PASS** | `files=6`, `r4=2/2`, `lean=1/1`, `lean_findings=0`, `lean_notices=0`, `safety_findings=0`, `ancestor_findings=0`, `crlf=0`, `pyc=0`, `leaks=0` |

---

## 5. Findings & Required Remediation for R2 Sign-Off

### `S59-AUD-01` — **MEDIUM (Blocking Pre-Staging Verifier Defect):** `verify_lean_companion_file` Denylist Silently Passes Live `Lean 4.36.0` `native_decide` and Custom `axiom` Declarations
- **Location:** `e8_vs_a16_hadamard_audit.py:65` (`_BANNED_AXIOM_SUBSTRINGS`) and `L798–803` (`verify_lean_companion_file`).
- **Root Cause:** `_BANNED_AXIOM_SUBSTRINGS = ("sorryAx", "_native.decide", "ofReduceBool", "ofReduceNat", "trustCompiler")` assumes `native_decide` emits `"_native.decide"` and uses a denylist rather than an allowlist. On live `Lean 4.36.0` (`611c117bfaf...`), `by native_decide` emits `[<thm>._native.native_decide.ax_1_1]`, and custom `axiom` declarations emit `[<custom_name>]` — neither matches any denylist entry. Furthermore, `L801–803` checks only substring `thm not in out_txt` rather than parsing each `'Aletheia.E8VsA16HadamardLaw.<thm>'` axiom record.
- **Impact:** Currently mitigated on the frozen bundle by the hardcoded `LEAN_COMPANION_SHA256` pin (`8b3d71a1...`) at `L765`, and independently verified `0` banned axioms on the frozen `.lean` file itself. However, the `#print axioms` enforcement itself fails its stated security contract on `Lean 4.36.0` whenever the SHA pin is updated or reused.
- **Surgical Fix:** Replace `_BANNED_AXIOM_SUBSTRINGS` with an exact axiom **allowlist** `_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})`: parse every `'Aletheia.E8VsA16HadamardLaw.<thm>' depends on axioms: [...]` (handling multi-line bracket lists emitted by Lean 4.36.0) or `'Aletheia.E8VsA16HadamardLaw.<thm>' does not depend on any axioms` block from `proc.stdout`, verify all `12/12` fully-qualified theorem names appear, and reject any axiom token outside `_ALLOWED_LEAN_AXIOMS` with `LEAN_BANNED_AXIOM`. Add live `Lean 4.36.0` regression tests in `test_e8_vs_a16_hadamard_r5.py` covering `by native_decide`, `by decide +native`, and custom `axiom backdoor : False`.

### `S59-AUD-02` — **LOW (Defense-in-Depth):** `verify_empirical_anchor_file` Unwrapped Schema/Int-Limit Exceptions Behind SHA Pin
- **Location:** `e8_vs_a16_hadamard_audit.py:818–851`.
- **Root Cause:** If `EMPIRICAL_ANCHOR_SHA256` were rotated to a malformed JSON payload (`{}`, `[]`, or a 5,000-digit integer), `verify_empirical_anchor_file` raises raw `KeyError`, `TypeError`, or `ValueError` (integer-digit limit) rather than `HadamardLawError("ANCHOR_INVALID_JSON", ...)`.
- **Impact:** Non-exploitable on the frozen anchor (`42ad90b1...` SHA-256 gated at `L816`), but inconsistent with the fail-closed typed-exception discipline used everywhere else in `audit.py`.
- **Surgical Fix:** Run `oracle._precheck_json_int_digits(raw_text)` before `json.loads` and catch `(KeyError, TypeError, ValueError)` or validate dicts via `_require_dict_exact_keys` / `type(...) is dict` into typed `HadamardLawError`.

### `S59-AUD-03` — **INFO (Transparency Note):** Scope of Lean 4 Theorems 10–12
- **Location:** `E8VsA16HadamardLaw.lean:176–212`.
- **Observation:** Theorems 1–9 directly formalize `hadEntry`, `inCodeC16`, and `inDoubledE8` over `Fin 8` / `Fin 16` in the Lean 4 kernel, whereas Theorems 10–12 kernel-check the final cleared-denominator integer inequalities (`omega`) derived from the Conway–Sloane $E_8$ and 2,048-codeword ML $A_{16}$ decoders. The full end-to-end $\mathbb{Q}(\sqrt{2})$ decoders live in `e8_vs_a16_hadamard_oracle.py` and were independently reproduced with zero shared code in §2 above. No false claim exists, though noting this distinction explicitly in the report makes CS-13 scope boundaries even sharper.

### `S59-AUD-04` — **INFO (Downstream Staging Note):** Report Phrasing Check
- **Location:** `E8_VS_A16_HADAMARD_LAW_REPORT.md:132`.
- **Observation:** Line `132` contains the flag list `(-I -B, -I -O -B, ...)` under `5-Mode -I Parity`. Fine for standalone research reports, but if later staged into a repo enforcing strict report-template checks (e.g. `test_28`), rephrase neutrally before PR staging.
