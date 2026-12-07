# External & Deterministic Delta Audit — `Moissanite-Labs/holosphere` (`LoopCDStrang` `S130-DELTA`)

- **Target Repository:** `Moissanite-Labs/holosphere` (`isPrivate == false`, local branch `feat/holosphere-s130-loopcd-strang`)
- **Commit Audited:** `57ff82dd63fb9c41938266e292d35e91e402c360` (`12` additive files, `3,520` lines, `180,419` bytes)
- **External Provenance:** Cross-architecture read-only review (`claude 2.1.332` `sonnet` on `SphereChord.lean`, `QuatStrang.lean` Theorems 2–4, `AxiomAudit.lean`, and `verify_loopcd_strang.py` head & tail; `vibe 3.1.4` `deepseek-v4-1-flash-1017` on `verify_loopcd_strang.py`) + direct source inspection (`1-965`), live `Lean 4.36.0` replay, and AST/CLI reproducers in `/dev/shm`
- **Verdict:** **`NEEDS-FIX`**

---

## 1. 12-File SHA-256 Manifest (`57ff82dd63fb`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `lean/loopcd_strang/AxiomAudit.lean` | 45 | 2273 | `43775e2730b1c7d8c464c45ad79461367a3971a662fa93e557fe7b86f2232d6e` |
| `lean/loopcd_strang/LoopCDStrang.lean` | 3 | 91 | `cd067e930862bf628fe88aad30bbbffb00bf0375c0c9f34034c0c55e70b07006` |
| `lean/loopcd_strang/LoopCDStrang/IntPoly.lean` | 402 | 16276 | `4d1a7c54f188baef931e0f3863672bf6dd5034813b0f970de634776a4a4b5603` |
| `lean/loopcd_strang/LoopCDStrang/QuatStrang.lean` | 1193 | 66568 | `6465e4f71f2557dbdb217aa5abc3e88d71cbb9e8d0287c0e5dd637f1293e1e5b` |
| `lean/loopcd_strang/LoopCDStrang/SphereChord.lean` | 258 | 12521 | `8b71fad44937bbf4dfc226a7c8ad7363e470548addc5a6ec5fa0e2291a1b9f2f` |
| `lean/loopcd_strang/README.md` | 81 | 6829 | `ad6109077c0836da05568ace3b8ad7363e470548addc5a6ec5fa0e2291a1b9f2f` |
| `lean/loopcd_strang/lake-manifest.json` | 5 | 118 | `f664f84ffe4b7ee66a9e116d7c6a1d62d55d429830c8432501a439bdbc36c511` |
| `lean/loopcd_strang/lakefile.toml` | 6 | 110 | `aae789c28d8021d751bf40bfb3fd72d9e82bf793218cf03b2f53cf83a0f83a67` |
| `lean/loopcd_strang/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/loopcd_strang/loopcd_strang_certificate.json` | 45 | 1740 | `ae05fe6f11aaf12adc6982e0c5af5a41a6903753ad91d6969c2c4623f29b44e5` |
| `lean/loopcd_strang/verify_loopcd_strang.py` | 965 | 43383 | `3f17eddfd82c2a6df18e6b96958f795c155b2e7a930b0996548734ce441d1bde` |
| `tests/test_loopcd_strang_r5.py` | 516 | 30485 | `08f91ced6cc4801402910f0f31f689da4abcbee5df294b937d7ef93184396aed` |

---

## 2. Lean 4.36.0 & Deterministic Gate Baseline (`PASS`)

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `lean/loopcd_strang/verify_loopcd_strang.py --json`: bit-identical SHA-256 `ae05fe6f11aaf12adc6982e0c5af5a41a6903753ad91d6969c2c4623f29b44e5` across all `3` modes (matching committed `loopcd_strang_certificate.json` byte-for-byte).
  - `lean/loopcd_strang/verify_loopcd_strang.py --check`: bit-identical SHA-256 `0dc3f635991d002a676ced676c588f0b9f8f9df28983866daa4d1c2ea464d1b5` across all `3` modes.
  - `tests/test_loopcd_strang_r5.py`: **`6 / 6 OK` ×3** (`0` skipped).
- **Live Cold Lean 4.36.0 Kernel Replay (`--live-lean --check`):**
  - Exited `RC=0` (`status: "PASS"`, `lean_live_replayed: true`, `verification_mode: "live_lean_kernel_and_pure_q"`, `public_theorems_verified: 38`, `payload_sha256: "155b94e216b42601f1c1d6325ee7fe23ce9b7ff013c3594e5b52e1f98eae83dc"`).
  - External mathematical verification across `IntPoly.lean`, `SphereChord.lean`, and `QuatStrang.lean` (`thm2a`–`thm4c` plus `acute_ball_cayley_denom_sos_identity`, `cayley_comp_commutator_exact`) found zero proof errors and zero `sorry`/`admit`/non-constructive axioms.
- **Mutation, `BoolOp`, & Hygiene:**
  - `aletheia mutate`: **`130 / 130 = 100.0%` KILLED** (`0` survived, `null_mutant: passed`).
  - Whole-file AST `BoolOp` sweep: **`23 / 23 = 100.0%` KILLED** (`0` survived).
  - Repo hygiene: the `12` PR files introduce `0` safety findings (`Makefile:60-61` `CYA-GAP-03` pre-exists untouched from `origin/main`).

---

## 3. Live-Verified Findings Requiring Closure (`NEEDS-FIX`)

1. **[MEDIUM] Fail-Open Runner Keys & Unhashed `pkg_dir` Handoff (`verify_loopcd_strang.py:815-821`):**
   - Lines `820`–`821` evaluate `run_res.get("manifest_present", True) is True` and `run_res.get("manifest_unchanged", True) is True`. Any custom runner dict that omits `manifest_present` or `manifest_unchanged` silently passes both sandbox manifest integrity checks (`run_res["manifest_present"]` / `run_res["manifest_unchanged"]` fail-closed required).
   - Line `817` passes unhashed `pkg_dir` to an injected `lean_runner` rather than the snapshot `data`, while setting `lean_live_replayed: true` (`line 916`).

2. **[MEDIUM] Pure-$\mathbb{Q}$ AST Gate Bypasses & Uncaught Tracebacks in `--check` (`verify_loopcd_strang.py`):**
   - **Live AST Bypasses:** `verify_pure_q_ast` passes `__builtins__["float"]("1e308")`, `(1).__float__()`, and aliased/bound `F = Fraction; F("0.5")`.
   - **CLI Uncaught Errors:** Passing `{bad` to `--check` raises an uncaught `json.JSONDecodeError` traceback (`RC=1`), and `1e400`/`NaN`/`float`/duplicate-key inputs raise `LoopCDStrangVerifyError` (`RC=1` traceback; `NaN` in JSON hits `canonical_json_bytes(..., allow_nan=False)` `ValueError`) rather than structured fail-closed handling.

3. **[LOW] Non-Blocking Lean Docstring & Witness Precision (`QuatStrang.lean`):**
   - `thm2a` proves exact vanishing of degree 0–2 BCH terms with `O(t^3)` remainder universally in `(a, b, S, u, v)` (not "all orders in `t`"), and models Cayley-parameter scaling `omega * w_Delta` (matching `thm4b`) rather than Lie-group fractional power `(U_1^{-1} U_R)^omega`; `thm2b` asserts `.2.2.c2 = -4` rather than the full tuple `(0, 0, -4)`; `thm3c_acute_ball_81_625_tight` can explicitly include `25 * normSq3 w1 <= 16 * 5 * 5` membership conjuncts (and drop unused `have _ := hda` at `acute_ball_closed_under_unit_omega`).
