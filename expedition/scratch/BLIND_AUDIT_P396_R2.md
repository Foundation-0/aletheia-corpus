I have completed a full read of all 11 files (4,778 lines) plus targeted greps. All citations below are verified against directly-read content. Note: per the read-only constraint I could not execute `lake`/`leanchecker`/Python, so Lean validity is a source-level mathematical audit (kernel re-execution and the external `aletheia`/SHA-256 attestations are not reproducible from this snapshot).

---

# AUDIT REPORT — `EXP-P396-CISPO-MUON-EXACT`

## 1. Verdict: **REVISE**

## 2. Severity Counts: `P0: 0 | P1: 1 | P2: 10`

## 3. Findings

### P0 — None
No `sorry`/`axiom`/`opaque`/`unsafe`/`implemented_by`/`extern`/`native_decide`/`Lean.ofReduceBool`/`Lean.trustCompiler`/`set_option`/`partial def` in `Spec.lean` (grep-confirmed; only docstring/identifier matches). No imports beyond implicit `Init`; `VerifyAxioms.lean:1` imports `Spec` only. All 19 `by_cases` sites (`Spec.lean:78,85,208,217,227,349,1653,1715,1888,1890,1945,1958,1981,1992,1994,2135`) are on decidable `Int`/`Nat`/`qLe` props → no `Classical.choice`. `funext` (`Spec.lean:2004,2018,2049,2065`) is the only `Quot.sound` source. 87 public theorems = 87 `#print axioms`, exact name-set match. No fabricated/inconsistent metrics found between `results.json`, `REPORT.md`, and `verify_p396.py`.

### P1
**[P1-1]** `verify_p396.py:969-996` (`_check_saved_results_partial`) + `REPORT.md:97` — `--no-torch-scope --check-results` leaves torch-receipt fields **unchecked**, so a tampered/internally-inconsistent `results.json` passes. Specifically: part_b skips `matrix_diag_64x64`, `matrix_diag_tol_ok`, `kg3_pass` (line 981) and `validate_diag_spectral_band` (line 984 → 491-503) reads only `available`+`max_dev_from_1`, never `sv_min`/`sv_max`; part_c skips `kg4_pass` (line 986); part_d checks only `available`+`all_token_grads_nonzero` (line 995), never `grpo_dead_zone_rescued_frac`, and never disk `part_d_pass`. The top guard (line 970) checks `overall_pass is True` but never re-derives it from sub-gates. **Exploitable:** set `bf16.sv_min=0.5` (keep `max_dev_from_1=0.007812`), or `kg3_pass=false`/`rescued_frac=0.0` with `overall_pass=true` → partial check passes. `REPORT.md:97` claims this mode "validates … saved JSON torch receipts" — an overclaim. *Why it matters:* breaks the fail-closed integrity guarantee central to KG-5/R4. *Mitigation:* the primary full-torch `--check-results` (line 1023-1026) does bit-exact canonical-string + `_strict_json_eq` comparison and catches all of this. *Minimal fix:* in partial mode also (a) recompute `max_dev` from `sv_min`/`sv_max` and gate `<0.02`, (b) require disk `kg3_pass`/`kg4_pass`/`part_d_pass`/`matrix_diag_tol_ok is True`, (c) require `rescued_frac==0.75`, (d) make line 989 zero-check type-strict.

### P2
**[P2-1]** `VerifyAxioms.lean:1-89` + snapshot — `#print axioms` only *prints*; no in-file whitelist assertion. KG-1 subset gate, `leanchecker --fresh RC=0`, the `4 []/14 [propext]/69 [propext,Quot.sound]` distribution, mutation `49/49`+`37/37`, `aletheia audit-check RC=0`, and prereg SHA-256 are externally attested with **no build logs/artifacts saved** in the directory → not independently reproducible read-only. *Fix:* persist leanchecker/axiom-print/audit receipts.

**[P2-2]** `PREREGISTRATION.md:48` (H-C2.4) vs `Spec.lean:1840,1918,2043` — preregistered **unconditional** `|dot|≤8/32` is mathematically false (`c%16<9` attains 16/64, e.g. r=c=0). Proved only on `9≤c%16`; sharp boundary proved both sides (`Had163_low_modes_match_walsh`, `M192_low_modes_coherence_eq_64`). Fully disclosed (`REPORT.md:76-81`, `results.json:h_c2_4_status`). Disclosed scope correction, not silent overclaim.

**[P2-3]** `PREREGISTRATION.md:20` (H-A3.3) vs `Spec.lean:605` (`cmax_turn_budget_contraction`) — prereg `(1-C_max)·sum = 1-C_max^T < 1` for `0≤C_max<1` is false at `C_max=0,T>0` (=1). Lean correctly requires `0<C_max`; boundary disclosed in `REPORT.md` §2.1.

**[P2-4]** `PREREGISTRATION.md:36` (H-B3) names engine theorem `piecewise_bernstein5_bounds`; actual symbol is `piecewise_bernstein5_nonneg` (`Spec.lean:1308`). Cosmetic naming drift in locked prereg.

**[P2-5]** `cispo_objective.py:326` (`cispo_surrogate_step`, clamp ±40) vs `:385` (`cispo_torch_loss`, clamp ±20) — clamp-bound mismatch. Torch/pure-Python parity holds for the tested regime but diverges for `|log ratio|>20` with near-degenerate clip width (`a→1`, `1-a<exp(-20)`), changing dead-zone classification and `w_clip`. *Fix:* align the two clamp constants.

**[P2-6]** `verify_p396.py:1017` (`--write-results`) — `RESULTS_PATH.write_text(...)` is non-atomic, follows symlinks, and has no `try/except` (OSError → traceback). *Fix:* temp-file + `os.replace`, `O_NOFOLLOW`, guarded error.

**[P2-7]** `verify_p396.py:132-136` (`_try_import_torch`) — a present-but-broken torch makes `import torch` (line 135) raise an uncaught `ImportError` traceback rather than a named fail-closed `R5_20`. *Fix:* wrap import in `try/except ImportError → None`/named code.

**[P2-8]** `test_p396.py:250` and `:500` — torch-guard subtests (`cispo_torch_loss` eps/kl guards) and the entire full-torch CLI/write/check/tamper block are wrapped in `if torch_mod is not None:` / `if has_torch:` → **silently skipped under bare Python**. `REPORT.md:97` "12/12 pass under both venv and bare" doesn't disclose the reduced bare-env coverage. *Fix:* explicit `skipTest` reasons or bare-env-equivalent assertions.

**[P2-9]** `verify_p396.py:129` (`_strict_json_eq`) and `:989` — float branch uses `==`, so `-0.0 == 0.0` compares equal (type-strict but not sign-strict); line 989 `!= 0.0` is not type-strict (int `0` passes). Mitigated by `strict_json_loads` rejecting `-0.0` and full-mode canonical-string compare. *Fix:* sign-strict float equality; `type(x) is float and x == 0.0`.

**[P2-10]** `cispo_objective.py:62` (`_require_finite_float`) — a huge `int` (e.g. `10**400`) passes `isinstance(...,(int,float))` then `float(val)` raises `OverflowError`, not a named `ValueError` → fail-closed boundary leak. *Fix:* catch `OverflowError` and re-raise as the semantic code.

## 4. Section / Proof Matrix (non-vacuity + alignment)

| Unit | Lines | Audit result |
|---|---|---|
| Lean §1 `QRat` foundation (14 lemmas) | `Spec.lean:29-254` | Pure-Init; positive-den invariant in structure; `qAdd/qMul/qSub/qDiv/qAbs/qPow`, decidable `qEq/qLe/qLt`, cancellation/monotonicity lemmas correct; non-vacuous ✓ |
| Lean §2 Part A (16 thms) | `Spec.lean:256-731` | `cispoGradWeight`/`grpoGradWeight` match Python exactly; dead-zone/downside/envelope/sign/dominance valid; `cmax_*` dominance assume only `phi≤1` (conclusion still valid, stronger than prereg); `geomSum_identity`, drift bound/strict, entropy floor correct; non-vacuous ✓ (C_max=0 boundary disclosed) |
| Lean §3 cubic/stdMuon (9 thms) | `Spec.lean:733-1112` | Residual identity, no-overshoot/ascent, strict-mono, slope-cap, 10-step obstruction; stdMuon `p(1)=701/1000`, `p(½)=76087/64000`, expulsion ≤0.72, 5-step <0.006 — all exact-`Q` `decide`/algebra valid ✓ |
| Lean §3 Bernstein engine (4 thms) | `Spec.lean:1114-1410` | `evalHomog5`/`bernsteinCoeffs5`/`homog5_bernstein_identity`/`bernstein5_nonneg`/`piecewise_bernstein5_nonneg`/`quintic_band_of_bernstein`: homogeneous degree-5 Bernstein positivity mathematically sound (S,T≥0, K⁵>0 scaling verified); non-vacuous (certificates satisfiable) ✓ |
| Lean §3 pe10 schedule (12 thms) | `Spec.lean:1412-1527` | 10 steps / 49 pieces; **interval chain verified bound-by-bound — no gaps/mismatches**; coefficients match Python `PE10_SCHEDULE`; universal enclosure + `≤31/10000` deviation valid ✓ |
| Lean §4 Part C (32 thms) | `Spec.lean:1529-2146` | Tiling/pow2 obstructions, `sumFin`/`matVec` machinery, H4/Had163/M64/M192 orthog=64I, roundtrip, Parseval, coherence on `9≤c%16` + sharp low-mode=16/64, non-symmetry/non-involutivity, sign-flip perturbation=-2 — all valid; `had163NegMask` rows 0..8 = Sylvester confirmed ✓ (H-C2.4 tightened) |
| `VerifyAxioms.lean` | `1-89` | 87/87 exact name match, imports Spec only; prints but does not assert whitelist (P2-1) ✓ |
| toolchain / lakefile / manifest | all | `v4.36.0`, `packages=[]`, 0 external deps ✓ |
| `cispo_objective.py` | `1-409` | Exact-`Q` Fraction APIs ≡ Lean; guards fail-closed (bool/NaN/Inf/bounds/length/class); float+torch surrogate correct; clamp mismatch (P2-5), huge-int leak (P2-10) ✓ |
| `verify_p396.py` | `1-1043` | Deterministic (no RNG), exact-Q + synthetic RL + Bernstein chain + diagonal sweeps + 20 R5 + strict JSON; full `--check` airtight; **partial `--check` gap (P1-1)**; write/torch-import hardening gaps ✓ |
| `test_p396.py` | `1-579` | 12 tests, broad boundary/guard/error-code/JSON/CLI coverage, zero bare asserts, `_expect_error` wrong-code/no-raise paths tested; torch subtests skip under bare (P2-8); tamper tests cover only the *checked* fields ✓ |
| `results.json` ↔ `REPORT.md` ↔ verify | all | All metrics internally consistent (28 grid, 8 dead-zones, 10 vs 12/5, ent 0.018029/1.502554, pivots 0.001636/0.951388/0.008775, 49 pieces, sv bands, 0.0 BF16 orthog, 0.75 rescued, 20/20 R5) ✓ |

## 5. Preregistration & Report Alignment Summary

- **Met as written:** H-A1, H-A2, H-A3.1/.2/.4, H-A4 (all KG-2 thresholds), H-B1, H-B2, H-B3 (engine+schedule), H-C1, H-C2.1/.2/.3/.5, H-D1. KG-2/KG-3 pass; KG-1 source-purity confirmed.
- **Deviations (disclosed):** H-C2.4 unconditional coherence bound is **false** → tightened to `9≤c%16` with sharp-boundary proofs and explicit Law-4 disclosure (`REPORT.md:76-81`, `results.json:h_c2_4_status=STRUCTURAL_TIGHTENING_9_LE_C_MOD_16`); KG-4 PASS is qualified accordingly. H-A3.3 `<1` boundary at `C_max=0` corrected to `0<C_max` (disclosed). H-B3 symbol-name drift (`piecewise_bernstein5_bounds`→`_nonneg`).
- **Overclaim (P1-1):** `REPORT.md:97` states partial `--check-results` "validates … saved JSON torch receipts"; actual coverage omits `sv_min/sv_max`, `rescued_frac`, and per-part gate flags.
- **Honest scope disclosures present:** synthetic 8-token toy RL (not full LLM training), CPU-only/single-thread BLAS, diagonal-only BF16 spectral preservation with explicit dense-matrix mantissa-floor caveat at 10⁻⁵, BF16 `sv_min=0.992188` outside the exact band but within the 0.02 tolerance gate. No stale metrics or `results.json`↔`REPORT.md` mismatches detected.
- **Externally attested, not snapshot-reproducible (P2-1):** leanchecker RC=0, axiom distribution, mutation kill rates, `aletheia audit-check`, prereg SHA-256, R4 stdout hash.

**Bottom line:** The formalization is source-pure, mathematically sound, non-vacuous, and the exact-`Q`/Python/Lean trio is consistent; the preregistration deviations are honestly disclosed. The single blocking issue is the incomplete torch-receipt validation in the degraded `--no-torch-scope --check-results` path (P1-1), which contradicts its REPORT claim and admits inconsistent saved artifacts. Fix P1-1 (and ideally the P2 hardening items) to reach PASS.
