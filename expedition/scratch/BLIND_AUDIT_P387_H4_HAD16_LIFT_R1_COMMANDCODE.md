I've now read 100% of all 8 files (4,322 lines) across the slices. I traced every public theorem, cross-checked the Lean/Python matrix definitions against each other, verified the VerifyAxioms 1-to-1 enumeration, and re-derived every number in REPORT.md against results.json. Here is the full audit.

---

## 1. Overall Verdict

**`NEEDS-FIX`** — `P0: 0 | P1: 2 | P2: 5`

No critical defect was found. The Lean formalization is mathematically sound, `VerifyAxioms.lean` enumerates all 102 public theorems 1-to-1 with zero omissions, the Python exact-ℚ oracle/CVP/BF16/quantizer code is correct, and every number in REPORT.md that *does* have a backing artifact matches `results.json` exactly. The verdict is `NEEDS-FIX` (not `PASS`) because REPORT.md §1.1/§4/§5 assert several specific verification and 25-seed-diagnostic results for which **no supporting artifact exists among the 8 files** — they are unverifiable as-shipped and must be attached or qualified.

---

## 2. Enumerated Findings

### P0 — Critical
None.

### P1 — Significant

**P1-1 — External verification results are asserted without supporting artifacts**
- Evidence: `REPORT.md:5` ("≤ 56.23 MiB across all 6 `3x -I` modes"), `REPORT.md:23–27` (axiom taxonomy "3 `[]` / 12 `[propext]` / 87 `[propext, Quot.sound]`", "0 `ofReduceBool`/`trustCompiler`"), `REPORT.md:30–31` (`lake build 7/7 0 warnings`, `leanchecker RC=0` ×2), `REPORT.md:182–183` (three `3x -I` parity modes each "bit-identical" to SHAs `5a23fd…` and `04e7182a…`, RSS/wall ranges `51.81–56.23 MiB` / `0.64–0.79 s`), `REPORT.md:184` (`aletheia audit-check` PASS, "0 findings").
- What I *could* verify: `VerifyAxioms.lean` contains exactly 102 `#print axioms` lines (lines 3–104) in the same order as my independent enumeration of all 102 public `theorem`s — zero omissions, zero duplicates. No `sorry`/`admit`/`axiom`/`opaque`/`unsafe`/`implemented_by`/`native_decide`/`Classical.choice` token exists anywhere in the `.lean` sources. The 3+12+87=102 arithmetic is internally consistent.
- What I *could not* verify read-only: the actual `#print axioms` output (the 3/12/87 split) and every "PASS/RC=0/bit-identical" claim requires executing `lake build` / `leanchecker` / `3x -I` / `aletheia`. `results.json` contains only the single full-5-seed SHA `5a23fd…` (line 770) and telemetry `53.637 MiB` / `2.4017 s` (lines 833–835); the selftest SHA `04e7182a…` and all six `3x -I` mode outputs are absent.
- Impact: the "102/102, 3/12/87, 0 warnings" hygiene claim is the report's headline correctness evidence and cannot be reproduced from the manifest.
- Fix: attach the `#print axioms` stdout, `lake build` log, `leanchecker` outputs, and the six `3x -I` `canonical_sha256`/RSS/wall captures, or mark these as "claimed, not included".

**P1-2 — 25-seed diagnostic numbers have no backing artifact**
- Evidence: `REPORT.md:171` states an "extended 25-seed diagnostic check" yields "`-2.5%` to `-3.0%`" drift edge with "`13/25` and `15/25` wins", and "`-66.3%`, `25/25` wins" for Walsh-structured outliers.
- `results.json` only contains 5-seed data (`"seeds": [100..104]`, `results.json:720–726`); the Walsh regime drift `-65.370%` / `5/5` wins *is* present, but `13/25`, `15/25`, `25/25`, `-66.3%`, and the `-2.5%/-3.0%` figures are not in any file.
- Impact: a quantitative claim used to temper the headline drift advantage is unsupported.
- Fix: include the 25-seed results, or delete/qualify the specific figures as "not included in this snapshot".

### P2 — Minor

**P2-1 — "FP8 E4M3" scale is approximate but REPORT drops the qualifier**
- `verify_h4_had16_lift.py:634–641` (`quant_fp8_e4m3_scale`) docstring correctly says "Approximate … E4M3" (no subnormal/NaN encoding, clamped exponent `[-9,8]`). `REPORT.md:88` states "FP8 E4M3 micro-block scales" without the qualifier.
- Fix: state "approximate E4M3" in §3.

**P2-2 — Misleading private-theorem name (`div4` vs `div8`)**
- `H4Had16Lift.lean:1238–1242` (`H16_rm14_div4_in_2D16`) actually proves `matVec H16 (rm14 …) % 8 = 0` and `/8` has even sum — not `/4`.
- Cosmetic only; the content is correct and used correctly by `H16_rm14_div4_BW16`.

**P2-3 — §6 "Consequently" overstates a logical dependency**
- `H4Had16Lift.lean:989–993` (`Had163_walsh_cross_coherence_half`) bounds **rows** r∈9..15 of `Had163·H16^T`. The mode-9 cap `H4_kron_Had163_walshMode9_capped` (`H4Had16Lift.lean:1043`) is proved via the separate `by decide` `Had163_walshMode9_16_capped` (`L1037–1041`), which checks **column** 9 for all rows — a different (though both-true) fact. The docstring/`REPORT.md:52` "Consequently…" implies a derivation that is not literally present.
- Fix: reword to "independently verified by `decide`".

**P2-4 — `results.json` gaussian "outlier" keys actually hold full-data statistics**
- `compute_metrics` fallback (`verify_h4_had16_lift.py:696–698`) sets `outlier_mse`/`worst_outlier_sq_err` to full-data MSE/max when `outlier_mask is None`. So `results.json` `gaussian_4bit` arms carry `outlier_mse_mean`/`worst_outlier_sq_err_mean` that are really full MSE/max. `REPORT.md` §3.3 correctly relabels them "MSE"/"Worst SqErr" — so this is only a JSON-key semantics issue, not a report error.
- Fix: rename keys or add an `is_outlier` flag in the JSON schema.

**P2-5 — Pooled kill-gate drift uses 6-dp rounded per-regime values**
- `verify_h4_had16_lift.py:1044–1047` rounds drift to 6 dp, and `L1083–1084` averages those rounded values. Full-precision pooling gives `-9.5249%`, rounded pooling `-9.525%` — immaterial to the verdict, but slightly imprecise.
- Fix: pool the un-rounded means before rounding.

---

## 3. 102-Theorem Lean Audit Matrix

All 102 public `theorem`s verified **sound and faithful to their stated statements**; witnesses are non-vacuous and negative controls assert real negations. `VerifyAxioms.lean:3–104` covers all 102 in identical order. `H4`, `H16`, `H64`, `Had163`, `kron4x16`, `fwhtStageN/4/16/64`, `rm14Codeword`, `inBW16`, `inBW16_4`, `blockCongruent64`, `witnessTier1/2/3`, `witnessHad163`, `H4_perturbed` are all bug-free (I hand-verified the Had163 bitmasks, the non-symmetry witness (1,9), the non-involutivity witness (1,1)=24≠64, the mode-9 peak/cap, and the perturbed-H4 witness values).

| Section | # | Theorems | Status | Notes |
|---|---|---|---|---|
| §1 sum algebra | 1–18 | `sumRange_*`, `sumFin_*` | ✓ | `sumRange_swap/split/single` correct |
| §2 matrix/Kron | 19–32 | `matVec_*`, `dot_*`, `kron4x16_*` | ✓ | `kron4x16_mul` factorization exact |
| §3 base 4×4/16×16 | 33–44 | `H4/H16/Had163/I4` orthog + non-sym/invol | ✓ | witness (1,9),(1,1) verified |
| §4 64D Kronecker | 45–68 | `H4_kron_H16_eq_H64`, orthog, ±1 entries | ✓ | `H4_kron_Had163_ne_H64` witness (9,1) verified |
| §5 Cooley–Tukey | 69–74 | `fwht4/16/64` = matVec, involutive | ✓ | block/bit-stage split correct |
| §6 Walsh coherence | 75–77 | cross-coherence, mode-9 peak/cap | ✓ | see P2-3 (docstring dep) |
| §7 BW16 invariance | 78–91 | closure, `H16_automorphism_BW16`, blockwise/sublattice | ✓ | `D16` expansion & doubly-even RM closure correct |
| §8 3-tier obstruction | 92–97 | witnesses + integrality/RM14/D16-parity breaks | ✓ | non-vacuous, witnesses proved `∈ inBW16_4` |
| §9 Had163 + R5 | 98–102 | `witnessHad163`, Had163 breaks BW16, perturbed-H4 | ✓ | R5 controls genuinely negate |

Axiom hygiene: no forbidden tokens in source; the *reported* 3/12/87 split is unverifiable read-only (see P1-1).

---

## 4. Numerical & Report Parity Matrix

**Exact-ℚ oracle (`verify_h4_had16_lift.py:72–509`) — all match `results.json:771–799`:** `bw16_int_det_exact=4096`, `q16_unimodular_on_bw16_det=1`, `had163_div4_breaks_bw16_unimodular=true`, tier1 entry0=4, tier2=`not_in_RM14`, tier3=`odd_D16_parity`, Walsh cross-coherence max=8, mode9 peaks 16/8. CVP (`:597–619`, `:806–894`) is mathematically correct (32 cosets, D16 parity flip to second-nearest, exact-Q optimality `64/64`). BF16 probe (`:515–578`) — round-to-nearest-even bf16 cast and all dyadic-zero + irrational controls correct.

| REPORT § | Verdict vs `results.json` |
|---|---|
| §2 BF16 table (`REPORT.md:73–82`) | ✓ exact — `3.777e-05/2.136e-04/6.042e-04` and `9.709e-04/1.714e-03/1.944e-02` match lines 759–768 |
| §2 CVP/automorphism (`REPORT.md:62–70`) | ✓ exact — `64/32/256/64` counts, `1.110e-15`, `0.374301/0.336775/0.321354` match lines 4–7, 9–17 |
| §3.1 (`REPORT.md:92–107`) | ✓ all 11 arms × 6 metrics match; closure `99.504%`, drift `-16.753%`/`4/5` match lines 357–371 |
| §3.2 (`REPORT.md:111–126`) | ✓ all match; closure `96.666%`, drift `-4.132%`/`2/5` match lines 530–544 |
| §3.3 (`REPORT.md:130–142`) | ✓ all match (report correctly relabels "MSE"; see P2-4) |
| §3.4 (`REPORT.md:146–153`) | ✓ all match; `+3.679 dB` and `-65.370%`/`5/5` match lines 703–717 |
| §4 kill gate (`REPORT.md:159–167`) | ✓ `99.504/96.666`, `0.01092≤0.01311`, `0.01685≤0.01757`, pooled `0.01388≤0.01534`/`-9.525%`, `98.085%` all match lines 801–828; fail-closed, un-gamed |
| §5 gates (`REPORT.md:180–184`) | ⚠ full-5-seed SHA `5a23fd…` ✓ (line 770), RSS `53.637`/`2.4017s` ✓ (lines 833–835); **all other §5 items unverifiable (see P1-1/P1-2)** |

**Derived values independently re-computed:** pooled closure `0.5·(0.995043+0.966658)=98.085%` ✓; pooled drift `0.5·(0.010917+0.016847)=0.013882` vs `0.5·(0.013114+0.017573)=0.015344`, rel `−9.525%` ✓; Walsh `+3.679 dB` = `21.164282−17.485283` ✓; `−65.370%` = `(0.007568−0.021855)/0.021855` ✓.

No rounding discrepancy, sign/formula mismatch, or omitted-caveat error was found among the claims that have a backing artifact.
