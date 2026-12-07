Reading API keys from the system keyring (set them as environment variables to skip this)
Settings for model 'zai-glm-5-3-flash-vibe-free' are ignored: no such model is available.
Tool call denied: file_system.bash (Tool execution denied by approval policy)
All 16 files read. Audit complete — here is the report.

# Round-2 Blinded Audit Report — `s245_audit_r2` (KahlerSchurPTKrein)

**Scope reviewed (all files, read-only):** `KahlerSchurPTKrein.lean`, `KahlerSchurPTKrein/{GaussInt,KahlerSchur,SingularAssociator,CholeskyDD,PTKrein}.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `verify_strike2.py`, `test_strike2_r5.py`, `STRIKE2_RECEIPT.md`, `ATTRIBUTION.md`, `LICENSE`.

## VERDICT: PASS

## SEVERITY_COUNTS: Critical 0 | High 0 | Medium 0 | Low 2

---

### Criterion 1 — Lean 4.36.0 Constructive Integrity & Non-Vacuity: PASS
- `lean-toolchain` pins `leanprover/lean4:v4.36.0`; `lake-manifest.json:3` has `"packages": []` (pure Init, zero Mathlib; all `import` lines reference only internal `KahlerSchurPTKrein.*` modules).
- Manual scan of all 7 `.lean` files: zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`. Only kernel-checked `decide` is used (e.g. `KahlerSchur.lean:779`, `CholeskyDD.lean:723,788`, `SingularAssociator.lean:1252-1254`), which is not `native_decide`.
- `VerifyAxioms.lean:12-66` lists exactly 46 `#print axioms` targets (6 + 11 + 8 + 9 + 12), matching the expected count; allowed axioms are only `propext, Quot.sound`.
- No vacuous signatures: every headline theorem carries real hypotheses and a nontrivial conclusion; non-vacuity witnesses exist (`CholeskyDD.lean:723` `nonvacuity_cholesky_dd_4x4`, `CholeskyDD.lean:788` `nonvacuity_herm_cholesky_dd_4x4`, `SingularAssociator.lean:1238` `dark_mode_berry_leakage_witness_4x4`).

### Criterion 2 — Mathematical Exactness & Law-4 Prior-Art Honesty: PASS
- `GaussInt` (GaussInt.lean:14-31), `RatQI` (SingularAssociator.lean:100-360, constructive quotient field, `mul_inv_cancel` proved at :347), `KahlerSchur`, `SingularAssociator` (Banachiewicz defect identity :640, closed-form associator :760, vanishing theorem :826), `CholeskyDD` LDLᵀ soundness (:281 `scaled_ldlt_dd_psd_sound`, :311 `bareiss_ldlt_psd_sound`, :648 `herm_scaled_ldlt_dd_psd_sound`), `PTKrein` all present and non-trivial.
- Novelty honesty is explicit and conservative: receipt §3 tags everything `N0`/`N1`, states "No component is claimed as `N2`", and the code comments disclaim overclaims in-place (`KahlerSchur.lean:579-582` "NOT a strengthening… renamed from `…strengthened_bound`"; `KahlerSchur.lean:757-760` "No Chern number is formalized… renamed from `…chern_one`"; `SingularAssociator.lean:1231-1237` cites Albert 1969 / Ostrowski / Tian / Anderson-Trapp). `ATTRIBUTION.md:9-16` cites Albert (1969), Ostrowski, Crabtree-Haynsworth (1969), Carlson-Haynsworth-Markham (1974), Anderson-Trapp (1975), Tian (2004-2010), Provost-Vallee (1980), Mostafazadeh (2002), Bognár (1974), Bareiss (1968). No overclaiming found.

### Criterion 3 — Python Verifier & R5 Mutation Suite Rigor: PASS
- `verify_strike2.py`: exact `fractions.Fraction`/`QI` arithmetic only; timings via integer `perf_counter_ns` (no floats); zero bare `assert` — all checks go through `require(...)` which raises `VerificationError` (survives `-O`); every gate is an `ok_*` predicate called directly inside `require`.
- R5 negative controls are genuine: R5-1 `verify_strike2.py:826-830` (non-PSD `Z`, `x^T Z x = -2` with `x=(1,0,0,-1)`, DD and LDLᵀ both refuse); R5-2 `:833-838` (Hermitian non-PSD, `x^* M x = -2` with `x=(1,i,0,0)`); R5-3a/3b `:841-846` (range-violating associator input refused; DCZ and vanishing claims refused on the real witness — no tautologies); R5-4/5/6 `:849-858` (broken-PT negative norm, indefinite Kähler, EP2 non-PD).
- `test_strike2_r5.py`: direct refusal tests on every guard, gate-injection over every `require(ok_*(...))` site pinned by `GATE_MANIFEST` (:167-180), plus hygiene/axiom-parser fixture tests; no bare asserts (uses raising `expect`).

### Criterion 4 — Public Hygiene & Licensing: PASS (with Low findings below)
- Clean MIT `LICENSE` (21 lines, standard text); `ATTRIBUTION.md` clean; SPDX headers on all `.lean`/`.py`. No `[REDACTED_SECRET:unix_home_path]`, `$HOME`, or model/vendor names in code files.

---

## Findings

1. **[Low] Internal tracking ID and audit-tool name in receipt file.** `STRIKE2_RECEIPT.md` (filename itself contains `STRIKE2`) and its content references the internal audit tooling: `STRIKE2_RECEIPT.md:15` (`aletheia mutate …`), `STRIKE2_RECEIPT.md:17` (`aletheia audit-check …`), `STRIKE2_RECEIPT.md:122` (`aletheia mutate --max-mutants 0`). The bundle's own scanner (`verify_strike2.py:858-862`) only scans for `STRIKE-2` (hyphenated), so this passes its own gate, but strictly the receipt leaks a tracking ID and tool name into a public artifact.
2. **[Low] Unused/redundant hypotheses, documented but present.** `PTKrein.lean:470` (`_hk` in `ep2_metric_dark_mode_noncongruence`), `PTKrein.lean:300` (`_hInvL` in `ptkrein_schur_functor_preserves_intertwining`), `KahlerSchur.lean:296` (`_hD` in `herm_schur_congruence_cleared`), redundant `hG` in `kahler_dark_mode_split_bound` (`KahlerSchur.lean:592`) and `hD` in `cholesky_dd_psd_sound` (`CholeskyDD.lean:707`). All disclosed in `STRIKE2_RECEIPT.md` §2; no soundness impact.

## PROMOTE_TO_F0_AND_UPSTREAM: YES

The two Low findings are cosmetic (receipt meta-file naming/tooling references; documented unused hypotheses) and do not affect constructive integrity, mathematical exactness, prior-art honesty, or verifier rigor.
