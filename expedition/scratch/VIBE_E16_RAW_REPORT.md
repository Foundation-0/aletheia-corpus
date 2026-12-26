All 12 files have now been read in full. Here is the audit report.

# Adversarial Audit Report — `studies/caelis-sleep-resolvent`

## 1. Verdict

**PASS_WITH_NITS**

## 2. Executive Summary

- The Lean 4.36.0 setup is genuinely Pure-`Init`: `lean-toolchain` pins `leanprover/lean4:v4.36.0`, `lake-manifest.json` has `"packages": []`, and `lakefile.toml` declares only the two local libs. No `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`/`extern`/`macro`/`elab` tokens appear anywhere in the 4,507-line proof file (and `check.sh:20-97` independently re-scans comment-stripped sources for exactly these, with split-string regex evasion covered).
- All theorem statements inspected are non-vacuous: positivity/weight/nonzero guards are explicit (`hl : 0 ≤ l`, `hd : 0 < D`, `hw : Weights N w`, `Nonzero d u`), and the polynomial certificates are discharged by `decide +kernel` (kernel replay, not `native_decide`), with `maxHeartbeats` raised but no soundness-relevant options.
- The Python verifier is pure `int`/`Fraction` with fail-closed `require()` exceptions (zero bare `assert`, zero float constants, zero inexact imports — all machine-enforced by `check.sh:73-97`), and its 88 mutants are genuine single-site semantic mutations (sign flips, formula swaps, guard inversions) routed by `mutant_id`, with a pre/post control-equality check.
- The C11 verifier is a real arbitrary-precision rational engine (chunked-slab arena bignum, bitwise long division, Euclid gcd, canonical `Rat`), emits `certificate.json` programmatically with sorted keys, and its arithmetic paths I traced show explicit overflow guards (`SIZE_MAX` checks, `INT_MAX <= INT64_MAX` static assert, no `__int128`).
- `check.sh` is a faithful five-stage harness (`set -euo pipefail`, trap cleanup, byte-identical `cmp` parity in 3 Python modes + 2 C builds, hardcoded 234/357/594 inventory cross-checked against the *elaborated* environment, `leanchecker --fresh`), and the CI workflow pins actions by SHA, sets `permissions: contents: read`, `persist-credentials: false`, and SHA-256-verifies the Lean tarball.

## 3. Blockers

None.

## 4. Nits / Non-Blocking Observations

- `CaelisSleepResolvent.lean` uses bare `decEq` in ~6 proofs (e.g. `pd_cancel`, `solve_cancel`, `solution_symmetry`, `psd_rank_factor`, `distortion_sharp`, `product_energy_zero`). Whether root `decEq` drags in `Classical.choice` is exactly what stage 5 of `check.sh` (`collectAxioms` env-wide audit + `#print axioms` on all 357 constants + `leanchecker --fresh`) is designed to catch and reject; I could not execute Lean in this read-only audit, so the zero-axiom claim for those specific proofs rests on that harness stage, which is internally consistent and CI-enforced.
- `src/caelis_sleep_resolvent_cert.c`: `emit_json` uses `fputs(...)` without checking return values in several places (only `fprintf` paths call `die_fatal`); harmless in practice since `ferror(fp)` is checked after emission, but inconsistent error handling.
- `python/verify_caelis_sleep_resolvent.py:8` and the C header comment say "Cnidarian bond-Laplacian", while `README.md` and the Lean comments attribute the bond-Laplacian law to Elmeligy, Pashine & Schwarz (`arXiv:2611.22070`); "Cnidarian" is an unexplained lineage name — prose-only oddity.
- README/check.sh headline counts (234 / 357 / 594 / 88) are not independently recountable by pure file reading (they are regex/elaboration-derived), but `check.sh:196-262` cross-validates them against the live elaborated environment and hard-fails on mismatch, and `VerifyAxioms.lean` indeed contains exactly 357 `#print axioms` lines (358 lines minus the import), matching the claimed 357.
- The C `--bench` path is float-based by design; the README correctly disclaims it as single-host reference timing, and it is disjoint from the exact certificate path.

## 5. Audit Matrix

| Area | Result | Evidence |
|---|---|---|
| 1. Lean soundness / non-vacuity / axiom hygiene | PASS (harness-enforced zero-axiom; no banned constructs found in full read; guards present on all families) | `lean/lean-toolchain:1`, `lean/lake-manifest.json:3` (`"packages": []`), `lean/lakefile.toml:1-9`, `CaelisSleepResolvent.lean` (full 4507 lines; `decide +kernel` certificates, e.g. lines ~1130-1145; guards e.g. `dim_ceiling`, `leverage_strict_upper`, `solvesPos3/4`), `VerifyAxioms.lean:1-358` (357 `#print axioms`), `check.sh:20-97` hygiene regex, `check.sh:163-262` env audit |
| 2. Python exact verification | PASS — pure `int`/`Fraction`, fail-closed `require`, zero asserts/floats, certificate computed not copied, mutants genuine | `verify_caelis_sleep_resolvent.py:24-30` (`require`), `:38-44` (`frac_str` rejects non-Fraction), mutant sites `:163-260`, `:270-330`, `:380-470`, `:520-610`, `build_certificate` `:1022-1050`, `check.sh:73-97` AST scan, `check.sh:99-113` 3-mode runs |
| 3. Strict ISO C11 verifier | PASS — standard headers only, `_Static_assert(INT_MAX <= INT64_MAX)`, no `__int128`, bignum overflow/div-by-zero guarded, JSON genuinely computed | `caelis_sleep_resolvent_cert.c:9-20`, `:26-30`, `bi_divmod_abs` die-on-zero `:427`, overflow checks `:247-250`, `:330-334`, `rat_norm` den>0 `:648-650`, `emit_json` `:2270-2320`, `main` `:2700-2735`, `check.sh:115-133` `-std=c11 -Wall -Wextra -Werror -pedantic` + ASan/UBSan + `cmp` parity |
| 4. Harness / mutation suite / CI | PASS — `set -euo pipefail`, trap cleanup, 88/88 enforced fail-closed in both Python and C, counts cross-checked vs elaboration, workflow SHA-pinned with minimal permissions and verified toolchain download | `check.sh:1-7`, `:99-160`, `:163-262`, `:263-266`; Python `MUTANTS_TOTAL=88` + survivor check `:1037-1040`; C `run_full_cert` `:2470-2497`; `.github/workflows/verify-caelis-sleep-resolvent.yml:17-19`, `:28-33`, `:36-53` |
| 5. Attribution / hygiene / prose | PASS — prior art cited (El Alaoui & Mahoney 2015; `arXiv:2611.22070`; Fachechi et al. `arXiv:1810.12217`; Stojnic `arXiv:2612.07754`; Pimentel 2016; Raccuglia 2019), scope boundaries explicit, no leaked paths/IDs/secrets (machine-scanned) | `README.md:50-53`; `check.sh:14-16, 62-70` path/credential regexes; nits: "Cnidarian" naming (Python docstring vs README), unchecked `fputs` in C emitter |