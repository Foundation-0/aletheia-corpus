# Promotion Receipt: `Foundation-0/math0` PR #79 (`776` Pure-`Init` Lean `4.36.0` Theorems)

- **Repository:** `Foundation-0/math0` (`isPrivate = false`, default branch `main`, CodeQL default-setup `not-configured`)
- **Branch & Commit:** `feat/dec05-pure-init-breakthroughs` @ `b8d44b989ac513c6faa5679ff229dcee58119f20` (branched cleanly off up-to-date `main` `df559baf3167`, `git merge-tree` clean vs. `origin/main`, PR `#78`, and PR `#76`)
- **PR URL:** https://github.com/Foundation-0/math0/pull/79 (`[BLINDED PASS]`)
- **Breakthrough Tracker Issue Update:** https://github.com/Foundation-0/math0/issues/54#issuecomment-7452217794

## Promoted Packages (`776/776` Pure-`Init` Lean `4.36.0` Theorems)

1. **`packages/sum-or-gap-ulas18-lean/` (`331` theorems: `27 []`, `118 [propext]`, `186 [propext, Quot.sound]`, `0` disallowed axioms)**
   - Source: `dec05-sum-or-gap-lean` (`BLINDED_PASS 0|0` in `AUDIT_ASTRA_SUM_OR_GAP_DEC05.md`)
   - `SumOrGap.lean` (`204` theorems): disproves Find et al. (`arXiv:1304.0513`) Q1 for all primes `q >= 154` via Watson's `5x5` `rank_SUM(B) = 5` proof and an `N1` `24`-rectangle disjoint partition of `B ⊗ B` with `|P| + |Q| = 89 + 65 = 154 < 157` (cutting wire overhead by `3N` and enlarging the `q = 157` gaps fourfold to `99,228 = 4N` unequal / `2,461,548,996 = 4N^2` equal-size). Main `gap_{SUM/OR}(n) = n^{1-o(1)}` conjecture remains open.
   - `UlasStern18.lean` (`127` theorems): unconditional `k = 18` refutation of eventual monotonicity in Ulas (`arXiv:1909.10844`) Conjecture 4.2 for all `n >= 4` at `tA = -4/5 < tB = -2/3` with sharp threshold at `n = 3`.
   - `VerifyAxioms.lean` (`331/331` exact parity with `axioms_manifest.txt`, renamed from `axioms.log` so `.gitignore` `*.log` does not ignore it), `leanchecker --fresh RC=0` across `SumOrGap`, `UlasStern18`, `VerifyAxioms`.
   - `3x -I` bit-exact Python scripts (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts, `0` floats):
     - `verify_sum_or_gap.py` (`8/8` R5, sha256 `67c3220b3cdd1fe875c283039965d1a98c3e725d13dcce89d6f421697b85d71f`)
     - `verify_ulas_stern18.py` (`6/6` R5, sha256 `c308347da0cb3183e1aba5ef02f3409a8131c525ddcb53225443a51ed4e00be7`)
     - `verify_lean_axioms_coverage.py` (`4/4` R5, exact `--live-lean` parity against `axioms_manifest.txt`)

2. **`packages/open-math-lifts-lean/` (`277/277` literal `[]` theorems, `40/40` locked signatures)**
   - Source: `astra_lean_sprint_dec05/OpenMathLifts.lean` (`BLINDED_PASS 0|0` in `AUDIT_ASTRA_LEAN_SPRINT_DEC05.md`)
   - Families A (`1606.05050` §7 `NCRing` & one-sided shifts), B (`1208.2920` §5 Q2 `n = 2m(2m+1)` rank-`4m` factorization), C (OEIS `A061313`, Stern–Brocot `SL_2(Z)`, Hirzebruch CF & Zabolotskii theorem, `n = 1` boundary), and D (ECCC TR05-023 tournament volume bound & circulant attainment).
   - `VerifyAxioms.lean` (`277/277` literal `[]`), `leanchecker --fresh RC=0` across `OpenMathLifts`, `VerifyAxioms`.
   - `verify_open_math_lifts.py` (`40/40` `locked_signatures.json` checks, exact-`Z/Q` cross-checks, `4/4` R5, `3x -I` bit-exact sha256 `518fcd9cab984980da0c67290b1ffb26203ae7b973c899f4c213486e4739a7cf`, `0` bare asserts, `0` floats).

3. **`packages/f4-octonion-cert-lean/` (`168/168` literal `[]` theorems)**
   - Source: `astra-ws-wave2/w5_f4_holosphere/F4OctonionCert.lean` (`BLINDED_PASS 0|0` in `AUDIT_ASTRA_WS_WAVE2_DEC05.md`)
   - Octonion alternativity, composition norm, `Jacobi(e2,e1,e4) = -12 e7`, `End_{O_L}(O) = R I_8`, universal diagonal × arbitrary `J3(O)` Jordanator vanishing (corroborated by `30` dense rational pairs in Python; full Albert theorem not formalized) vs. `J4(O)` `(2,4) = -1/2 e6`, `(4,2) = +1/2 e6`, and `W(F4)` / `W(B4)` / traceless `J3(O)_0` (`S3`, `S3 x Z2`) invariants.
   - `VerifyAxioms.lean` (`168/168` literal `[]`), `leanchecker --fresh RC=0` across `F4OctonionCert`, `VerifyAxioms`.
   - `f4_octonion_verify.py` (`6/6` R5, `0` floats, `0` bare asserts, `3x -I` bit-exact sha256 `a8aeb4cab3f73ea7927d2cd4ced0da6693f122a2b4e0204791a2254a86f26177`) & `test_f4_octonion_verify.py` (`9/9` unit tests `OK` across `-I -B`, `-I -O -B`, `-I -B -W error`).

## Existing `main` Package Note & Repo Hygiene

- Existing package on `main`: `packages/strassen-spectrum-dsi/` verified in isolated temp copy (`lake build` `14` jobs `RC=0`, `292/292` `VerifyAxioms`, `0` disallowed axioms, `leanchecker --fresh StrassenSpectrumDSI RC=0`, `22/22` test groups `OK`). Note: open PR `#78` (`packages/quasimetric-holonomy-universal-jerk/`, `127` declarations) is not yet merged to `main` and stays disjoint from this branch.
- `scripts/check_freeze.py --base origin/main`: `OK: 110 frozen statements unchanged; 110 results use them`.
- Repo cleanliness inside `$HOME/Projects/math0`: `0 .lake/`, `PYCACHE=0`, `ELF=0`, `WEIGHTS=0`, `0` internal IDs/host paths in committed files.
- `aletheia audit-check --safety-scan --include-host-hygiene` (with `--lean-audit --allow-project-import ...` on packages): `PASS` (`0` findings) on all `3` new packages (`12`, `9`, `9` files) and all `3` CI workflows (`.github/workflows/sum-or-gap-ulas18-ci.yml`, `.github/workflows/open-math-lifts-ci.yml`, `.github/workflows/f4-octonion-cert-ci.yml`).
- Mandatory `apros` (`SOP-24`) pass applied to all `3` package `README.md`s, PR `#79` body, and Issue `#54` update.
