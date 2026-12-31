# Seal Report: OPUS-65C Final Hardening

Date: 2026-12-30.  Scope: five targeted repairs (B1.1, B1.2, B1.3, W3, B4/W1/W9) on top of the
independently re-audited OPUS-65B baseline.  No mathematical theorem, constant, or bound was touched.

## Repairs applied

1. **B1.1 — Post-loop spectral consumption ledger** (`obstruction`): both generic spectrum loops
   (even/odd) now maintain a `consumed` ledger appended inside the loop body.  A `try/finally`
   guard with a `survival` flag raises `CoverageError` on any early exit claiming exclusion before
   all spectra are tested.  Post-loop `verify_consumption` checks exact ordered equality with the
   certified list, distinctness, and `exact_cover` bijection.  Pre-loop `covered != expected`
   catches a truncated `exact_cover` return.

2. **B1.2 — Execution ledger in dispatch** (`main`): `executed_names` is populated only when a
   check completes.  Before PASS, count, distinctness, and exact order are verified against
   `EXPECTED_CHECKS`.  JSON (`"executed"` field) and text summaries report `len(executed_names)`.

3. **B1.3 — Generic kappa wrapper verification** (`kappa_one_dimension_30`): each spectrum now
   also checks `kappa_three(n, m, k0, 14 - k0, s) == (branches == (1,))`, so disabling branch 1
   in the generic wrapper fails loudly.

4. **W3 — Strict CLI rejection** (all three scripts): `add_help=False` with explicit `-h`/`--help`
   after `parse_known_args` unknown-token check.  Any unknown token alongside help exits 2.

5. **B4/W1/W9 — Narrowed Greaves Cor. 4.6 comparison** (`MANUSCRIPT.md` ~55, ~219; report):
   equivalence is now stated only for the type C spectra considered here (odd eigenvalues exactly
   −a, c, c+2; positive sign at the simple even eigenvalue).  No general equivalence is claimed.
   Internal tracking IDs removed from all files.

## Verification results

| Gate | Result |
|---|---|
| Verifier checks | 29/29 PASS, 0 fail, 0 stderr |
| Mutants | 153/153 killed, 0 survivors, 0 misattributed |
| New B1.1 mutants (8) | all KILLED at `manifest_guard` |
| New B1.2 mutant (1) | KILLED at `manifest_guard` |
| New B1.3 mutant (1) | KILLED at `kappa_one_dimension_30` |
| AST hygiene (3 scripts) | 0 bare asserts, 0 float/complex literals, 0 true divisions, 0 unsafe powers, 0 forbidden names/imports |
| 3x R4 text + JSON | byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error` |
| CLI `--bogus` | exit 2 on all 3 scripts |
| CLI `--bogus --help` | exit 2 on all 3 scripts |
| CLI `-h --bad` | exit 2 on all 3 scripts |
| CLI clean `--help` / `-h` | exit 0 on all 3 scripts |
| `run_r4.py --check` | R4 PASS, receipt=current |
| `sha256sum -c SHA256SUMS.txt` | 6/6 OK |
| Read-only mutation run | 0 files written, no `__pycache__` |
| Rejected CLI probes in R4 | 15 (was 9; added `--bogus --help` and `-h --bad` per script) |
