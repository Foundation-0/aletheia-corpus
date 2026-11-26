# Cross-Architecture External Delta Audit Report — `AUDIT-CONTINUUM-PR9-R2-EXT` (`Foundation-0/continuum#9` Round-2 `@ 074feba8`)

- **Audit ID / Queue Item:** `AUDIT-CONTINUUM-PR9-R2-EXT` (`#3785`, `#3787`)
- **Repository / Commit:** `Foundation-0/continuum` (`isPrivate == false`), branch `feat/cross-civilizational-periodic-table-of-invariants` @ `074feba8a29719bd76a80da348670a9b106b443e` (`+1` DCO commit over `73ebf5bfc209be1670023d3e7e3dcce02a8559b9`)
- **Timestamp (UTC):** `2026-11-26T13:38:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet --tools "" --permission-mode plan`) across chunked verbatim `HEAD~1..HEAD` diffs (`Part 1`, `Part 2`: `verify_periodic_table_invariants.py`; `Part 3`: `test_periodic_table_invariants.py` + `README.md`) -> **`NEEDS-FIX`**
  2. `hermes v0.23.4` (`chat --oneshot -Q --yolo --ignore-rules --query-file`, `tencent/hy4-flash:free`) on `Part 3` (`test_periodic_table_invariants.py` + `README.md`) -> **`NEEDS-FIX`**
  3. **Direct Router Verification:** Live `git merge-tree --write-tree origin/main HEAD` (`RC=0`), 5-file SHA-256 verification, `verify_periodic_table_invariants.py --check` (`PASS CONTINUUM_PERIODIC_TABLE_INVARIANTS result_sha256=e0f6d0d3a05a400251640a1b201a4e5669a4557e5e7aaba1a4609dcef56487d1`), `test_periodic_table_invariants.py`, planted `C1` tamper (`RC=1` fail-closed), `aletheia mutate verify_periodic_table_invariants.py --work-root . --add-cwd` (`278/278 = 100.0%` KILLED, `0` survived), and `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` (`passed: True`, `0` findings).

---

## 1. Overall Verdict: **NEEDS-FIX** — B1/B2 provenance registry removed and F1/F2/F6 largely improved, but F5 (`build_periodic_table_from_pillars`), real-artifact test regression, and two remaining F1 tautologies block PASS

### Verified Progress Since Round 1
- `PROVENANCE_DIGESTS` and unbound external 64-hex digests are completely eliminated (`verification_scope = IN_MODULE_EXACT`).
- `verify_committed_artifacts` checks disk files fail-closed (`C1` tampered table exited `RC=1` in `/dev/shm` reproduction).
- F1/F6 repairs verified across Madhava $R_1..R_3$, Al-Biruni stereographic/Cayley lifts, Zu `355/113`, Kemeny–Snell Markov lumpability defects, Rhind `2/17` vs `5/21` greedy Sylvester, $SO(3)$ / $\mathfrak{so}(3)$ `C3`, and certified Sylvester inertia (`(4,4,0)` vs `(7,0,1)`).
- `aletheia mutate` killed `278 / 278` (`100.0%`, `0` survived, `truncated: False`) against `test_periodic_table_invariants.py`; `audit-check` passed with `0` findings.

### Blocking / Actionable Findings Requiring Repair

1. **HIGH — Programmatic `morphism_grade` binding (`F5`) remains cosmetic in `build_periodic_table_from_pillars`:**
   - Directly verified in `/dev/shm/cr_continuum9/periodic-table-invariants/verify_periodic_table_invariants.py:1592-1621`: `iso_ev`, `obstr_ev`, `noncong_ev`, and `shared_ev` are still hand-typed boolean constant dicts passed into `_make_entry(...)` rather than derived dynamically from live `h1` / `h2` / `h3` computation outputs (for instance, `PT-05` keeps `iso_ev` regardless of computed bijection sample pass counts).
   - Several row metrics/prose literals (`PT-03` hardcoded `{"greedy_2_17": [9, 153], "greedy_5_21": [5, 27, 945]}` at `:1655`; `PT-06` `49/49 exact (n=2..50)`; `PT-07` literal bit counts; `PT-12` tamper wording) are also hardcoded inside `build_periodic_table_from_pillars` instead of read from `h1`/`h3` certificate fields.
   - **Required fix:** Derive each row's `evidence` flags and metrics directly from live pillar outputs (`h1`, `h2`, `h3`) so tampering/degrading a pillar check flips the evidence dict and grade.

2. **HIGH (Independently flagged by BOTH external reviewers on `Part 3`) — Test suite deleted on-disk validation of the real shipped JSON artifacts:**
   - Verified in `git diff HEAD~1 -- periodic-table-invariants/test_periodic_table_invariants.py`: the block loading `here = Path(__file__).resolve().parent` (`periodic_table_certificate.json`, `periodic_table_of_invariants.json`) and checking the committed repository artifacts against live output was removed, leaving only tempdir checks (`--artifact-dir td`). Deleting or staling the committed JSON files on disk would no longer fail `test_periodic_table_invariants.py`.
   - **Required fix:** Restore a positive test executing `verify_committed_artifacts(Path(__file__).resolve().parent, cert, table)` / `main(["--check"])` against the shipped files alongside the tempdir `C1..C10` controls (plus restore the dropped `cert_forged_extra` test or prove byte-exact schema enforcement, and add a rehashed forged JSON disk test).

3. **MEDIUM — Two residual tautological / definitional checks (`F1`):**
   - `pont_beta_sq_h12_q` (`verify_periodic_table_invariants.py:870-878`): computes `unbiased_bin_var = Fraction(m_bins, m_bins - 1) * var_bin * (ONE - Fraction(1, m_bins))` and divides by `var_bin = Fraction(1, bin_n)`, which simplifies algebraically to `1` identically for every valid `(bin_n, total_l)`. Replace with an explicit finite-sample estimator or label explicitly as an algebraic identity check.
   - `bamana_even_judge` / `bamana_a16_exact`: checks parity-regrouping identities (`parity(wr ^ wl) == 0` identically for all `16`-bit words) rather than building the `5x16` SECDED parity-check matrix `H` and verifying distinct nonzero `16` single-bit syndromes, nonzero/non-colliding `120` 2-bit syndromes, and minimum distance `4`.

4. **MEDIUM — AST zero-float guard & negative tests (`F3`/`F4`) + scope wording (`PT-05`, `PT-12`):**
   - Strengthen both the AST guard and negative snippets in `test_periodic_table_invariants.py` for negative-exponent powers (`2 ** -1`, `pow(2, -1)` returning `float`), `AugAssign` (`/=` if applicable), import aliases (`from fractions import Fraction as F`, `import math as m`), `Fraction.from_float` / non-constant `Fraction(var)`, and `1j` / `complex` literals; load disk JSON via `parse_float` / `parse_constant` rejection before canonicalization; check `type(x) in (int, Fraction)` at pillar boundaries rather than only on stringified final dicts.
   - Clarify `PT-05` (`EXACT_ISOMORPHISM` only onto the compatible CRT subgroup, not full product, and check exhaustively or state sample scope) and `PT-12` $\beta_1 = 12$ graph edge/vertex definition cleanly.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_periodic_table_invariants.py --check` (`-I -B`) | **`PASS`** (`result_sha256=e0f6d0d3a05a400251640a1b201a4e5669a4557e5e7aaba1a4609dcef56487d1`) |
| `test_periodic_table_invariants.py` (`-I -B`) | **`PASS`** (`RC=0`) |
| `aletheia mutate --work-root . --add-cwd` | **`278 / 278 = 100.0%` KILLED** (`0` survived, `truncated: False`) |
| `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** (`0` findings, `r4_scripts_passed: 1`) |
| Live `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** |
| Planted `C1` disk tamper repro (`/dev/shm`) | **`RC=1` fail-closed** |

- **Reviewed 5-File SHA-256s (`074feba8`):**
  - `periodic-table-invariants/README.md`: `9d018535c91015ebbb28f6f50e04457555d345ab5643aaa9412672a0e6bb0eb6`
  - `periodic-table-invariants/verify_periodic_table_invariants.py`: `52fa93b71974c28fc4db58157b2e4efbc2c5722e1c13d40a6338c947a78028bd`
  - `periodic-table-invariants/test_periodic_table_invariants.py`: `3f63e5a54482446f2a0e1069da3d72b35f040bb3ac3d3ac274faab974c2095c0`
  - `periodic-table-invariants/periodic_table_certificate.json`: `8795237aa4d14afaa13b78c6eb241b5a5fde6bd641f87be97a02f5514dbdf875`
  - `periodic-table-invariants/periodic_table_of_invariants.json`: `8c744c1d56720fd4555dcc950d8eb684d44acac4870020c13495adff7105fa31`
