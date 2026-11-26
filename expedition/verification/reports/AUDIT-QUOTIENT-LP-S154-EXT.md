# Cross-Architecture External Audit Report — `AUDIT-QUOTIENT-LP-S154-EXT` (`Foundation-0/quotient-lp-bounds @ bf345344`)

- **Audit ID / Queue Item:** `AUDIT-QUOTIENT-LP-S154-EXT` (`#3833`, `#3834`)
- **Repository / Commit:** `Foundation-0/quotient-lp-bounds` (`isPrivate == false`), branch `feat/exact-farkas-delsarte-certificate-bench` @ `bf3453447f92f0ad311ccf480839c86f4e6a1ea6` (`+1` DCO commit off `origin/main @ 4f6ce213bdfeceb1f7346d4bfe30dda56907fb1f`, `7` files, `+2,257`)
- **Timestamp (UTC):** `2026-11-26T14:28:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet`) on `p1a` (`verify_exact_farkas_delsarte.py:1-619`) -> **`NEEDS-FIX`**
  2. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) on `p1a` and `p1b` (`verify_exact_farkas_delsarte.py:1-1238`) -> **`NEEDS-FIX`**
  3. `grok 1.0.92` (`-m grok-4.7-build-fast`) on `p2` (`test_exact_farkas_delsarte_r5.py` + `tests/test_exact_farkas_delsarte_bench.py`) -> **`NEEDS-FIX`**
  4. `hermes v0.23.4` (`chat --oneshot`) on `p3` (`README.md`, `REPORT.md`, `wallclock_benchmark_receipt.json`, `exact_farkas_delsarte_certificate.json`) -> **`NEEDS-FIX`**
  5. **Direct Router Verification + Live Reproductions (`/dev/shm/cr_quotient_lp_s154`):**
     - Verified `HEAD == bf3453447f92f0ad311ccf480839c86f4e6a1ea6` (`PARENT == 4f6ce213bdfeceb1f7346d4bfe30dda56907fb1f`), all `7/7` SHA-256 digests (`#3833`), `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check` bit-identical (`a8088a24b9c3d1aafd809324b7bd2997b124a4b2d678138462b2bbf4fe6063c1`), `--check-bench` bit-identical (`8c3c47f64618801bc52641a1d429d08b0bf8c74448b8ab936dbdb08d8be4c2b2`), `test_exact_farkas_delsarte_r5.py` (`7/7 OK`, `0.874s`), `unittest discover -s tests` (`27/27 OK`, `2.298s`), scoped `aletheia audit-check studies/exact_farkas_delsarte_bench` (`PASS`, `r4_scripts_passed = 2`, `0` findings), `git merge-tree --write-tree origin/main` (`RC=0`), and CRLF raw-byte rejection (`main --check rc=2`).
     - Verified directly in source that `check_certificate_artifact` (`:985-987`) compares raw disk bytes against a fresh live rebuild (NOT circular), `verify_lp_primal_dual_q` (`:517-538`) verifies all $m \times n$ rows/columns, and `README.md` distinguishes verification vs basis-solving cleanly.
     - **Reproduced Live:** Confirmed `check_benchmark_artifact` (`:1147-1192`) is self-referential and accepts forged benchmark receipts (`total_benchmark_ns = 123456789`, `dim = 9999`, `"rogue_nested_note"`), `wallclock_benchmark_receipt.json` component `*_total_ns` sum (`399,466,988 ns`) disagrees with `total_benchmark_ns` (`415,293,989 ns`, `+15,827,001 ns`), `verify_farkas_infeasibility_q` (`:563-587`) accepts ragged matrices (ignoring extra columns) and Python `float`s (`[[0.5], [-0.5]]`), `verify_lp_primal_dual_q` (`:548`) accepts negative `active_cols = [-1]`, `verify_ast_purity` (`:196-244`) returns hardcoded `0`s while missing `(1).__truediv__(2)` / `sys.modules['math']` / aliased `Fraction('1.5')` / `fractions.Fraction(1, 2)`, `is_forbidden_energy_value` (`:171-178`) returns `False` on `'j/tok'`, `'1 j/ tok'`, `'x_nvml_y'`, `'wa\u0000tt'`, `'energy per token'`, and `parse_q_str` (`:109-119`) accepts non-canonical `' 6/2 '` and `'5_0/2'`.

---

## 1. Overall Verdict: **NEEDS-FIX** — Core Delsarte / Farkas / Quotient-LP math and `--check` live-rebuild cert validation are sound, but self-referential benchmark checking, ragged/float/negative-index gaps in pure-$\mathbb{Q}$ helpers, and AST/energy regex bypasses block merge readiness

### Actionable Findings Requiring Repair

1. **HIGH (`H1` — Live Reproduced): Benchmark receipt validation is self-referential & unpinned (`verify_exact_farkas_delsarte.py:1147-1192`):**
   - Unlike `check_certificate_artifact` (`:985-987`), `check_benchmark_artifact` compares `sha256_bytes(raw_bytes) == sha256_bytes(formatted_json_bytes(disk))` (`:1158`) and validates no nested payload keys, `dim` progression `(12, 16, 20)`, `num_vertices == 48`, `num_edges == 240`, `wallclock_budget_ns == WALLCLOCK_BUDGET_NS`, `repeats` match, component `*_total_ns` bounds, or source digest. **Live Reproduced:** Forging `dim = 9999`, `total_benchmark_ns = 123456789`, `fangcheng_total_ns = 1`, and an arbitrary `"rogue_nested_note"` with recomputed hashes passes `check_benchmark_artifact` (`PASSED`).
   - Reported `total_benchmark_ns = 415,293,989` exceeds the sum of all recorded `*_total_ns` components (`399,466,988 ns`) by **`15,827,001 ns` (~3.8%)** without breakdown or accounting.
   - `run_wallclock_benchmark` (`:1074-1097`) precomputes `rev_small` outside the timed region for the direct baseline while `synthesize_quotient_lp_exact` builds adjacency inside the timed region (`slowdown_observed`), discards `verify_linear_residual_q` calls (`:1016, 1019, 1069-1070`), does not cross-check `sol_q_fc == sol_q_naive` or exact `x_j = j + 1`, allows `repeats = 1` with no warm-up / interleaving / min-median spread, and uses monotonic `perf_counter_ns` while `README` describes a CPU benchmark (`process_time_ns`). Also test `check_benchmark_artifact` & `check_certificate_artifact` with nested floats/energy strings and non-`"1/1"` ratio corruptions in R5.

2. **HIGH (`H2` — Live Reproduced): Unchecked Farkas column widths/types, negative index aliasing, & non-exact/non-canonical boundaries (`verify_exact_farkas_delsarte.py:109-120, 446-587`):**
   - `verify_farkas_infeasibility_q` (`:563-587`) sets `n = len(a_mat[0])` without checking `len(row) == n` on remaining rows or checking `isinstance(..., Fraction)` on `a_mat` and `b_vec` (**Live Reproduced:** accepted `[[1, 1], [-1, -1, 99]]` and `[[0.5], [-0.5]]`).
   - `verify_lp_primal_dual_q` (`:548`) indexes `a_mat[r_idx][c_idx]` without `0 <= c_idx < n` (**Live Reproduced:** `active_cols=[-1]` accepted), and `verify_quotient_lp_sparse_q` (`:471-478`) leaves edge endpoints `u, v` and `goals` indices without `0 <= u < num_vertices` range checks plus leaves `mu`, `caps`, and `w` unchecked for `Fraction` type. Also `verify_linear_residual_q` (`:430-444`) returns `None` rather than raising via unified entry-point helpers, and `fangcheng_rank_z` (`:332-363`) / `fangcheng_solve_z` (`:364-397`) omit modulo `divmod` divisibility checks (`% prev_pivot == 0`).
   - `parse_q_str` (`:109-120`) accepts `' 6/2 '`, `'5_0/2'`, `'1/-2'`, and non-ASCII digits (`fmt_q(parse_q_str(text)) == text` should be enforced). Require `verify_retention_gate_q` (`:590-594`) `gain_orig > 0` and exact `retention == 1` (`Fraction(1, 1)`) for pure row/col permutations instead of `Fraction(1, 2)`.

3. **HIGH / MEDIUM (`M1` — Live Reproduced): Pure-$\mathbb{Q}$ AST holes & energy regex blind spots (`verify_exact_farkas_delsarte.py:171-244`):**
   - `verify_ast_purity` (`:196-244`) returns a hardcoded zero dict (`{"ast_div": 0, ...}`) without counting visited nodes, and **Live Reproduced** passes `(1).__truediv__(2)`, `import sys; m = sys.modules['math']`, `from fractions import Fraction as F; x = F('1.5')`, `import fractions; x = fractions.Fraction(1, 2)` without error; also omit `ast.AugAssign` (`**=`), bare `float` name binding, non-const `Fraction(var)` / `time.perf_counter`, and `exec`.
   - `is_forbidden_energy_value` (`:171-178`) returns **`False` (ACCEPTED)** on `'j/tok'`, `'1 j/ tok'`, `'x_nvml_y'`, `'wa\u0000tt'`, and `'energy per token'` (`(?!/\s)` hole + missing underscore/hyphen & control-char strip in values + missing bare `j`/`w` ratio coverage). Normalize values and add nested/multi-pattern R5 controls (plus integer-watt `'45 W'`, `'15 Wh'`, `'5 µW'`).

4. **LOW (`L1` — Hygiene & Exit Contract):**
   - `build_deterministic_certificate` hashes `Path(__file__).read_text()` (so whitespace edits change cert hash into `CERT_LIVE_RECOMPUTE_MISMATCH`), `main()` (`:1232`) catches only `CertVerifyError` (`OSError`/`JSONDecodeError` exit `1` instead of `2`), `--benchmark` can write a receipt exceeding budget before checking, and `check_json_tree_clean` (`:247-273`) should enforce a depth limit so deep JSON yields `CertVerifyError` rather than `RecursionError`.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_exact_farkas_delsarte.py --check exact_farkas_delsarte_certificate.json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`a8088a24b9c3d1aafd809324b7bd2997b124a4b2d678138462b2bbf4fe6063c1`) |
| `verify_exact_farkas_delsarte.py --check-bench wallclock_benchmark_receipt.json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`8c3c47f64618801bc52641a1d429d08b0bf8c74448b8ab936dbdb08d8be4c2b2`) |
| `python3 -I -B studies/exact_farkas_delsarte_bench/test_exact_farkas_delsarte_r5.py` | **`7 / 7 OK`** (`0.874s`) |
| `python3 -B -m unittest discover -s tests -p 'test_*.py' -v` | **`27 / 27 OK`** (`2.298s`) |
| `aletheia audit-check studies/exact_farkas_delsarte_bench --safety-scan --strict-unseeded --scripts verify_exact_farkas_delsarte.py test_exact_farkas_delsarte_r5.py` | **`PASS`** (`passed: True`, `r4_scripts_passed: 2`, `0` findings) |
| Live `git merge-tree --write-tree origin/main` | **`RC=0`** |

- **Reviewed File SHA-256s (`bf3453447f92f0ad311ccf480839c86f4e6a1ea6`):**
  - `studies/exact_farkas_delsarte_bench/README.md`: `59a438fd5029bc368d8590b354fbf30fa42c98ca6ff6ba96d1d50d5960060ec0`
  - `studies/exact_farkas_delsarte_bench/REPORT.md`: `416d424b2035b73e4c9fe9fdd4504c20f8d969d8496fa79a32c4424ce04e255e`
  - `studies/exact_farkas_delsarte_bench/exact_farkas_delsarte_certificate.json`: `6573b0e50bf21681af7c4a378530a9e2cde6ad205299ffadea509b6f5251be2d`
  - `studies/exact_farkas_delsarte_bench/test_exact_farkas_delsarte_r5.py`: `c592e3d6a6c58846a950a32dc1b3f665812fa7e92980ed58abf7c2f7a74f8004`
  - `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py`: `96172e1beb31258a77bbecdd61aa420b3b5ae4ddbc8a7b28449d4e879297969a`
  - `studies/exact_farkas_delsarte_bench/wallclock_benchmark_receipt.json`: `2a9bacf26ab9ae42ff11c6fe468ce284bf6adb871e77547b9a971f5ce10afb1e`
  - `tests/test_exact_farkas_delsarte_bench.py`: `d895ccef1defccee766d2fa8a656ed8b95160c6f8dbf68cbc71d842625e04cfc`
