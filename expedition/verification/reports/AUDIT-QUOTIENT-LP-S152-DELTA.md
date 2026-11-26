# External & Deterministic Delta-1 Audit Report — `AUDIT-QUOTIENT-LP-S152-DELTA`

- **Audit ID / Queue Item:** `AUDIT-QUOTIENT-LP-S152-DELTA` (`#4009`)
- **Repository / Branch / Commit:** `publish/quotient-lp-bounds-timecut-duality` (`feat/cleanroom-timecut-lp-duality-lean4`, `HEAD = 64abde7b97e9c6984522fe53e2c128539255be78`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T17:49:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via `claude 2.1.332` (`--strict-mcp-config --tools "" --permission-mode dontAsk --permission-prompts none --effort low --max-turns 1`, `timecut_duality/README.md` vs `CleanRoomTimeCutDuality.lean` -> `NEEDS-FIX`: `3` MED, `4` LOW) paired with direct code/Lean inspection, `aletheia audit-check --lean-audit`, `3× -I` isolated verifier parity, R5 unit suite, `aletheia mutate`, AST bypass probes, and CLI `--check` tamper probes in an isolated `--shared` `/dev/shm` clone (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`9` Files)

| File | SHA-256 |
|---|---|
| `timecut_duality/README.md` | `31e31bc0e3987ecdfec09393123fc0ee31a71d2c428f009308226853a0ec58bd` |
| `timecut_duality/lean/AxiomAudit.lean` | `67bf4fd74ead82790d2072b68f81b7e5a801a2bc1fed70c336d8d29ee26ddf04` |
| `timecut_duality/lean/CleanRoomTimeCutDuality.lean` | `3db80f750309d45508ccd32c878ec81e75b6804547c5f1067fc9b585a103afec` |
| `timecut_duality/lean/lake-manifest.json` | `6b8f8f994fad868af7aebe620a2431332757369d66d84988a6b592b1c1b08edc` |
| `timecut_duality/lean/lakefile.toml` | `73f9d0f11938a8bcd6c303c9f6c5f2f4f3b35f326c3030c5939587ca965f2e09` |
| `timecut_duality/lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `timecut_duality/test_timecut_duality_r5.py` | `7e11e66537d2e90efec722f7e65fac2f848d8eb0807060111de15991bce3d8a7` |
| `timecut_duality/timecut_duality_certificate.json` | `6ec0eb9827e2f2ae7202ebc56e58a41ee740a1ace4a009c1ed29d72faee27d22` |
| `timecut_duality/verify_timecut_duality.py` | `834cb0145aef57439427f2fde8da5f24c8ce9572749b71489263b5227d7bb80c` |

---

## 2. Deterministic & Mutation Gate Results

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_timecut_duality.py --check` produced bit-identical stdout (`SHA-256 = 0238416eb30664da14a877f26d27b697df5690480ba3c3915801671494065cae`).
- **Tests (`python3 -I -B timecut_duality/test_timecut_duality_r5.py`):** `Ran 11 tests in 3.931s — OK`.
- **Hygiene & Lean/Safety Scan (`aletheia audit-check timecut_duality --lean-audit --allow-project-import CleanRoomTimeCutDuality --safety-scan`):** `PASS` (`leak_count = 0`, `lean_findings_count = 0`, `safety_findings_count = 0`).
- **Mutation Testing (`aletheia mutate`, both default AND `--guards require_ok`):** `223 / 223` killed (`survived = 0`, `null_mutant = passed`, `truncated = false` on both runs).

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (MED): `README.md` Overstates Lean Scope vs `CleanRoomTimeCutDuality.lean`
- **Locations:** `timecut_duality/README.md`; `timecut_duality/lean/CleanRoomTimeCutDuality.lean:321, :375, :547, :554`
- **Details (`claude 2.1.332` + direct Lean theorem inspection):**
  1. **Laminar baseline `T_N` definition:** `README.md` defines `T_N` as the optimum when active intervals are laminar (meaning laminar-supported LP solutions, possibly fractional), whereas `universal_laminar_tree_upper_bound` (`CleanRoomTimeCutDuality.lean:321`) and `cleanRoomPrimal18_beats_every_laminar_tree` (`:375`) bound only integral binary `IntervalTree`s (`treeSize t <= 20`). Either qualify `T_N` explicitly as the binary `IntervalTree` optimum or formalize general laminar LP equivalence.
  2. **`eight_bank_diophantine_sublinearity` mismatch:** `README.md` claims a `[48, 304]` bit-length ratio window tightening below `150` at `k = 24` (with naive 2-bank exceeding `10^16` per row), whereas `eight_bank_diophantine_sublinearity` (`:554-556`) proves only `10 ^ 3 < 2 ^ 10 /\ 9 * (10 ^ 6) < 2 ^ 24 /\ 2 ^ 24 < 2 * (10 ^ 24)` (and the docstring `:553` mentions `10^3 < 2^10 < 10^4`, which is absent from the theorem). Label the `[48, 304]` envelope Python-only or align theorem/docstring naming.
  3. **Unlabeled Python-only results:** `README.md` should explicitly distinguish Lean-backed theorems from Python exact-Q checks for `N_min = 18` (`P_N = T_N` on `2..17`), dyadic `P_{2^d} = d * 2^{d-1}`, `D_19 = 38`, `P_20 = 122/3`, dual coverage across all `2 <= N <= 20`, primal-side balanced-core dominance, clause irredundancy, the `71` crossing pairs, `F_2` rank, and `laminarTreeOpt N` exactness for `N != 18` (table lookup vs `N = 18` witness).

### Finding 2 (MED): `verify_pure_q_source_ast` Bypass Vectors
- **Location:** `timecut_duality/verify_timecut_duality.py` (`verify_pure_q_source_ast`)
- **Live Reproduction:** While `1 // 2` and `f'{1:.3f}'` are blocked (`ValueError`), the AST gate still returned `ALLOWED -> None` on:
  - `[fractions.Fraction][0]('0.5')` (`list_frac` subscripted reference)
  - `(1).__getattribute__('__truediv__')(2)` (`dunder_getattribute`)
  - `(1).real` (`int_real`)
  (Note: `verify_timecut_duality.py` also reads Lean files with `lake_bin` if `--live-lean` is run; `validate_lakefile_toml` should also reject any `lakefile.lean` if present alongside `lakefile.toml`.)

### Finding 3 (MED): Unhandled `ValueError` Tracebacks (`RC=1`) on `--check` Tamper Paths
- **Location:** `timecut_duality/verify_timecut_duality.py:1526-1590` (`check_certificate_file`, `main`)
- **Live Reproduction:** `main()` does not wrap `check_certificate_file` / `validate_certificate` / `build_certificate` in a structured error handler. Symlinked certificate JSON, `4400`-digit integer JSON tamper, and `[[require]]` in `lakefile.toml` all crashed with unhandled Python `ValueError` tracebacks (`RC=1`) rather than clean structured error reporting (`RC=2`).
