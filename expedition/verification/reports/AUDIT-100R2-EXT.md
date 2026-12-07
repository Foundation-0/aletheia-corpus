# AUDIT-100R2-EXT — External Delta & Adversarial Bypass Audit of `publish/aletheia-rescue-supervision-airlock @ a6f060b3ac78`

- **Report ID:** `AUDIT-100R2-EXT`
- **Date:** 2026-11-25
- **Target:** `publish/aletheia-rescue-supervision-airlock/` (`feat/aletheia-v21-law1b-airlock-otp` at `a6f060b3ac780190b3cbc7a118e13ff13f8e706e`, parent `ad9f2d3b4882`, atop `origin/main @ 214cff654890`)
- **External Collaborator Provenance:** Alibaba Qwen4-Max (`qwen4-max`, Qwen Code CLI `qwen 0.28.4`, Python `3.14.8`, session `7547e79b-1097-4f68-ba17-0abb8d9a9610`, resumed after initial `420s` `--max-wall-time` run cleanly with `--advisor off --approval-mode yolo --exclude-tools edit write_file enter_worktree agent save_memory manage_memory`, CPU-only `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`0` functional bypasses across `A1–A15`; `4` minor doc/wording/environmental nits)

---

## 1. Git, Delta & Static Hygiene Integrity — `PASS`

- **Git Status Pre & Post:** `git status --short` empty before & after (`0` `__pycache__` dirs pre & post, `0` repo mutations).
- **Commit & Diff:** `HEAD == a6f060b3ac780190b3cbc7a118e13ff13f8e706e`; `DCO=1` (`1` `Signed-off-by` trailer); `git diff --shortstat ad9f2d3b4882..a6f060b3ac78` = **`5 files changed, 530 insertions(+), 163 deletions(-)`**:
  - `.github/workflows/aletheia-ci.yml` (`+6`) — adds `python3 -I -O -B -W error -m aletheia mutate aletheia/supervision_airlock.py --test-cmd "python3 -B -m unittest tests.test_supervision_airlock_r5" --work-root . --add-cwd --max-mutants 0`.
  - `aletheia/supervision_airlock.py` (`314` lines diff).
  - `tests/test_supervision_airlock_r5.py` (`311` lines diff).
  - `spec/proposals/SERENDIPITY_AND_UNMERGED_PR_MINING.md` (`16` lines diff).
  - `spec/proposals/TWO_ZONE_AIRLOCK_AND_OTP_SUPERVISION.md` (`46` lines diff).
- **Static AST / Lexical Hygiene:** `0` bare `assert`s in `aletheia/supervision_airlock.py`, `0` runtime Python floats (`8` regex hits are docstrings/error strings/`v2.1`), `0` `AUDIT-105R`/`AUDIT-110R`/`AUDIT-111R` or home-path leaks across all `5` files (and repo-wide for those internal IDs).
- **Mergeability:** `git merge-tree --write-tree HEAD origin/main` = **`RC=0`** (tree `a20d846cdbe9d9c29ef652fa34bef9434b455a81`).

---

## 2. Dynamic Adversarial Bypass Audit (`A1–A15`) — `PASS`

*(Initial probe-harness failure on `A4_positive_64char_boundary` & `A11_falsifier_256_accepted` was traced to the ad-hoc script calling `validate_airlock_envelope` without Zone-A stripping; repaired through `strip_zone_a_to_airlock_envelope`, final probe sweep returned `RC=0, failed=[]`.)*

- **`A1–A4` (`finite_outcome_grammar`):** Cyrillic homoglyphs (`PАSS` U+0410, `РASS` U+0420, `FАIL`) trigger `INVALID_FINITE_OUTCOME_GRAMMAR`; case-fold collisions (`PASS`/`pass`), `65`-char keys, padded keys (`" PAD "`), missing `supports`/`against` polarity, and canonical contradictions (`FAIL:supports`, `Fail:supports`, `PASS:against`) all rejected; `64`-char boundary accepted; adverse outcomes (`VERIFIED` + `BROKEN`) enforce polarity binding (`VERDICT_OUTCOME_CONTRADICTS_PART_E`).
- **`A5/A10/A11` (Social-Leak Blinding & Caps):** `AIRLOCK_SOCIAL_CONTENT_LEAK` blocks leaks in `envelope_id`, `claim_id`, grammar tokens (`CONSENSUS_OK`), `falsifier_predicate`, pinned file IDs, and nested relpaths; `_scan_airlock_leak_keys` blocks nested list/tuple/non-str/case-whitespace leak keys (`FORBIDDEN_LEAK_KEY`); non-interference fails closed (`passed=False, envelope_sha256=None`); `MAX_FALSIFIER_LEN=256` accepts `256`, rejects `257` (`FALSIFIER_PREDICATE_TOO_LONG`). **False-positive check:** `src/model_eval_author_utils.py` does not exist in either this publish clone or the parent workspace (`N/A` on file), so path strings (`src/model_eval_author_utils.py`, `src/author_utils.py`, `src/model_eval.py`) and a **380-file repo-wide scan** were tested: **`0` false positives**.
- **`A6/A15` (Law 1b Dual-Bucket Closure & Novelty Boundary):** Per-repo `open > 0` (`L1B_OPEN_PR_BLIND_SPOT`), `closed_unmerged > 0` (`L1B_CLOSED_UNMERGED_BLIND_SPOT`), and `external_writes=1` (`L1B_NONZERO_EXTERNAL_WRITES`) all rejected; `CATALOGED_LEAD` + `N1` raises `L1B_LEAD_CANNOT_CLAIM_ABOVE_N0` while `EXECUTED_EXACT_WITNESS` + `N2` defers to Law-4 review per mining spec §3.
- **`A7/A9` (Adverse Grade Retention & `EXACT_ONLY_NA`):** `FALSIFIED` / `NOT_SHOWN` / `PARTIAL_FRAGILE` with `E2_SEALED` accepted cleanly; `E3` above ceiling rejected (`VERDICT_PART_I_EXCEEDS_LINGUISTIC_CEILING`); `EXACT_ONLY_NA` exempt at ceiling `E0`; harmonized verbatim with `EMPIRICAL_CLAIMS.md:205` (*"A sealed run that passed its gates keeps its grade whatever the outcome…"*).
- **`A8` (`R5` Receipt & Floor):** Uniform `"0"*64`, `"a"*64`, and non-str receipts rejected (`VERDICT_INVALID_R5_RECEIPT_SHA256`); `MIN_VERIFIED_R5_MUTANTS == 5` rejects `4/4` (`VERDICT_R5_BELOW_MIN_FLOOR`), accepts `5/5`, and rejects `9/10` (`VERDICT_VERIFIED_WITH_R5_SURVIVORS`).
- **`A12/A13` (Bounded Iterative Depth/Nodes & Fraction DoS):** `5000`-deep nesting triggers iterative limit (`ERR_FLOAT_OR_NON_JSON`, `INVALID_ENVELOPE_OR_FLOAT`, `DEPTH_LIMIT_EXCEEDED`) with `0` `RecursionError`; `200,000`-node input triggers `NODE_LIMIT_EXCEEDED` (`MAX_JSON_DEPTH=64, MAX_JSON_NODES=100000`); `FRAC_RE` rejects `81`-digit and `5000`-digit rationals cleanly (`ERR_INVALID_FRACTION_STR`, `0` `ValueError` DoS) and `1<<266` raises `ERR_TICK_TOO_LARGE`.
- **`A14b` (Auto-Derived Downstream & BEAM Kill Semantics):** `rest_for_one` derives `downstream_ids=[airlock, temp_worker, dead_transient, verifier]` without resurrecting temporary/dead children; `one_for_one` raises `ERR_SNAPSHOT_CHURN`; `one_for_all` rebinds all live downstream children (planner gen 2); author-last raises `ERR_NO_DOWNSTREAM_CHILDREN`; spec §3.4 and BFS checks accurately capture `exit(Pid, kill)` -> `killed` propagation.

---

## 3. Live Suites & Repository Checks — `PASS`

| Check | Result | Exit Code |
|---|---|---:|
| `tests/test_supervision_airlock_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`7/7 OK ×3`** | `0` ×3 |
| `aletheia/supervision_airlock.py --json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `passed=True`, bit-identical canonical SHA `7908762b475661d47c2b96b4132bdac628cde273852fcae09e56e3a10234d3a7` (`3-mode byte parity`) | `0` ×3 |
| `tests/run_all.py` (`-I -B`) | **`180/180 OK`** (`ok=true`, `aletheia_pkg_passed=true`, `tests_passed=true`, `bare_asserts=0/0`) | `0` |
| `aletheia twin-check --cave-root publish/cave-s17-s18-s19-baselines` | `OK` + `2 PENDING` tracked (`cites_known_audits` `44`, `n2_set_matches` `AUDIT-020R`) | `0` |
| `aletheia twin-check` (default -> `publish/cave-expedition`) | Pre-existing environmental drift (`status=DRIFT OK=4 DRIFT=5`) | `1` |
| `aletheia audit-check <file> --strict-ancestors --safety-scan` (`5` PR files) | **`5/5 PASS`** (`pinned_mismatch_unknown_count=0`, `path/symlink/non_regular/unreadable=0`) | `0` ×5 |
| `aletheia audit-check . --scripts tests/run_all.py examples/worked_resonance_cycle/run_demo.py` | **`PASS`** (`lean=0, safety=0, ancestors=0, n2_novelty_not_shown=0, pinned_unknown=0`) | `0` |
| `git merge-tree --write-tree HEAD origin/main` | Clean merge tree (`a20d846cdbe9d9c29ef652fa34bef9434b455a81`) | `0` |

---

## 4. Non-Blocking Nits (`0` Defects / Bypasses)

1. **Module Doc Nit (`A7/A9`):** Spec §2.1.2 explicitly documents `EXACT_ONLY_NA`, whereas `aletheia/supervision_airlock.py` defines `EXACT_ONLY_NA` only in `ALLOWED_PART_I_GRADES` (line `144`) without an inline comment.
2. **Commit-Message Wording Nit (`A5/A11`):** Commit message mentions "artifact relpaths" under the `<=256`-char cap, whereas both code and spec cap `falsifier_predicate` at `<=256` (`300`-char relpath is accepted cleanly per spec).
3. **Documented Lexical Scope (`A1–A4`):** ASCII leetspeak (`FA1L:supports`) is accepted because §4.2 deliberately restricts enforcement to closed canonical English outcome tokens rather than semantic steganography.
4. **Environmental Notes:** `src/model_eval_author_utils.py` was absent in both repos (verified via `380`-file scan + path-string checks); default `twin-check` drifts on `publish/cave-expedition` while `publish/cave-s17-s18-s19-baselines` passes `RC=0`; `run_all.py` creates `aletheia_*` temp dirs in system tmp during mutation/lean runs.
