# AUDIT-121BR5 — Independent Clean-Room Audit of Track S21b R5 (Escher Self-Application & Negative-Space Dual Complex Miner)

- **Audit ID:** `AUDIT-121BR5`
- **Auditor:** `gravity-probe` (clean-room, zero shared code; executed exclusively inside isolated `0o700` snap)
- **Target:** `publish/math0-wave2d-s21b/` (`HEAD = 71cd7e5559701d0012be5f3f901a6a2ecf2ba522`, `parent = a4af6ff5680922da8524904ffc2ee5f427b37f98`, `tree = 70aa52bc239b6179c0f48dfdb618c7fa3d633d33`, `DCO = 1/1`, strictly additive `+4,778 / -0` across `5` files exclusively under `studies/track-s21b-escher-dual-miner/`) & `track-s21b-escher-self-application-dual-miner/` (`5/5` `cmp -s` bit-identical)
- **Pinned Certificate (`escher_dual_miner_certificate.json`, `0o600`):**
  - File SHA-256: `a33da6e06e78b33ce65da7c30532713de954e5c1c02dd2969ac10915e783e747`
  - `payload_sha256`: `232a2ba0bdd30d17bbd6bb3350899e46a9a904d03d7510592541f359a3eaa628`
  - `certificate_sha256`: `d9bd7a301919ac636088786048fe77fb386328d9db82d3547016b653a939efb9`
- **Verdict:** **`PARTIAL/FRAGILE`** — Core pure-$\mathbb{Z}/\mathbb{Q}$ math, Operator 1 & 2 exact combinatorics, live-disk parity against pinned corpus commit `2c430372`, Zone-B CLI/cert verifier (`789/789` tamper rejections, `41/41` `S19c`, `881` live `renameat2` swaps with `0` escapes), `154/154` live `aletheia mutate`, `130/130` whole-file AST `BoolOp`, `5/5` isolated `-I` parity, and `8/8` target `math0` PR `merge-tree` checks are **`100.0%` VERIFIED**. However, independent clean-room inspection caught **`3` crisp pre-push defects (`S21B-R5-PRIV-01` [HIGH], `S21B-R5-VER-01` [MED], `S21B-R5-VER-02` [LOW])** — a ~10-line R6 fast-follow fixes all three cleanly without changing `escher_dual_miner_certificate.json` (`a33da6e0...`).

---

## 1. Summary of Findings (`3` Live-Reproduced Defects)

| ID | Severity | Location | Repro & Root Cause | Fix (Preserves Cert `a33da6e0...`) |
| :--- | :--- | :--- | :--- | :--- |
| **`S21B-R5-PRIV-01`** | **HIGH** | `test_escher_dual_miner_r5.py:1396-1401` | **Public-PR Privacy Leak in Regression Test:** While `oracle.py`, `audit.py`, `certificate.json`, and `REPORT.md` are 100% clean (properly redacting the two private-repo review IDs via one-way SHA-256 digests in `_REDACTED_AUDIT_ID_SHA256_MAP`), `test_escher_dual_miner_r5.py:1396-1401` hardcodes **`5` private-organization / private-repository / internal-staging identifiers in plaintext** (trivially split with Python `"+"` concatenation) inside `forbidden_needles`. Pushing this commit to public `Foundation-0/math0` would leak those 5 private identifiers into public git history and directly contradicts `ESCHER_SELF_APPLICATION_DUAL_MINER_REPORT.md:22,32,131` (*"zero private-organization identifiers appear anywhere in source, tests, or certificates"*). | Replace the 5 split plaintext literals in `test_escher_dual_miner_r5.py:1397-1401` with one-way SHA-256 token-hash assertions (matching the pattern in `escher_dual_miner_oracle.py:2276-2279`), retaining only generic OS path checks (`/home/`, `/Users/`, `/dev/null`). |
| **`S21B-R5-VER-01`** | **MED** | `escher_dual_miner_oracle.py:1786-1787, 1874` | **Uncaught Raw `KeyError` & `TypeError` in `evaluate_corpus_self_application`:** (1) Dropping `artifact["inclusion_tower"]["sha256sums_minus_manifest"]` passes line `1861` (`.get(...) == [...]`) and crashes with raw `KeyError: 'sha256sums_minus_manifest'` at line `1874` (`list(t_art["sha256sums_minus_manifest"])`). (2) Passing an integer (`123`) or `None` for `artifact["inclusion_tower"]["sha256sums_minus_manifest"]`, `claimed["torus_tracks"]`, or `artifact["torus_tracks"]` crashes with raw `TypeError: 'int' object is not iterable` at lines `1874`, `1786`, and `1787`. (Completes `S21B-R4-VER-03` fail-closed contract on public snapshot evaluators.) | Validate `claimed["torus_tracks"]`, `artifact["torus_tracks"]`, and `t_art.get("sha256sums_minus_manifest")` via `require_exact_list(...)` before `list(...)` (raising typed `EscherMinerError("INVALID_LIST_TYPE")` instead of raw `KeyError`/`TypeError`), and add matching unit tests to keep `100%` mutate & `BoolOp`. |
| **`S21B-R5-VER-02`** | **LOW** | `escher_dual_miner_oracle.py:391-398` | **Uncaught Raw `UnicodeEncodeError` on Surrogate `PWD` in `require_no_symlink_path`:** When `os.environ["PWD"]` contains an unpaired UTF-16 surrogate (e.g., `"\ud800"`), `os.path.samefile(pwd_path, Path.cwd())` at line `392` raises raw `UnicodeEncodeError` (`ValueError` subclass), bypassing `except OSError:` at line `393`. | Guard `PWD` validation cleanly (either catch `(OSError, ValueError)` around `samefile`/`is_symlink` or validate `pwd_env` with `_require_valid_utf8_str` to raise typed `EscherMinerError("INVALID_UTF8_SURROGATE")`), plus unit test coverage. |

---

## 2. Independent Zero-Shared-Code Verification Receipts (`100.0%` Verified Core)

### 2.1 Artifact Manifest & Bit-Identity (`5/5` `cmp -s` Exact)

| File | Lines | Bytes | Mode | SHA-256 | Report Table Match |
| :--- | ---: | ---: | ---: | :--- | :--- |
| `escher_dual_miner_oracle.py` | `3,027` | `145,872` | `0o644` | `66e97991fd3bfafbae4f69e967328b4bb836f79456726916cb786f273114c546` | EXACT |
| `escher_dual_miner_audit.py` | `174` | `7,068` | `0o644` | `29928c0054322618ddc3e1e30e11148b531c3437e460e65ea7f45ad7b1136d45` | EXACT |
| `test_escher_dual_miner_r5.py` | `1,421` | `88,354` | `0o644` | `33a4bc79f9e440522ca1f98bf869dc7212fae4e2ec1de1533923094adeca660d` | EXACT |
| `escher_dual_miner_certificate.json` | `1` | `16,090` | `0o600` | `a33da6e06e78b33ce65da7c30532713de954e5c1c02dd2969ac10915e783e747` | EXACT |
| `ESCHER_SELF_APPLICATION_DUAL_MINER_REPORT.md` | `155` | `20,336` | `0o644` | `81527b7b12d89882e925ed74ed5db74b79f5be5aa7686bb867ec26b014523fe0` | *(self)* |

### 2.2 Pure-$\mathbb{Z}/\mathbb{Q}$ Mathematical & Live-Disk Verification

- **Zero-Shared-Code Independent Recomputation (`ZERO_SHARED_CODE_FAILURES = []`, `REPORT_TABLE_DIFFS = []`):**
  - Independently recomputed canonical JSON hashes (`payload_sha256 = 232a2ba0...`, `certificate_sha256 = d9bd7a30...`, file SHA-256 `a33da6e0...`) — exact match with certificate and report header.
  - **Operator 1:** Verified `5/5` Track S20d file SHA-256 pins and exact `63,926 B` hot trust-path byte sum against live `track-s20d-claim-to-witness-tomography/`; verified all `8/8` `README.md` MiB half-ULP $\mathbb{Q}$ bounds with exact maximum residual `25299/5242880 MiB < 1/200`; verified exact partition `5/9` vs `4/9` (S20d), `3/5` vs `2/5` (`aletheia-corpus`), and `11/19` vs `8/19` combined.
  - **Operator 2:** Extracted `PINNED_CORP_AUDIT_IDS` (`315`), `PINNED_POST_CORPUS_DELTA_IDS` (`14`), and `PINNED_NEGATIVE_SPACE_RECORDS` (`97`) via AST literal inspection (zero oracle import) and independently recomputed `329` ledger entries (`333` atomic IDs across `3` slash-composites), `232` `VERIFIED`, `96` `PARTIAL/FRAGILE`, `1` `FALSIFIED`, `162` total assignments (`162/97`), all `6` per-family recall/exclusive/ablation rows, all `36` cells of the `6×6` marginal dual-cut, union, and intersection matrices, the `6`-step greedy trajectory (`54/97 -> 75/97 -> 85/97 -> 93/97 -> 96/97 -> 1`), and exhaustive search over all $2^6 - 1 = 63$ non-empty subsets confirming the **unique minimal hitting set of cardinality `6`**. Every single cell and 2-decimal percentage in Tables 4.2–4.4 of `ESCHER_SELF_APPLICATION_DUAL_MINER_REPORT.md` matches within $\le 1/200$ percentage point (`0` discrepancies).
  - **One-Way SHA-256 Redaction Verification:** Both digests in `_REDACTED_AUDIT_ID_SHA256_MAP` (`e69c306b... -> AUDIT-REV-ASMA77-F060-REDACTED1` and `60f0d626... -> AUDIT-REV-GRAVITY29-CONTINUUM1-REDACTED2`) matched live `verification/AUDIT_LOG.md` entries (`2/2`), and manual inspection of all `133` non-numeric audit IDs in `oracle.py` confirmed zero private-organization or private-repository names remain in `oracle.py`, `audit.py`, `certificate.json`, or `REPORT.md`.
- **Live-Disk Parity Against Pinned Historical Corpus Commit `2c43037297e381f02c2f122cd4b497dae59ee47b`:**
  - Running `python3 -I -O -B -W error escher_dual_miner_audit.py --live-disk <isolated_exp_at_2c430372> --json` (using real `track-s20d-claim-to-witness-tomography`, real `verification/AUDIT_LOG.md`, and a clean local checkout of `aletheia-corpus @ 2c43037297e381f02c2f122cd4b497dae59ee47b`) exited **`rc = 0`** with exact parity: `live_parity_verified=true`, `live_extraction_verified=true`, `s20d_live_checker_executed=true`, `live_audits_matched=329`, `live_atomic_audit_ids=333`, `live_verified_count=232`, `corpus_audits_matched=315`, `negative_audits_classified=97`, `payload_sha256 = 232a2ba0...`.
  - *(Note: current `publish/aletheia-corpus` HEAD has advanced past `2c430372` to `d4ffb94` via subsequent incremental corpus syncs `#1126 -> #1793`; running `--live-disk` against current HEAD cleanly fails closed with `FAIL LIVE_CORPUS_SHA_MISMATCH: live SHA mismatch for CORPUS_MANIFEST.json` as intended by cryptographic pinning.)*

### 2.3 Parity, Mutation, `BoolOp`, `S19c`, Zone-B & `merge-tree` Receipts

- **5-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B`):**
  - `escher_dual_miner_audit.py --standalone --json`: bit-identical `a33da6e06e78b33ce65da7c30532713de954e5c1c02dd2969ac10915e783e747` (`diff -u` `0` lines) across all `5/5` modes.
  - `escher_dual_miner_audit.py --check escher_dual_miner_certificate.json`: `OK verified` across all `5/5` modes.
  - `test_escher_dual_miner_r5.py`: **`8/8 OK`** across all `5/5` modes.
- **Live `aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd` (`-I -O -B -W error`):**
  - `escher_dual_miner_oracle.py`: **`146 / 146` (`100.0%`, `survived=0`, `truncated=False`) KILLED**.
  - `escher_dual_miner_audit.py`: **`8 / 8` (`100.0%`, `survived=0`, `truncated=False`) KILLED**.
  - Combined: **`154 / 154` (`100.0%`) KILLED**.
- **Exhaustive Whole-File AST `BoolOp` Sweep (`OP_SWAP` + `SUBCOND_DEL`, isolated copy):**
  - `escher_dual_miner_oracle.py`: **`40 / 40` `OP_SWAP` + `90 / 90` `SUBCOND_DEL` = `130 / 130` (`100.0%`, `0` survivors)**.
  - `escher_dual_miner_audit.py`: **`0 / 0`** (`0` `BoolOp` nodes).
- **Live `Track S19c` Zone-B Fuzzer (`zone_b_fuzzer.py`):**
  - CLI (`escher_dual_miner_audit.py`): **`23 / 23 PASS`** (`bypasses=0, crashes=0, baseline_ok=True`).
  - Memory (`verify_certificate_dict`): **`18 / 18 PASS`** (`bypasses=0, crashes=0, baseline_ok=True`).
  - Combined: **`41 / 41 PASS` (`100.0%`)**.
- **Independent Adversarial Zone-B & R4 Closure Verification:**
  - `S21B-R4-VER-01` (`dir_fd` `O_DIRECTORY|O_NOFOLLOW` + leaf `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `os.fstat` `S_ISREG` + `65,536`-byte streaming cap): **CLOSED** — live `renameat2(RENAME_EXCHANGE)` race (`881` swaps / `1,500` reads -> `0` decoy escapes, `0` raw exceptions); `chmod 000` file & `chmod 000` parent directory -> `FILE_READ_ERROR` (API + CLI `rc=1`); `ENAMETOOLONG` (`300`, `5000`, `200×30`) & deleted CWD -> `FILE_NOT_FOUND`; scratch `os.mkfifo` -> `FILE_NOT_FOUND`; `/proc/kallsyms` -> `FILE_TOO_LARGE`.
  - `S21B-R4-VER-02` (`expand_atomic_audit_ids` exact `list`/`tuple` enforcement): **CLOSED** (rejects `str`, `set`, `list` subclass, `tuple` subclass, non-`str` items with `EscherMinerError`).
  - `S21B-R4-VER-03` (`MISSING_REQUIRED_KEY` on snapshot evaluators): **CLOSED** on `evaluate_s20d_self_application` (`0` raw exceptions across all top-level key drops); **3 residual sites** on `evaluate_corpus_self_application` tracked under `S21B-R5-VER-01`.
  - Full leaf/container/extra-key/`bool`-in-`int`/float/re-signed tamper walk on `escher_dual_miner_certificate.json`: **`789 / 789` REJECTED (`0` bypasses, `0` raw exceptions)**.
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --scripts escher_dual_miner_audit.py test_escher_dual_miner_r5.py`:** `PASS` (`5` files, `2/2` R4, `0` findings, `0` CRLF, `0` pycache, `0` bare `assert`s, `0` AST floats / `float()` / `.isdigit()`, `0` `secret*` identifiers, `0` `/home/` / `/Users/` / `/dev/null`).
- **Read-Only `git merge-tree --write-tree` (in isolated snap against fetched `Foundation-0/math0` refs):**
  - Fresh `origin/main` (`a4af6ff5680922da8524904ffc2ee5f427b37f98`): **`RC = 0`** (`tree = 70aa52bc...`).
  - All `8/8` target open `Foundation-0/math0` PRs (`#9`, `#17`, `#19`, `#20`, `#21`, `#23`, `#24`, `#30`): **`RC = 0`** across all `8/8`. *(Pre-existing stale PRs `#1`, `#3`, `#4` return `RC=1` against `origin/main` itself; commit `71cd7e55` is strictly additive in `studies/track-s21b-escher-dual-miner/`.)*
