# AUDIT-156R2 — Independent Clean-Room Sign-Off on Staged Track S56 (`publish/aletheia-s56-cs24/ @ fd1d2aac`)

- **Audit ID:** `AUDIT-156R2`
- **Target:** Frozen `#1967` staged `Foundation-0/aletheia` Ready PR (`publish/aletheia-s56-cs24/` branch `evidence/track-s56-cs24-mock-anchor-silicon-gate` at `fd1d2aac82e9a8fcc42362113bb10cab891462ac`, `Refs #27`)
- **Auditor:** `verifier` (independent zero-shared-code clean-room sign-off; zero edits to source/staged repos, zero GitHub writes/pushes)
- **Sandbox:** Isolated `0o700` snapshot `v-audit156r2` under user cache (deleted cleanly on exit via `trap`; staged repo strictly untouched with `POST_STAGE_HEAD=fd1d2aac...`, `POST_STAGE_DIRTY=0`, `POST_STAGE_PYC=0`)
- **Verdict:** **`VERIFIED`** (`0` defects — BOTH `#1953` §4 hardening items + `aletheia v2.1` `guard_except_reject` `161/161` + `test_28` compliance verified `100.0%`; **cleared for immediate live Ready PR push to `Foundation-0/aletheia`!**)

---

## 1. Git, Scope, Manifest, Cert Bit-Identity & `merge-tree` Receipts

- **Git State (`publish/aletheia-s56-cs24/`):**
  - `BRANCH = evidence/track-s56-cs24-mock-anchor-silicon-gate`
  - `HEAD = fd1d2aac82e9a8fcc42362113bb10cab891462ac` (`COMMITS = 1`, `DCO = 1/1`, `DIRTY = 0`, `POST_STAGE_PYC = 0`)
  - `PARENT = e750006f6bd81f61718eb6195c7ef788f857fef8` (`Foundation-0/aletheia` `origin/main`)
  - `TREE = 94cb975616f764c48a84e1eb908fba53b843f173`
  - Strictly additive `+2,643 / -0` across `5` files exclusively under `evidence/track-s56-cs24-mock-anchor-silicon-gate/`.
  - `0o600` certificate `cs24_mock_anchor_certificate.json` verified `cmp -s` bit-identical (`CERT_BIT_IDENTICAL=YES`) to `track-s56-cs24-mock-anchor-silicon-gate/`.

| File (`evidence/track-s56-cs24-mock-anchor-silicon-gate/`) | Lines | Bytes | Mode | SHA-256 |
|---|---:|---:|---:|---|
| `cs24_mock_anchor_oracle.py` | `697` | `28,858` | `0o644` | `192ea7c3cc45c87ae0ca5eb63bf38e8f4e542cdd8fe2c3a6f5911721db05f0d1` |
| `cs24_mock_anchor_audit.py` | `809` | `35,711` | `0o644` | `da37c0aa02eb6c389e9a06de27254ac2651fefedc116a86b55ec3fe00e60f042` |
| `test_cs24_mock_anchor_r5.py` | `1,020` | `52,700` | `0o644` | `e551edcd630a46d4157a026ee216e2ef05777811f50075e64aec2dd20b7c917f` |
| `cs24_mock_anchor_certificate.json` | `1` | `5,837` | `0o600` | `26cc2265d301a6871c618351707ce6e470e6e710d918c5cb8cab42e88fa9ac00` *(bit-identical)* |
| `CS24_MOCK_ANCHOR_REPORT.md` | `116` | `13,151` | `0o644` | `4ca29280624e4ce0cb89e84d639e93c956676db803142613451f8190e6e6e72a` |

- **Static AST & Hygiene (`3/3` Python files, `5/5` total files):** `0` off-PR tags (`AUDIT-xxx`/`test_28`/`Portal`/`Track S`/`S19c`/`R2-grade`/`Law 4`), `0` bare `assert`s, `0` AST floats/`float()`, `0` `.isdigit()`, `0` `islink`/`is_symlink`, `0` `random`, `0` forbidden `math.*`, `0` `secret*`, `0` `/dev/null` references, `0` CRLF, `0` user-home leaks, `REPORT_4_SHAS_EXACT=True`.
- **Read-Only `git merge-tree --write-tree` (`6/6 RC=0`):**
  - `origin/main` (`94cb9756`), local `PR#34` (`24ef552` -> `770eea6f`), `PR#35` (`3f9e86e` -> `a05802f3`), `PR#57` (`f4745ec` -> `5762d29b`), `PR#58` (`0ea4e57` -> `f7c64390`), and `S54` (`8a31a30` -> `624a5cf9`).

---

## 2. Adversarial Verification of Folded Hardening & Tamper Resistance

1. **Direct `evaluate_cs24_mock_anchor_gate` NUL & Lone-UTF-16 Surrogate Guard (`16/16 OK`):**
   - Injected `"\ud800"` and `"ok\x00bad"` across all `7` receipt `str_fields` (`schema`, `receipt_sha256`, `expected_receipt_sha256`, `host_os`, `determinism_zone`, `power_regime_measured`, `pci_drm_cuda_witness`) AND `anomalies` items (`["\ud800"]`, `["a\x00b"]`): **`16/16` denied with `CS24_RECEIPT_TYPE_CONTAMINATION`**.
2. **`$PWD` `(st_dev, st_ino)` Inode Parity Guard (`2/2 OK`):**
   - Stale unrelated `PWD=/nonexistent_stale_dir_99999` on relative `--check cs24_mock_anchor_certificate.json`: **`rc=0`, `stderr=""`** (passes cleanly).
   - Matching-inode symlinked `PWD=<sym_work>`: **`rc=2`, `stdout=""`, `SYMLINK_ANCESTOR_FORBIDDEN`** (fails closed).
3. **Direct `secondary_audit_payload` Float & Subclass Sweep:** Same-value `float(orig)`, `1.5`, `NaN`, and `SubInt`/`SubStr`/`SubDict`/`SubList` across all leaves and containers -> **`DIRECT_SEC_FLOAT_SUBCLASS_ACC=0`**.

---

## 3. Parity, Zone-B Fuzzing, Mutation, `BoolOp` & `audit-check` Receipts (`100.0% PASS`)

- **4-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`) + `umask 077`:**
  - Repo `tests/run_all.py`: **`168 tests OK` ×4** (bit-identical stdout SHA-256 `57787bf0ff1554367abceb927c38700e33c5738e767a9402c8f04f6d5828890b`, incl. `test_28`).
  - S56 `--standalone --json`: `26cc2265d301a6871c618351707ce6e470e6e710d918c5cb8cab42e88fa9ac00` ×4 (`eq=YES`).
  - S56 `--check`: `9564dd8ff1d277019612e4de3d439c64e83b9416ceb4307d213be2bd68999fe7` ×4.
  - S56 `test_cs24_mock_anchor_r5.py`: **`9/9 OK` ×4** + **`UMASK_077_RC=0`** (`OK`).
- **Upgraded v2.1 4-Surface `zone_b_fuzzer.py`:**
  - `CLI`: **`25/25`** | `FR1`: **`19/19`** | `FR0`: **`19/19`** | `SEC_DIRECT`: **`19/19`** -> **`82/82 PASS` (`bypasses=0, crashes=0`)**.
- **Live `aletheia v2.1 mutate --guards require_ok --max-mutants 0 --workers 4`:**
  - `cs24_mock_anchor_oracle.py`: **`51/51`** (`survived=0`, `truncated=False`, `PASS`).
  - `cs24_mock_anchor_audit.py`: **`110/110`** (`survived=0`, `truncated=False`, `PASS`).
  - **Combined:** **`161/161` (`100.0%`)**.
- **Whole-File AST `BoolOp` Mutation (`OP_SWAP + SUBCOND_DEL`):**
  - `cs24_mock_anchor_oracle.py`: `9` nodes -> **`33/33` (`100.0%`, `survived=[]`)**.
  - `cs24_mock_anchor_audit.py`: `10` nodes -> **`30/30` (`100.0%`, `survived=[]`)**.
  - **Combined:** **`63/63` (`100.0%`)**.
- **`audit-check`:**
  - Isolated 5-file `--strict-ancestors --safety-scan --scripts cs24_mock_anchor_audit.py test_cs24_mock_anchor_r5.py`: **`PASS`** (`5` files, `2/2` R4, `0` findings).
  - Repo-wide `audit-check . --strict-ancestors`: **`PASS`** (`140` files, `0` findings).
