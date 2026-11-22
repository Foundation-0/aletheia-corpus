# Independent Adversarial Reviews: `Moissanite-Labs/warp-drive#36` & `Proven-Commons/mcproof#17` (`gameplay-evidence/v0.1`)

- **PR Pair (`@ahrazzle`, non-draft, `revs=0`):**
  1. `Moissanite-Labs/warp-drive#36` (`feat/gameplay-artifact-gate @ 85305d76f755a23df146b03beacb042fc0a5bbc4`, base `main @ 063aaeeb`, `3` files `+1,887/-0`, `GHA_DIFF=0`, CodeQL & Analyze `SUCCESS`) — **`REQUEST_CHANGES`**
  2. `Proven-Commons/mcproof#17` (`feat/gameplay-evidence-exchange @ ee2c2439160d5cee50098a397f7a11ca4f06aea9`, base `main @ 575286f0`, `463` files (`+137,882/-5`) / `48` commits vs. `main`, top commit `ee2c2439` `4` files `+1,163/-0`, CI `standalone (ubuntu-24.04)` & `(windows-2022)` `FAILURE`) — **`REQUEST_CHANGES`**
- **Offline Clean-Room Gate (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** **`7/7` gameplay-evidence files `PASS`** (`3/3` in `warp-drive#36`, `4/4` in `mcproof#17` commit `ee2c2439`; `0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings).
- **3-Mode Isolated `-I` Test Replay (`-I -B`, `-I -O -B`, `-I -B -W error`):** `warp-drive#36` `tests/test_gameplay_gate.py` **`55/55 OK`** (`3/3` modes); `mcproof#17` `tests/test_gameplay_evidence.py` **`32/32 OK`** (`3/3` modes).

## Cross-Repo `gameplay-evidence/v0.1` Parity Matrix (Live-Reproduced)

| Test Case (Resealed Exact Digests) | `warp-drive#36` (`gameplay_gate.py`) | `mcproof#17` (`gameplay_evidence.py`) | Status |
|---|---|---|---|
| Baseline valid artifact (`model_replay: PASS`, `VERIFIED` label) | `valid=True`, `src=['OBSERVED','REPLAYED']`, `adm=['OBSERVED']` | `valid=True`, `src=['OBSERVED','REPLAYED']`, `adm=['OBSERVED']` | `AGREE` |
| Float `1.0` / `-0.0`, `NaN`/`Inf`, dup JSON key, `2^63`, `passed=1`, mixed `PASS`+`FAIL` | Fail-closed / vetoed to `('OBSERVED',)` | Fail-closed / raises `ValueError` / vetoed to `['OBSERVED']` | `AGREE` |
| `negative_controls[0]`: `mutation=""`, `observed=null` | **`valid=True` (ACCEPTED!)** | `valid=False` (`must be nonempty text`) | **`DIVERGE`** |
| `payload.model = [1, 2, 3]` or `payload.initial_state = [1, 2]` | `valid=False` (`OBJECT_REQUIRED`) | **`valid=True` (ACCEPTED)** | **`DIVERGE`** |
| `source.raw = ""` (with SHA-256 of empty bytes) | `valid=False` (`SOURCE_RAW`) | **`valid=True` (ACCEPTED)** | **`DIVERGE`** |
| `claim.id = "../evil?<script>"` | **`valid=True` (ACCEPTED!)** | `valid=False` (`must be a nonempty ASCII identifier`) | **`DIVERGE`** |
| `mechanics[0].path = "mechanics/CORE.YAML"` | `valid=False` (`MECHANIC_PATH`) | **`valid=True` (ACCEPTED)** | **`DIVERGE`** |
| `mechanics[0].path = "mechanics/a\x00b.yaml"` (NUL byte) | **`valid=True` (ACCEPTED!)** | `valid=False` | **`DIVERGE`** |
| Unpaired UTF-16 surrogate `"\ud800"` in `claim.statement` | `valid=False` (`INVALID_UNICODE`) | **`valid=True` (ACCEPTED!)** | **`DIVERGE`** |
| `1,200`-deep nested array in `payload.outcome` | `valid=False` (`DEPTH_LIMIT`) | **Crashes: uncaught `RecursionError`!** | **`DIVERGE`** |
| `mechanics[0].path` = `".yaml"`, `"mechanics/a\nb.yaml"`, `"C:foo.yaml"` | `valid=True` (ACCEPTED) | `valid=True` (ACCEPTED) | Shared gap |
| Raw JSON with `-0` & pretty whitespace; `repository="../.."`, `revision="0"*40` | `valid=True` (ACCEPTED) | `valid=True` (ACCEPTED) | Shared gap |

---

## Review 1 — `Moissanite-Labs/warp-drive#36` (`85305d76f755a23df146b03beacb042fc0a5bbc4`)

**Recommended GitHub Review Event:** `REQUEST_CHANGES`

### Ready-to-Post Review Body

Strong fail-closed foundation: iterative `_validate_json_values` with `GateLimits` cleanly stops `1,200`-deep nesting DoS (`DEPTH_LIMIT`), rejects unpaired UTF-16 surrogates (`INVALID_UNICODE`), uses exact `type(x) is ...` checks and `hmac.compare_digest`, separates `source_badges` from `admitted_badges` (`OBSERVED` only by default), and enforces `SOURCE_FAIL_VETO`. Verified locally: `tests/test_gameplay_gate.py` passes **`55/55 OK`** across `-I -B`, `-I -O -B`, and `-I -B -W error`, with zero bare `assert`s and zero workflow edits.

Four concrete contract/security defects reproduced live against `src/warp_modeld/gameplay_gate.py` (including cross-repo divergences with `Proven-Commons/mcproof#17`'s `gameplay-evidence-v0.1.schema.json`) should be closed before merge:

1. **`evidence.negative_controls[*].mutation` and `.observed` are never validated (`src/warp_modeld/gameplay_gate.py:416-422`):**
   - The validator checks only `control["name"]` and `control["passed"]`, ignoring `mutation` and `observed`.
   - Reproduced live: a resealed artifact with `mutation: ""` and `observed: null` returns `envelope_valid=True, source_badges=('OBSERVED', 'REPLAYED')`, directly violating `mcproof#17`'s `gameplay-evidence-v0.1.schema.json:213-214` (both require `nonemptyText`).
   - Fix: call `self.text(control["mutation"], f"{path}.mutation")` and `self.text(control["observed"], f"{path}.observed")`.
2. **NUL bytes, control chars, and unsafe identifiers accepted (`src/warp_modeld/gameplay_gate.py:38, 459-465`):**
   - `_repository_yaml_path` accepts embedded NUL bytes (`"mechanics/a\x00b.yaml"`), newlines (`"mechanics/a\nb.yaml"`), bare dotfiles (`".yaml"`), and Windows drive prefixes (`"C:foo.yaml"`), while rejecting uppercase `.YAML`/`.YML` (opposite of `mcproof#17` schema `L164`, which accepts case-insensitive `.yaml`/`.yml` and rejects `\x00`).
   - `ASCII_ID_RE = ^[\x21-\x7e]+$` (`L38`) accepts `claim.id = "../evil?<script>"` and `payload.domain = "../evil"`, whereas `mcproof#17` schema `L130` restricts identifiers to `^[A-Za-z0-9_.:-]+$`.
3. **Trusted-verifier refutation asymmetry vs. `SOURCE_FAIL_VETO` (`src/warp_modeld/gameplay_gate.py:739-743, 916-975`):**
   - Any *source* `FAIL` triggers `SOURCE_FAIL_VETO` (`L916-928`) and suppresses **every** higher badge.
   - However, when an untrusted producer marks `model_replay: PASS`, `model_proof: PASS`, `live_execution: PASS`, and two negative controls `passed: true`, and the **trusted domain verifier explicitly refutes `model_proof` (`passed=False`) and `negative_controls[1]` (`passed=False`)** while passing `model_replay`, `live_execution`, and `negative_controls[0]`, `intake_gameplay_evidence` still returns `verification_valid=True, admitted_badges=('OBSERVED', 'REPLAYED', 'LIVE_CONFIRMED')`.
   - Either extend the fail veto so any independent verifier `passed=False` on a check or negative control suppresses higher badges (matching `SOURCE_FAIL_VETO`), or explicitly document why refuted sibling checks/controls do not veto `REPLAYED`/`LIVE_CONFIRMED`.
4. **Silent overwrite of duplicate canonical checks/controls (`src/warp_modeld/gameplay_gate.py:558-565`):**
   - `self.known_checks` and `self.known_controls` map `_canonical_sha256_unchecked(item) -> (index, item)`, silently collapsing duplicate identical entries. Reproduced live: an artifact with two identical `model_replay` checks and only one `TrustedCheckResult` admits `('OBSERVED', 'REPLAYED')`. Reject duplicate canonical checks/controls during envelope validation (or verify exact count parity).

#### Cross-Repo Parity & Minor Hygiene Notes
- **Schema alignment with `Proven-Commons/mcproof#17`:** Align `payload.model` & `payload.initial_state` (`dict`-only at `L397-399` vs. any `jsonValue` in `mcproof#17` schema `L68,70`) and `source.raw == ""` (rejected at `L450` vs. allowed in `mcproof#17` schema `L115`) so both consumers agree on 100% of `gameplay-evidence/v0.1` documents.
- **Minor input hardening:** `REPOSITORY_RE` (`L39`) matches `"../.."`, `COMMIT_RE` (`L37`) accepts all-zero `"0" * 40` (while `sha()` rejects `"0" * 64`), and raw JSON `-0` parses as `int(0)` via `json.loads` (`L848`).
- **Docs/fixture precision:** `README.md:91` still reads `53 passing ... tests` (pre-PR count), and the two pinned fixture digests cited in the PR body (`c852b43bfa6c...`, `0a310102c655...`) are not present in `tests/test_gameplay_gate.py`.

---

## Review 2 — `Proven-Commons/mcproof#17` (`ee2c2439160d5cee50098a397f7a11ca4f06aea9`)

**Recommended GitHub Review Event:** `REQUEST_CHANGES`

### Ready-to-Post Review Body

The isolated gameplay-evidence commit `ee2c2439` (`4` files, `+1,163/-0`) is clean, zero-dependency, and passes **`32/32 OK`** in `tests/test_gameplay_evidence.py` across `-I -B`, `-I -O -B`, and `-I -B -W error` (with zero bare `assert`s; rejects float `1.0`/`-0.0`, `NaN`/`Inf`, duplicate JSON keys, `int64` overflow, `passed=1`, cyclic objects, and enforces the mixed `PASS`+`FAIL` veto).

However, four concrete blocking issues (branch stacking, failing CI, recursion DoS, and surrogate/cross-repo parity bugs) should be resolved before merge:

1. **Branch stacked on an older commit of PR `#16` (`463` files `+137,882/-5` / `48` commits vs. `main @ 575286f0`):**
   - `ee2c2439`'s parent is `d8e92d84201a` (one commit behind open PR `#16 @ 8695c9e9`, which itself builds on `#6`/`#7`/`#15`), pulling **`459` unrelated files (`47` commits, including `+110` lines in `.github/workflows/ci.yml`)** into PR `#17`.
   - Please rebase/cherry-pick `ee2c2439` cleanly onto `main` (or hold until `#6`/`#16` land) so the PR diff contains only the `4` gameplay-evidence files.
2. **Failing CI (`standalone (ubuntu-24.04)` & `standalone (windows-2022)` in run `45046280747`):**
   - Both runners fail `python -m mcproof.prose_gate` with `3` findings on `docs/GAMEPLAY_EVIDENCE.md` (reproduced locally, `rc=1`):
     - `docs/GAMEPLAY_EVIDENCE.md:28`: em dash (T2) (`envelope—not`)
     - `docs/GAMEPLAY_EVIDENCE.md:30`: semicolon stitching clauses (T2)
     - `docs/GAMEPLAY_EVIDENCE.md`: paragraph over 420 chars on lines `[16, 28]`.
   - *(Confirmed locally: `verification/leak_audit.py` passes `286` files and `verification/build_final_receipt.py` leaves `verification/VERIFICATION_RECEIPT.json` clean.)*
3. **Uncaught `RecursionError` DoS crash on deeply nested JSON (`src/mcproof/gameplay_evidence.py:64-91, 203-233`):**
   - `_strict_json_tree` and `_validate_canonical_value` recurse with no depth or size limit.
   - Reproduced live: a `1,200`-deep nested array in `payload.outcome` passes `load_gameplay_artifact` and then crashes `verify_gameplay_artifact` with an unhandled `RecursionError: maximum recursion depth exceeded` (contrast `warp-drive#36`, which validates iteratively with `GateLimits(max_depth=32)` and returns `envelope_valid=False`). Convert traversal to an explicit stack with depth/size ceilings.
4. **Unpaired UTF-16 surrogates silently accepted in envelope fields (`src/mcproof/gameplay_evidence.py:66, 101, 205`):**
   - UTF-8 encodability is checked only on `source["raw"]` (`L366`), while `canonical_json_bytes` uses `json.dumps(..., ensure_ascii=True)` (`L101`), silently escaping unpaired surrogates (`"\ud800"` -> `\ud800`).
   - Reproduced live: an artifact with `"claim.statement": "bad \ud800 surrogate"` returns **`valid=True, source_badges=['OBSERVED', 'REPLAYED']`** here, while `warp-drive#36` rejects it (`INVALID_UNICODE`). Validate `.encode("utf-8")` on every string and object key in `_strict_json_tree` and `_validate_canonical_value`.

#### Cross-Repo Parity & Minor Hygiene Notes
- **Cross-repo `gameplay-evidence/v0.1` contract reconciliation with `Moissanite-Labs/warp-drive#36`:**
  - `payload.model` and `payload.initial_state`: `mcproof#17` (`L274-284`, `schema:68,70`) accept any `jsonValue` (`[1,2,3]`), while `warp-drive#36` (`L397-399`) requires `dict`.
  - `source.raw == ""`: accepted here (`L336`, `schema:115`), rejected in `warp-drive#36` (`L450`).
  - `mechanics[*].path`: accepted here for `CORE.YAML` (rejected in `warp-drive#36`); also both validators currently accept bare `".yaml"`, newlines (`"mechanics/a\nb.yaml"`), and Windows drive prefixes (`"C:foo.yaml"`).
  - `negative_controls[*].mutation`/`.observed` and `identifier` regex (`^[A-Za-z0-9_.:-]+$`): properly enforced here, currently missing/looser in `warp-drive#36`.
- **Minor input & fixture precision:** `REPOSITORY_RE` (`L58`) matches `"../.."`, `COMMIT_RE` (`L56`) accepts `"0" * 40`, raw JSON `-0` parses as `int(0)` via `json.loads` (`L130`), and the PR body states the two pinned acceptance fixture digests (`c852b43bfa6c...`, `0a310102c655...`) *"are recorded in the accompanying implementation commit and documentation"*, but neither digest appears in the `4` committed files of `ee2c2439`.
