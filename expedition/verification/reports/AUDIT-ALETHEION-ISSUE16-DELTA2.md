# External & Deterministic Delta Audit — `aletheion` Issue `#16` Exoskeleton Path & Energy Guards (`#3970`)

- **Queue ID / Board Ref:** `#3970` (Queue `#4`, `AUDIT-ALETHEION-ISSUE16-DELTA2`)
- **Commit / Branch:** `publish/aletheion-issue16-path-guards` (`3cfa32c9f8c464affdc8acd414997f2f05066367`, clean merge-tree with `origin/main`, `AL16 MERGE_RC=0`)
- **External Reviewer:** `grok 1.0.92` (`grok-4.7-build-fast`, low reasoning, read-only `read_file,grep,list_dir`)
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Inventory (`5` Modified Files)

| File | SHA-256 |
|---|---|
| `bin/aletheion_exoskeleton_plugins.py` | `14c148de1b24da63a33b5a3ec4897bd3e5741272e1fb46626e25b0b9474ba4ab` |
| `bin/aletheion_hysteresis_governor.py` | `3005da398cf3a553f233862f28448a9b4141061072e7e57494193aae7312de69` |
| `bin/hyperspheric-hud.py` | `6b0a07140b03b738940a6f5370da6b7db8b017d07d1313903ea3ec52c0a10fc8` |
| `docs/HYPERSPHERIC_EXOSKELETON.md` | `8e67db69724206c951c5fe7afeedabb0c70ac207dd34ff4815ba456db5d9e5a6` |
| `tests/test_hyperspheric_exoskeleton_r5.py` | `29246e648a239b8c03bddb60c18b34b20b491b007db4bd09cd800d4ce1ae983f` |

---

## 2. Deterministic & Mutation Verification Executed

| Check | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **PASS** | `AL16 MERGE_RC=0` |
| `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tests/test_hyperspheric_exoskeleton_r5.py` | **PASS** | `Ran 7 tests in 0.838s OK` (`×3`) |
| `aletheia mutate` (`aletheion_hysteresis_governor.py`, `hyperspheric-hud.py`, `aletheion_exoskeleton_plugins.py`) | **PASS** | `68/68` + `68/68` + `61/61` = **`197/197 = 100.0%` killed** (`0` survived) |
| Whole-file AST `BoolOp` flip sweep | **PASS** | `22/22` (`gov`) + `16/16` (`hud`) + `25/25` (`plg`) = **`63/63 = 100.0%` killed** (`0` survived) |
| `aletheia audit-check . --safety-scan --json` | **FAIL** | **`CYA-GAP-03` (`bin/restore-and-verify.sh:141` `find_delete`)** (`leak_count=0`) |
| Live energy / ReDoS probes | **FAIL** | See blocking findings below |

---

## 3. Blocking Findings (Live-Reproduced & External Verified)

1. **[HIGH] Safety-Scan Fail & Symlink `find -delete` Risk (`bin/restore-and-verify.sh:141`):**
   - `aletheia audit-check . --safety-scan --json` fails with **`CYA-GAP-03`** (`find_delete`):
     `find "${PRESENCE_DIR:?}" -maxdepth 1 -type f -name '*.lock' -delete`
   - As `grok 1.0.92` confirmed, GNU `find` dereferences a symlink start path (`PRESENCE_DIR`), so if `${GEMINI_DIR}/antigravity-cli/presence` is a symlink (including one installed by `rsync -a` at `:127-130`), `*.lock` files in the symlink target outside the intended directory are unlinked.
2. **[HIGH] Bare `W/` Token Bypass & Energy Regex Misses / False Positives (`bin/aletheion_hysteresis_governor.py:118-139, :225, :233`; `bin/hyperspheric-hud.py:114-135, :222, :230`):**
   - Because `_UNIT` has `(?![a-z0-9])(?!/\s)` while per-token alternatives omit bare `w` with whitespace around `/` (requiring `w per` or `w/(?!\s)`), spaced forms bypass the guard, and spelled/colon magnitudes are missed:
   - Live repro misses (`False`): `'100 W/ token'` -> **`False`**, `'forty-five watts'` -> **`False`**, `'energy: 12'` -> **`False`**.
   - Live repro false positive (`True`): `'3 w/o pinning'` -> **`True`**.
3. **[MED] Capped Quadratic Backtracking in `_FORBIDDEN_VALUE_RE` (`governor:118-126`, `hud:114-122`):**
   - Overlapping `[\d.,]*` (`_NUM`) and `[^a-z0-9]*` (`_SEP`) cause quadratic backtracking on comma/dot misses; `MAX_POLICY_TEXT_LEN = 4096` bounds each individual string (live repro: `'1' + ','*4000` took **`0.5120s`**), though `MAX_INPUT_BYTES = 16 MiB` allows stacking many max-length fields.

---

## 4. Required Fixes Before Ready

- Replace `find ... -delete` in `bin/restore-and-verify.sh:141` so `audit-check --safety-scan` passes (`clean: true`, `0` findings) and symlinks at `PRESENCE_DIR` cannot be traversed during stale lock cleanup (e.g., verify `! -L "$PRESENCE_DIR"` and prune without `-delete` / without following symlinked roots).
- Update `_FORBIDDEN_VALUE_RE` in both `bin/aletheion_hysteresis_governor.py` and `bin/hyperspheric-hud.py` to remove quadratic backtracking (`<5 ms` on 4k comma/dot strings), stop false-positiving `'3 w/o pinning'`, catch bare spaced `'100 W/ token'` / `'100 W/ s'`, `'forty-five watts'`, and `'energy: 12'`, and add matching negative tests in `tests/test_hyperspheric_exoskeleton_r5.py`.
