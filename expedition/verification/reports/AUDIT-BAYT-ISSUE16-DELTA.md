# External & Deterministic Delta Audit Report — `AUDIT-BAYT-ISSUE16-DELTA`

- **Audit ID / Queue Item:** `AUDIT-BAYT-ISSUE16-DELTA` (`#4069`)
- **Repository / Branch / Commit:** `publish/bayt-al-hikma-issue16-atlas-companions` (`fix/issue-16-atlas-companions`, `HEAD = a3e5aca2cc7bc28cf8fdde305b45f700d087e644`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:27:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`hermes v0.23.4` (`-t file --max-turns 20`)** (`5,283 B`), independently verified via `3× -I` `verify_all_standalone.py --json`, `test_verify_all_standalone.py`, `heritage-corpus-atlas/test_s89_heritage_atlas_r5.py`, and live grandparent-symlink & byte-cap probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`7` Commit Diff Files)

| File | SHA-256 |
|---|---|
| `README.md` | `c9ec72e44ddb9217ff3e822fdf44576a1b98c14fe65dfb2a1ce616c7384bf22b` |
| `heritage-corpus-atlas/ClassicalHeritageAtlas.lean` | `0a25f38b06e48535f09279ae2c3c6a504f25ff8b8a583404d247e00463359cb3` |
| `heritage-corpus-atlas/REPORT.md` | `89c4e21fdf11765161bf52f4d24ca1781dbe24e4801c7557e1312d546d686741` |
| `heritage-corpus-atlas/s89_heritage_atlas_certificate.json` | `946f2c760faa16f70d0f85a20e4bfe5b162c1c976ab0642e446a3be34eb71b20` |
| `heritage-corpus-atlas/s89_heritage_atlas_oracle.py` | `997db77eaf4cad8332e0dd8686f4009ad386dc0d07592dc74b58c85c020d47ac` |
| `test_verify_all_standalone.py` | `b68062b32d8f22ff392982fc5d1e2151f13f6af68445fea693dcf2137318b59e` |
| `verify_all_standalone.py` | `f19c4e66925ec0b1b05b87062e8411c43ba62e1a74b3e7fa7d9495cf604b276b` |

---

## 2. Deterministic Verification & Closed Items Confirmed

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_all_standalone.py --json` produced bit-identical output (`SHA-256 = 85e9afaf77c7f3c6765f3e616cf25c262f005f17ffe72830bb6f25927cd3e97a`).
- **Suites:** `test_verify_all_standalone.py` exited **`RC=0`**; `heritage-corpus-atlas/test_s89_heritage_atlas_r5.py` passed **`8/8 Heritage Corpus Atlas R5 tests passed (0 skips)`**.
- **Closed Prior Findings Confirmed Clean:**
  - `live_corpus_recounted` / `arabic_live_corpora_recounted` gating (`verify_all_standalone.py:665-682`), leaf `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` (`:357-372`), `MAX_JSON_DEPTH = 64` + duplicate keys + `parse_constant` + `parse_float` + strict `count` check;
  - Lean theorem quantifier disclosure (`15` universal + `2` ground = `17` public theorems), `REPORT.md` Python-witness vs Lean-scope boundaries, pure-Q exactness in `s89_heritage_atlas_oracle.py`, and `47` manifest SHA-256 pins (`3` root + `44` study).

---

## 3. Remaining Findings (`MED` / `LOW`)

### Finding 1 (MED): Unbounded File Read Without Size Cap in `verify_all_standalone.py`
- **Location:** `verify_all_standalone.py:357-382` (`HAS_MAX_BYTES_CONST=0`)
- **Details:** `_read_regular_nofol_bytes` loops `os.read(fd, 65536)` with no `st_size` or streaming byte limit, reading arbitrarily large regular files completely into memory before SHA-256 validation (contrast sibling `heritage-corpus-atlas/verify_s89_heritage_atlas.py`, which enforces `MAX_JSON_BYTES`).

### Finding 2 (MED): Ancestor / Grandparent Symlinks Accepted by `_lstat_is_dir` & Leaf-Only `O_NOFOLLOW`
- **Location:** `verify_all_standalone.py:348-382`
- **Live Reproduction:** `O_NOFOLLOW` (`:359`) and `_lstat_is_dir` (`:348-354`) inspect only the final path component, with no `O_DIRECTORY | O_NOFOLLOW` ancestor walk. Live testing with a symlinked parent directory returned **`BAYT16_LSTAT_IS_DIR(grandparent_symlink)= True`** and **`BAYT16_READ_GRANDPARENT_SYM= (None, b'hi')`**, leaving `--corpus-dir` ancestor symlinks unrefused.

### Finding 3 (LOW): CI Workflow Omission, Mocked Test Vacuity, & Minor Hardening Nits
- **Locations:** `.github/workflows/verify.yml:24-33`; `verify_all_standalone.py:677-688`; `heritage-corpus-atlas/s89_heritage_atlas_oracle.py`
- **Details:** `.github/workflows/verify.yml:27-33` executes only the `3` offline modes of `verify_all_standalone.py` (skipping `test_verify_all_standalone.py`); `live_corpus_recounted = True` (`:680`) is assigned before step-4 R5 test errors (`:684-688`), though top-level `all_passed` guards the aggregate flag; and `compute_pillar1_corpus_audit` sums the module-level `TEXT_LAYER_BY_EXT` global rather than its `text_ext_rows` parameter.
