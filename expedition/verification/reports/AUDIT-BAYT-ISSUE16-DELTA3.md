# External & Deterministic Delta-3 Audit — `bayt-al-hikma#16` (`S89` + `S90` + `S92` Atlas Companions, `#4160`)

- **Timestamp (UTC):** `2026-11-26T20:58:30Z`
- **Target Repo & Branch / Commit:** `publish/bayt-al-hikma-issue16-atlas-companions` (`fix/issue-16-atlas-companions @ f49a638fdb4c2f44423dc91b74c445761f223690`, `origin/main` `merge-tree RC=0`, `10` manifest-tracked files matched byte-for-byte against `bayt16_delta3_manifest.txt` and `/dev/shm/cr_bayt16_d3`)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator (from Delta-1 `hermes v0.23.4` and Delta-2 `claude 2.1.332`): **`commandcode 1.93.4`** (`-t --permission-mode plan --no-session --skip-onboarding`, read-only archive snapshot `/dev/shm/cr_bayt16_d3`, `6,988 B` / `46` lines, `RC=0`)
  - Independent Local Deterministic & Live Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `10/10` repo-vs-archive SHA-256 match, dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --strict-unseeded` (package + root), `3× -I` standalone & R5 parity, `--verify-lean` (`17` theorems, `0` R10 findings), `gh api` Action SHA verification (`actions/checkout v4.4.0`, `actions/setup-python v5.6.0`), live `FIFO` corpus & closed-pipe `EPIPE` probes (`RC=2`), and exhaustive dual `mutate` (`58/58` root + `8/8 BoolOp`, `163/163` `verify_s89`, `63/63` `s89_oracle` `--guards require_ok`)
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 3` non-blocking operational/API observations)

---

## 1. Audited Artifact SHA-256 Manifest (`10` Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify.yml` | `c646ea33cbfebf68047a6f375dc85c1a58d5808ec3a081c7ccda2b6b22462c54` |
| `README.md` | `8832499522a64edf6963d631e05ce2ac76c90bb02e376796efa2b1a05edd7226` |
| `verify_all_standalone.py` | `22e387fc53bc4e3437a6156f9dfb37d148eee273a76857ac5350189409506d02` |
| `test_verify_all_standalone.py` | `d7a0aaa214443ef990954af0b1d0f0fa09cc28b8d6c79292e461ed2b8b9d0637` |
| `heritage-corpus-atlas/ClassicalHeritageAtlas.lean` | `55832d30fe3af2ef1c5f2d22b638d4f927d9f1e3bef09729c81ec2bbf24f239a` |
| `heritage-corpus-atlas/REPORT.md` | `9b6c4b56e687b4c6d5f052b683d46e61a9444ec54848719c23fc30c2dc4dccf8` |
| `heritage-corpus-atlas/s89_heritage_atlas_oracle.py` | `5ccf7b8b016a68e0cbf0719098a610619a4f8d319f3bd56c1caa3f287f1bf911` |
| `heritage-corpus-atlas/verify_s89_heritage_atlas.py` | `69aac984fa264be52a4d62b0da2238ebcfe1aa1773a0c4a75e10a32c22be332f` |
| `heritage-corpus-atlas/test_s89_heritage_atlas_r5.py` | `f3588deedb9dc20e4da412f2cfca1392c4f465621266daa828619a4c5f29909d` |
| `heritage-corpus-atlas/s89_heritage_atlas_certificate.json` | `c1516abf5cf57882db13190a2176ed68c40da02305f6cb37f1bffd0729513f0d` |

---

## 2. Deterministic, Mutation, Lean & GitHub API Matrix (`100% PASS`)

| Gate | Scope / Command | Observed Result |
|---|---|---|
| Mergeability & Hygiene | `git merge-tree --write-tree origin/main HEAD`; dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --strict-unseeded` | **`RC=0`**; **`PASS`** (`root` `110` files `2/2` R4 `3` Lean + `heritage-corpus-atlas` `8` files `2/2` R4 `1` Lean, `0` findings) |
| `3× -I` CLI & Suite Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`verify_all_standalone.py --json`, `test_verify_all_standalone.py`, `test_s89_heritage_atlas_r5.py`) | Bit-identical root stdout SHA-256 `b289171f2524fecb0d3bd9f976bc0d1a0742ce8ec34f190a1712c484e122cd3f` ×3 (`s89` `ec997b971822...` ×3); root tests `OK ×3`; `s89` R5 **`8/8 OK ×3`** (`0 skips`) |
| `--verify-lean` Gate | `verify_s89_heritage_atlas.py --verify-lean ClassicalHeritageAtlas.lean --json` | **`17` theorems verified**, `r10_findings = 0`, `allowed_axioms = ["Quot.sound", "propext"]`, `sha256 = 55832d30fe3a...` |
| Mutation & `BoolOp` | `aletheia mutate` across `verify_all_standalone.py` (`default` & `--guards require_ok`), `verify_s89_heritage_atlas.py`, `s89_heritage_atlas_oracle.py`, + root `BoolOp` | Root **`58/58`** & **`58/58`** + **`8/8` `BoolOp`**; `verify_s89` **`163/163`** (`--guards require_ok`); `s89_oracle` **`63/63`** (`--guards require_ok`) — `0` survived |
| `gh api` Action Pins & Live Probes | `gh api` pin lookup + FIFO `--verify-corpus` + closed stdout `EPIPE` | `actions/checkout` `11d5960a...` (`releases-v4` `#2524`) & `setup-python` `a26af69b...` verified; FIFO & `EPIPE` both exit **`RC=2`** (`stderr_len=0` on `EPIPE`) |

---

## 3. Closure of Prior Delta-2 Findings (`commandcode 1.93.4`, `PASS`)

1. **Prior MED-1 (`verify_live_corpus_on_disk` Hardened I/O & `verify_s89` CLI, `NONE`):** `heritage-corpus-atlas/s89_heritage_atlas_oracle.py:1016-1282` enforces `_open_corpus_dir_chain` (`O_RDONLY | O_DIRECTORY | O_NOFOLLOW`, `os.lstat`, `:1016-1037`), `_read_corpus_regular_bytes` (`O_NOFOLLOW | O_NONBLOCK | O_NOCTTY`, `S_ISREG`, `64 MiB` cap, `:1040-1081`), `_walk_corpus_tree_nofol` (`:1084-1119`), and `parse_strict_corpus_json_bytes` (`depth <= 64`, `1024`-digit int cap, zero floats, no dup keys, `RecursionError -> INVALID_JSON`, `:1122-1187`). `verify_s89_heritage_atlas.py:1347-1367` wraps `S89Error`, `BrokenPipeError`, and `(OSError, UnicodeDecodeError, RecursionError, MemoryError)` cleanly to **`RC=2`**; R5 (`test_s89_heritage_atlas_r5.py:452-609`) covers FIFO, ancestor/leaf symlinks, walks, `1024/1025`-digit ints, and depth bounds.
2. **Prior MED-2 (`verify_all_standalone.py` Relative `--corpus-dir`, `NONE`):** `_resolve_corpus_dir` (`verify_all_standalone.py:498-503`) normalizes relative paths with `os.path.abspath(repo_root / corpus_dir)` (never `resolve()`, keeping symlinks unfollowed for `_lstat_is_dir` refusal at `:565, :717`) and passes the anchored path to `fetch_corpora.py` (`:568-582`) and child study subprocesses (`:716-731`). Verified by relative `Path("rel_corpora")` subprocess CWD test (`test_verify_all_standalone.py:726-773`).
3. **Prior `7 LOW` Items & Calibration (`NONE` + `3 LOW` Non-Blocking Notes):** `README.md:160-176` consistently documents `7` studies (`17/20/18` Lean theorem breakdown verified); `run_cli` (`:901-919`) handles `BrokenPipeError`/`OSError`/`MemoryError -> RC=2`; `fetch_corpora.py` checks size before SHA-256; `compute_pillar1_corpus_audit` parameterizes all summary metrics (`:237-247`); Lean Thm 13 scope matches `REPORT.md:81`; `4400`-digit `MAX_INT_DIGITS_EXCEEDED` and `verify.yml` (`timeout-minutes: 15`, `gh api`-verified `actions/checkout` + `setup-python` pins) confirmed.
   - Non-blocking **`3 LOW`** notes carried cleanly: (`1`) root verifier captures child stdout in memory before applying its `16 MiB` parse-time cap (`:536,:683,:731,:756`); (`2`) offline certifier/study subprocess calls lack an explicit wall-clock `timeout=` (bounded in CI by `timeout-minutes: 15`, while `--live-lean` enforces `timeout=120`); (`3`) external audit could not run commands inside read-only static sandbox (fully covered by local verification gates above).

---

## 4. Verdict

**`PASS`** — Both Delta-2 blocking MED findings and all 7 LOW notes are verified closed across `commandcode` disjoint external review (`HIGH 0 · MED 0 · LOW 3`), `gh api` workflow pins, `3× -I`, `--verify-lean` (`17` theorems), `8/8 OK ×3` (`0` skips), live FIFO/`EPIPE -> RC=2`, exhaustive `mutate` (`58/58`, `163/163`, `63/63`), `8/8 BoolOp`, and dual `audit-check PASS` (`merge-tree RC=0`). Cleared to push/ship PR.
