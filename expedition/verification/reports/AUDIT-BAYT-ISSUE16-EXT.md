# External & Deterministic Audit Report — `AUDIT-BAYT-ISSUE16-EXT`

- **Audit ID / Queue Item:** `AUDIT-BAYT-ISSUE16-EXT` (Queue `#12`, `#3979`)
- **Repository / Branch / Commit:** `publish/bayt-al-hikma-issue16` (`fix/issue-16-atlas-companions`, `HEAD = 14ff62ac319569ebf6982b7b6d40addb8eb5a06e`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T17:42:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via `claude 2.1.332` (`--strict-mcp-config --tools "" --permission-mode dontAsk --permission-prompts none --effort low --max-turns 1`, compact excerpts of `heritage-corpus-atlas/REPORT.md`, `ClassicalHeritageAtlas.lean` declarations, and `verify_all_standalone.py` -> `NEEDS-FIX`: `2` HIGH, `4` MED, `3` LOW) paired with direct inspection of `ClassicalHeritageAtlas.lean`, `heritage-corpus-atlas/REPORT.md`, `verify_all_standalone.py`, `aletheia audit-check --lean-audit`, `3× -I` isolated verifier runs, R5 regression tests, and `BoolOp` AST mutation testing in an isolated `--shared` `/dev/shm` clone (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`6` Commit-Touched Files)

| File | SHA-256 |
|---|---|
| `README.md` | `71616a20e266623a53102cf34fee54b0d5f26e21f6ff691d786a59571f32d0e2` |
| `heritage-corpus-atlas/ClassicalHeritageAtlas.lean` | `ad92a3fec86d3784e2a43e48227bc6c863bf8c503fa30156429e0023ddd32c93` |
| `heritage-corpus-atlas/REPORT.md` | `de3a9a570bd739d54d89308327d62d5666568add639d7848a65179a1a1dc3cfc` |
| `heritage-corpus-atlas/s89_heritage_atlas_certificate.json` | `a1f939dda789c89b0f129cdaeb71f4b9f3f67ed22850d22d5deb3bbf4fa0b717` |
| `heritage-corpus-atlas/s89_heritage_atlas_oracle.py` | `7b1d0ed4f21662ff97b0eabd257639ecf82708a6ba09842f05ee022296c8b170` |
| `verify_all_standalone.py` | `54673a9d0834fb750db2195fbaccbf50c4e5bb61114cf899f98255d4324aa604` |

---

## 2. Deterministic & Hygiene Checks

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0` (`6` files changed, `+329/-96`).
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_all_standalone.py --json` produced bit-identical stdout across all 3 modes (`SHA-256 = f2811cdff2d35b87402f3cf5c8e56e956141f4f7eb4707e26b8981a1c0295c54`).
- **Regression Suite:** `python3 -I -B test_verify_all_standalone.py` exited `RC=0`.
- **Lean & Safety Scan (`aletheia audit-check . --lean-audit --allow-project-import ClassicalHeritageAtlas --safety-scan`):** `PASS` (`leak_count = 0`, `lean_findings_count = 0`, `safety_findings_count = 0`).
- **AST `BoolOp` Mutation Sweep (`verify_all_standalone.py` against `test_verify_all_standalone.py`):** `5 / 10` killed; `5` lines survived (`539, 623, 637, 639, 705`).

---

## 3. Blocking Findings (External Audit + Direct Inspection)

### Finding 1 (HIGH): `verify_all_standalone.py` Sets `live_corpus_recounted = True` on Failed Recounts
- **Location:** `verify_all_standalone.py:555-576, :638-645`
- **Details:** `verify_study` records errors when `live_proc.returncode != 0` (`:556-557`), `LIVE_SHA256_MISMATCH` (`:559-562`), or `LIVE_STDOUT_MISMATCH_VS_COMMITTED_CERTIFICATE` (`:563-565`), yet still executes `:570-573` and sets `live_corpus_recounted = True` whenever the parsed JSON contains `"live_corpus_recounted": true`. `main()` then computes `arabic_live_corpora_recounted` (`:638-645`) without checking `r["passed"]` or verifying zero errors occurred in the live stage.
- **Additional `verify_all_standalone.py` Gaps:**
  - `fpath.is_file()` (`:472`) has no `not fpath.is_symlink()` / `O_NOFOLLOW` symlink guard.
  - `:638-645` filters on `not r["recomputes_from_scratch_offline"]` (which evaluates vacuous `True` if empty, and does not match `supports_live_corpus_recount`).
  - `live_parsed.get(...)` (`:568-570`) and `standalone_parsed.get(...)` (`:523-527`) only catch `ValueError`, raising unhandled `AttributeError` if a non-dict JSON root (`[]` or scalar) is emitted.
  - `BoolOp` survivors (`539, 623, 637, 639, 705`) leave live/standalone boolean branches untested.

### Finding 2 (HIGH): `heritage-corpus-atlas/REPORT.md` Overclaims `"17/17` Public Universal (`∀`) Theorems"
- **Locations:** `heritage-corpus-atlas/REPORT.md:24, :115`; `heritage-corpus-atlas/ClassicalHeritageAtlas.lean:53, :242`
- **Details:** Both `REPORT.md:24` and `:115` claim `ClassicalHeritageAtlas.lean` proves `"17/17 public universal (∀) theorems"`. Direct inspection of `ClassicalHeritageAtlas.lean` confirms two of the 17 public `theorem` declarations—`k10_silo_cut_five_five_ladder` (`:53-59`) and `thabit_n3_composite_obstruction` (`:242-244`)—take zero variable or type binders and are closed ground propositions (`15` universal + `2` concrete ground propositions; `18` total incl. `private theorem mul_pos_of_pos` at `:25`).

### Finding 3 (MED): `heritage-corpus-atlas/REPORT.md` Overstates Lean Backing vs Actual Theorem Statements
- **Locations:** `heritage-corpus-atlas/REPORT.md:82, :94-95`; `heritage-corpus-atlas/ClassicalHeritageAtlas.lean:78-189, :677-681`
- **Details:**
  1. `h06` (Al-Kashi, `REPORT.md:82`) presents `"Cubic Lipschitz bound 1/37500 ≈ 0.00002667 < 1"` alongside the Lean companion, whereas `kashi_cubic_difference_factorization` (`ClassicalHeritageAtlas.lean:677-681`) proves only the algebraic polynomial factorization `x*x*x - y*y*y = (x - y)*(x*x + x*y + y*y)` without formalizing the bound or contraction.
  2. `REPORT.md:94-95` reports Foster `= 9` and `45/45` strict Schur compounding on the weighted $K_{10}$ mesh, whereas `ClassicalHeritageAtlas.lean` proves only `schur_3node_compounding_strict` (`:78`, 3 nodes) and `foster_uniform_kn_cleared` (`:130`, uniform weights); the full weighted $K_{10}$ results are Python-certified only.

### Additional Non-Blocking Observations (`external audit`, `REPORT.md`)
- `h00` primary anchor in `REPORT.md:22, :76` points to a catalog `schema_metadata.json` (`123` words) rather than a primary classical Arabic treatise; secondary anchors accounting for the `3,423,129 B` / `347,895`-word sum (`REPORT.md:22, :72`) are not enumerated individually in the table.
