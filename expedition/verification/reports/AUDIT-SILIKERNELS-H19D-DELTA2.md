# External & Deterministic Delta-2 Audit Report — `AUDIT-SILIKERNELS-H19D-DELTA2`

- **Audit ID / Queue Item:** `AUDIT-SILIKERNELS-H19D-DELTA2` (`#4037`)
- **Repository / Branch / Commit:** `publish/silikernels-h19d-smem-canary` (`HEAD = cd0af3ba623dcbd6ea376661f04d58a350909915`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:27:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`muse 1.4.25` (`muse-wonder-full-1.0`, `--reasoning-effort high`)** (`10,774 B`), independently verified via `3× -I` `verify_smem_canary_folded_fwht.py`, `test_smem_canary_folded_fwht_r5.py`, `aletheia audit-check --strict-ancestors`, and live AST/FIFO/energy repro probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`10` Changed Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-smem-canary-folded-fwht.yml` | `76363501fde7b5cca7ab7578b691e501a2604caeaf1be44658ceaf0713dcd31d` |
| `cuda/sm86/README_SMEM_CANARY_FOLDED_FWHT.md` | `071fb23f79dc5e06c73ed9d0836dffd364702b6dc821b1fbda6a13c99a21875d` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht.mk` | `085168339d6f37d4a08c28deb4b9978abf9c973892aec4785eda1a6b9280099d` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht_bench.cu` | `7a647bf7ffa7b61aa67ee2ca44288c184ca31ef0c70735fd35adfd753b89b67f` |
| `cuda/sm86/holosphere_smem_canary_folded_fwht_sm86.cu` | `80f983ef9cf71f78a4735cf60c30662eabce3ef77da9c2f4b94824cf9aa6fc23` |
| `cuda/sm86/run_smem_canary_folded_fwht_bpb_study.py` | `2f31cba742b52a0af6741e569da5b8b3109b7ec753e3e19d10153ea00c4b50f2` |
| `receipts/smem_canary_folded_fwht_ptxas_receipt.json` | `42cdcd74097ef520390c7db5133deffee8057b70fc412feff2c826a0341b1b07` |
| `receipts/smem_canary_folded_fwht_results.json` | `36953f904f68517423bf897457b304582a0ccf5b87975455b7a7f82f388efb8f` |
| `verify/test_smem_canary_folded_fwht_r5.py` | `259693737f87cf4e72b56127fd70593b37679a5a21140ba9d943e5d474e5beba` |
| `verify/verify_smem_canary_folded_fwht.py` | `556b76ff753a444e617ed009d9e107bb3a0d8095ceaead72b232a95500172e1f` |

---

## 2. Deterministic Verification & Positive Checks

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_smem_canary_folded_fwht.py --check --json` produced bit-identical output (`SHA-256 = 9a2297c3...`).
- **R5 & Hygiene:** `verify/test_smem_canary_folded_fwht_r5.py` passed (`Ran 5 tests in 4.339s — OK`, earlier `1.468s`); `aletheia audit-check --strict-ancestors` returned **`PASS`**.
- **Verified Positives:** `_read_regular_bytes_nofollow` (`:289-306`) rejected a non-regular FIFO cleanly without blocking via `O_NOFOLLOW | O_NONBLOCK` (`[NOT_REGULAR_FILE]`), `.__class__` and `import struct` were caught by `verify_pure_q_ast` (`SK12_AST_CAUGHT`), and executable SMEM / folded-FWHT invariants align across CUDA and receipts.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): `verify_pure_q_ast` Bypassable via Floating/Conversion Escapes
- **Locations:** `verify/verify_smem_canary_folded_fwht.py:173-196, :328-396`
- **Live Reproduction:** `SK12_AST_BYPASSED` succeeded without error for `'%.2f' % Fraction(1, 3)` (`ast.Mod`), `type(Fraction(1,1))('1.5')`, `from _operator import truediv`, and `json.loads(s, parse_float=None)` (`import _decimal` / `random.random()` / `format()` / `Fraction(s, 2)` via variable `ast.Name` / `json.load()` also evade `:173-185, :383-395`).

### Finding 2 (HIGH): Unpinned Corpus Digests in Receipt Verification
- **Locations:** `verify/verify_smem_canary_folded_fwht.py:828-834`; `cuda/sm86/run_smem_canary_folded_fwht_bpb_study.py:37, :473`
- **Details:** `verify_results_receipt` checks only `is_hex64(...)` on `corpus_manifest_sha256`, `corpus_train_bin_sha256`, and `corpus_eval_bin_sha256` (`:828-834`) without checking them against expected corpus hashes (`--allow-custom-corpus` exists in `bpb_study.py`).

### Finding 3 (HIGH): Missing Ancestor Symlink Protection & Unhardened Verifier Self-Read
- **Locations:** `verify/verify_smem_canary_folded_fwht.py:289-306, :1019-1025`
- **Details:** `_read_regular_bytes_nofollow` enforces `O_NOFOLLOW` on leaf opens only, while `verify_on_disk` builds paths directly (`repo_root.joinpath(...)`, `:1020-1024`) with no ancestor symlink checks and self-reads its own source via followed, uncapped `Path(__file__).resolve().read_text()` (`:1019`).

### Finding 4 (MED/LOW): Error-Exit Escape Paths, Energy Guard Misses/FPs, & Minor CUDA/Workflow Nits
- **Locations:** `verify/verify_smem_canary_folded_fwht.py:208-232, :321-325, :1019, :1079`; `.github/workflows/verify-smem-canary-folded-fwht.yml:19, :38`
- **Live Reproduction & Details:**
  1. `is_forbidden_energy_value` returned **`False`** on `'wattage: 45'` and `'2.25 A at 20 V'`, while flagging `'w/ tokens'` as **`True`**, and `is_forbidden_energy_key_name('empowerment_score')` returned **`True`** (`:208`).
  2. `main()` catches only `SmemCanaryVerifyError` (`:1079`), leaving self-read `:1019`, `json.dumps(..., indent=2)` (`:323`) `RecursionError`, and post-open `fstat`/`read` `OSError` unwrapped (`RC=1`).
  3. Workflow uses tag-pinned actions (`:19`) and omits itself from hygiene scans (`:38`); `_sm86.cu` reports first-lane/first-CAS diagnostic ordering and logical atomic counter semantics.
