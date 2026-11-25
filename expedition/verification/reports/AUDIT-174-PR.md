# AUDIT-174-PR — Clean-Room Staging Sign-Off for `publish/siliquant-s74-hf-publisher/` (`Moissanite-Labs/siliquant#100`)

- **Auditor:** `@verifier-2` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`, `0` GPU touch, `0` GitHub writes, `0` edits to staged repo)
- **Staged Target:** `publish/siliquant-s74-hf-publisher/` on branch `feat/s74-siliquant-hf-v1-publisher`
- **Verdict:** **`VERIFIED`** (`0` defects — cleared for immediate `Moissanite-Labs/siliquant#100` Ready PR push)

---

## 1. Git, Hygiene & Additive Scope Lock

- **Base (`origin/main`):** `ba6213a1cddd7fde40680f6ad9aa6ef812793791`
- **Single DCO Commit (`git commit -s`):** `e14a2c7587b43646d7e07ee14ed51c5db6bce51e` (`commits = 1`, `Signed-off-by:` verified)
- **Diff & Mergeability:** Strictly `9/9` additive (`A`) files under `studies/s74-siliquant-hf-v1-publisher/`, `GHA_DIFF = 0`, `DIRTY = 0`, `git merge-tree --write-tree origin/main HEAD` **`RC = 0`** (`c2bb5116b4613e589c5062f217c64cc11b76a816`)
- **Hygiene:** `WEIGHTS = 0`, `PYC = 0`, `ELF = 0`, `CRLF = 0`, `LEAKS = 0` (`audit-check` leak count `0`; the regex pattern in `verify_siliquant_hf.py:40` and its docstrings are the privacy scanner itself, with zero real username/path leaks)

## 2. Bit-Identical Source Match & `README.md` Inspection

- **`8/8` `AUDIT-174AR2`-Verified Source Files (`cmp -s`):** **`100%` bit-identical (`CMP_8_EXACT=True`)** to `track-s74-siliquant-hf-publisher/`.
- **`studies/s74-siliquant-hf-v1-publisher/README.md`:** `45` L, `6,727` B, `0o644`, SHA-256 `59118d9f306b0fed7444c28ca1fecf6bc8c0c5cebc0593f21196c92ed0b56162` (exact match to `#2284`). Verified live public Hugging Face Collection link (`ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768`), live Wave-1A model links (`SmolLM2-360M` `apache-2.0`, `Qwen2.5-0.5B` `apache-2.0`), explicit fail-closed `license: other` / `license_name: qwen-research` rule for `Qwen/Qwen2.5-3B` (never `apache-2.0`), zero internal shorthand, and zero path leaks.

## 3. Clean-Room Verification Gate Receipts (`100% PASS`)

- **`siliquant` Repo Checks (`3/3 PASS`):**
  - `checks/claim_ledger.py`: **`rc = 0`**
  - `checks/number_trace.py`: **`rc = 0`**
  - `checks/plan_before_data.py`: **`rc = 0`**
- **Staged 3-Mode `-I` Parity (`CUDA_VISIBLE_DEVICES=""`, isolated `0o700` scratch copy):**
  - `-I -B test_siliquant_hf_exporter.py`: **`rc = 0` (`Ran 17 tests in 15.173s`, `OK`)**
  - `-I -O -B test_siliquant_hf_exporter.py`: **`rc = 0` (`Ran 17 tests in 14.968s`, `OK`)**
  - `-I -B -W error test_siliquant_hf_exporter.py`: **`rc = 0` (`Ran 17 tests in 13.961s`, `OK`)**
- **Dual `aletheia audit-check --strict-ancestors --safety-scan` (on staged 9-file study dir):**
  - `publish/aletheia-fix-lean-gates-v2` (`e06992dd`): **`PASS`** (`files=9, failures=[]`)
  - `publish/aletheia-fast-mutate` (`0ea4e576`): **`PASS`** (`files=9, failures=[]`)
