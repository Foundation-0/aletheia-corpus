# Ship Verified Study PR (`VIBE-SHIP-ASTRA83`) -> `Moissanite-Labs/weft-loom`

Source bundle: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley`
Target repository: `Moissanite-Labs/weft-loom`
Target branch: `study/sparse-matching-cayley-gpu` (branched cleanly off `origin/main`)
Target directory inside repo: `studies/sparse-matching-cayley-gpu/`
Staging directory: `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/astra83_ship` (MUST be deleted before finishing!)
Receipt output: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/SHIP_ASTRA83_RECEIPT.md`
Execution mode: **STRICTLY CPU-ONLY** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `--jobs 2`). Open **1 PR ONLY** (do NOT open extra PRs or touch unrelated files).

## Mandatory Pre-Read (`apros` External Writing Gate)
Before drafting the PR title/body or touching any markdown prose, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
All public prose (`MANUSCRIPT.md`, `STUDY_GPU_REPORT.md`, PR title, PR body) MUST obey:
- Raz's voice & register (direct, dense, exact, honest about negative/null results, British spelling where natural, zero marketing fluff or stock intros)
- **ZERO** em-dashes (`—`) or en-dashes (`–`) anywhere in prose or PR body
- **ZERO** internal tracking IDs (`LPI-*`, `ASTRA-*`, `OPUS-*`, `EXP-*`, `SOP-*`, `AUDIT-*`, `PREREG-*`, `KG-*`, `CS-*`, `#45xx`)
- **ZERO** model, vendor, tier, or CLI names
- **ZERO** `/home/<user>` or local filesystem paths
- **ZERO** `@`-mentions
- End the PR body with the exact footer line:
  `Posted via an automated research workflow on behalf of ahrazzle.`
- Pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` with **`0/0` (exit 0)** on BOTH staged markdown files AND the **live fetched** GitHub PR title+body!

## STRICT CUSTODY INVARIANT (FAIL-CLOSED)
The 4 empirical GPU result files MUST be copied verbatim and verified **100% BYTE-IDENTICAL** (`sha256sum` & `cmp`) both in staging and in the final fresh shallow clone from GitHub:
- `GROUP_OOD_GPU.json`: `9ebe1557e1acfcaa7c1611663b3f9ab21052e85a764d18307673f2b23296d81d`
- `LM_RACE_GPU.json`: `fd0f5600c4fa901dbe82ef4eaaa7674383c13d74e43ce49a5c2c1a7d589f4eaf`
- `TRITON_GPU_BENCH.json`: `da9c6a3f59baeaa3128fcc05d2d0a61d2680621479c47018fdf98c873d056e6c`
- `curves.svg`: `a02582687f9fed211eb41c1ef70f8d1b4319cd985ab7e750d2a15b3201caee6b`

## Step-by-Step Procedure

1. **Stage Clean Clone:**
   - Remove any stale `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/astra83_ship` and clone `https://github.com/Moissanite-Labs/weft-loom.git` (or via `gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/astra83_ship -- --depth=1`).
   - Create and checkout branch `study/sparse-matching-cayley-gpu` off `main`.
   - Create `studies/sparse-matching-cayley-gpu/`.

2. **Copy Exact 15-File Manifest Bundle:**
   - Copy all 14 non-receipt source/data files listed in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/SHA256SUMS.txt` into `studies/sparse-matching-cayley-gpu/`, renaming `ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md` -> `STUDY_GPU_REPORT.md`.
   - Check `STUDY_GPU_REPORT.md` and `MANUSCRIPT.md` for any leftover reference to `ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md` or internal IDs; update filename references to `STUDY_GPU_REPORT.md` if needed.
   - Verify with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on BOTH `studies/sparse-matching-cayley-gpu/MANUSCRIPT.md` and `studies/sparse-matching-cayley-gpu/STUDY_GPU_REPORT.md`. If any `apros` issue (like a stray dash or duplicate phrase) is flagged in either markdown file, fix ONLY that wording cleanly while preserving EVERY number, theorem, citation, and honest verdict verbatim!
   - Do NOT edit any `.py`, `.json`, or `.svg` file! (Verify all `.py`, `.json`, `.svg` files match source bundle byte-identically via `cmp`.)

3. **Seal & Verify Bundle Inside Staging:**
   - Inside `studies/sparse-matching-cayley-gpu/`:
     - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2`
     - Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` (must output `checks 183728 killed 56 usage 9 PYCACHE=0`)
     - Run `sha256sum -c SHA256SUMS.txt` (must be `15/15 OK`)
     - Verify the 4 protected GPU files match the exact SHA-256 digests listed above
     - Verify `find . -name __pycache__ -o -name "*.pyc"` is empty (`0`)
     - Re-run `verify_apros_gate.py --dupes --strict` on `MANUSCRIPT.md` and `STUDY_GPU_REPORT.md` -> `0/0`.

4. **Draft PR Title & Body + Gate Check:**
   - Write a crisp, honest PR title and body (following `apros`, cross-linking `#99`, `#98`, and `#96` as related prior studies/issues in `Moissanite-Labs/weft-loom`).
   - Clearly summarize:
     - What was built & proved: $O(1)$-parallel-depth edge-colored sparse matching-Cayley orthogonal/unitary transport, exact rational algebra and representation-theoretic block obstruction (`S_5`, `A_6`, $183,728$ exact checks, $56/56$ mutation campaign kills, $9/9$ CLI usage tests), and fused Triton forward/backward kernels (noting honestly the post-timing CPU-verified $m=2$ bordered-solver fix).
     - Honest empirical GPU verdicts: **K1 FAIL, K2 FAIL, K3 FAIL** on RTX 4060 Laptop GPU — do NOT oversell! Highlight the key negative/mechanistic findings: fused Triton overhead vs small-block PyTorch at tested sizes, and why fixed-rotation sparse matching transport is absorbed into standard unconstrained linear layers (expectation-mismatch diagnosis).
     - Complete 15-file manifest + exact reproduction command (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`).
     - End with `Posted via an automated research workflow on behalf of ahrazzle.`
   - Save draft PR text to `/tmp/pr_astra83_draft.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict /tmp/pr_astra83_draft.md` -> MUST exit `0` (`0/0`) before opening PR! Delete `/tmp/pr_astra83_draft.md` after.

5. **Commit, Push, and Open 1 PR:**
   - `git status` check: ONLY files under `studies/sparse-matching-cayley-gpu/` (exact 15 files + `SHA256SUMS.txt` = 16 files total).
   - Commit cleanly with an honest message (zero internal IDs/model names), push `study/sparse-matching-cayley-gpu` to `origin`.
   - Open PR via `gh pr create -R Moissanite-Labs/weft-loom --base main --head study/sparse-matching-cayley-gpu ...`.

6. **Verify Live PR, CI Checks, Live `apros`, and Fresh Shallow Clone:**
   - Wait for CI checks on the PR (`gh pr checks <NUM> -R Moissanite-Labs/weft-loom --watch` or poll up to 5 min) and record exact CI status (ALL checks must PASS!).
   - Fetch the LIVE PR title & body via `gh pr view <NUM> -R Moissanite-Labs/weft-loom --json title,body`, write to `/tmp/pr_astra83_live.md`, run `verify_apros_gate.py --dupes --strict /tmp/pr_astra83_live.md` -> MUST be `0/0`! (If any issue, edit PR with `gh pr edit` and re-verify!) Delete `/tmp/pr_astra83_live.md`.
   - Clone branch `study/sparse-matching-cayley-gpu` fresh into `/tmp/verify_astra83_live/` (`--depth=1 --branch study/sparse-matching-cayley-gpu`), run:
     - `sha256sum -c SHA256SUMS.txt` (`15/15 OK`)
     - Exact 4-GPU-custody SHA check (all 4 byte-identical!)
     - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` (`checks 183728 killed 56 usage 9 PYCACHE=0`)
     - `PYCACHE=0`
   - Delete `/tmp/verify_astra83_live/` AND delete `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/astra83_ship/` completely and verify neither exists (`STAGING_ASTRA83_DELETED_OK`).

7. **Write Compact Shipping Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/SHIP_ASTRA83_RECEIPT.md` containing:
     - Live PR URL, PR number, branch name, head commit SHA
     - Exact CI check statuses
     - Live `apros` gate result (`0/0` on staged markdown + live PR text)
     - Fresh shallow clone verification (`15/15 SHA OK`, `4/4` GPU custody byte-identical, `183728 | 56 | 9 | PYCACHE=0`)
     - Cleanup confirmation (`STAGING_ASTRA83_DELETED_OK`).
