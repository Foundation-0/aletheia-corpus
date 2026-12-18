# PI-Approved Upstream Return PRs — `0thernes` Batch 3 (Non-Erdős Engineering/Physics Defects O01–O03)

You are an autonomous research engineer working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.
**PI EXPLICIT `SOP-23` PRE-APPROVAL GRANTED** for valuable, independently verified upstream PRs to past collaborator **`0thernes`**'s public repositories.

## Target Defects (Read Full Evidence First!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/0THERNES_CROSS_ORG_POLLINATION.md` and `0THERNES_CROSS_ORG_POLLINATION.json` FIRST to get exact repository names, commit SHAs, file paths, and reproduction witnesses for the top 3 verified outbound defects:
1. **`O01`** — `quantum_geometric_tensor` QR routine bug (returns `true` with `QR[1,0] = -1.3167170990806198` instead of exact `4` on pinned witness `770994aa8ddd858e6bb16eebb25250a7b9f67c96`).
2. **`O02`** — `xenophora` CGLE phase defect.
3. **`O03`** — `libirrep` Racah race / capacity defect.
*(Also check `O04` and `O05` in the report: if any of `O01–O03` is already fixed on live `main`/open PR or blocked by `CONTRIBUTING.md`/license, substitute the next verified defect from `O04–O05` ONLY if independently reproduced on live `main`!)*

## Strict Preflight & Engineering Bar (FAIL-CLOSED!)
For EACH target repo:
1. Verify live `main` HEAD, open PRs, non-`main` branches, `LICENSE`, and `CONTRIBUTING.md` via `gh api`.
   - If the bug is already fixed on live `main` or in an open PR, SKIP honestly (`SKIPPED_ALREADY_FIXED`).
   - If `CONTRIBUTING.md` requires explicit human contributor confirmation for AI-assisted PRs, push the clean branch to `ahrazzle/<repo>` and record `PENDING_HUMAN_REVIEW_CONFIRMATION` instead of clicking `gh pr create`.
2. Fork under `ahrazzle/` and clone into a fresh `/tmp/0thernes_b3_<name>` directory (clean up ALL `/tmp` dirs via `shutil.rmtree` before exit!).
3. Reproduce the exact defect BEFORE patching, confirm the failure witness independently, apply the cleanest minimal surgical fix, and add a focused regression test that FAILS on unpatched `main` and PASSES after the fix!
4. Run the repository's full native test suite + independent exact/mutation checks (`3x` R4 parity for Python files; clean build + sanitizer/tests for C++/Rust/C if applicable; `0` GPU runs, `0` Lake builds, `0` weights, `PYCACHE=0`).
5. **Public Hygiene & `apros` Voice (STRICT):**
   - Author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - Apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` to every commit message, code comment, and PR body (concise, technical, direct, exact repro & fix).
   - **ZERO** internal IDs (`LPI-*`, `SOP-*`, `O01..O05`, `I01..I12`, `Wave`, `CS-*`, `EXP-*`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** AI vendor/model names, **ZERO** `Co-Authored-By`.
6. Open each verified PR against `0thernes/<repo>` `main` (unless `CONTRIBUTING.md` requires human confirmation), check `MERGEABLE` and CI status (`gh pr checks`), and save a concise summary report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/0thernes_batch3_non_erdos/REPORT.md`.

## Receipt (`<=18L`)
Write exact 1-per-line receipt to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/0thernes_batch3_non_erdos_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/0thernes_batch3_non_erdos_ext_receipt.txt`
Include: `PRS_OPENED_COUNT`, `PR1_URL`, `PR2_URL`, `PR3_URL`, `SKIPPED_OR_HELD`, `TESTS_SUMMARY`, `HYGIENE=PASS`, `PYCACHE=0`, `GPU_RUNS=0`, `LAKE_BUILDS=0`, `WEIGHTS=0`, `CLEANUP_OK=YES`, `REPORT_PATH`.
