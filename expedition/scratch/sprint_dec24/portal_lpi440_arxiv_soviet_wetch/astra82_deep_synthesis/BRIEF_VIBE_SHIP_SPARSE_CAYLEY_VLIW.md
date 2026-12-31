# VIBE-SHIP-SPARSE-CAYLEY-VLIW: Ship Audited Clean-Room Study to `Moissanite-Labs/weft-loom` + Summary Comment on `Moissanite-Labs/kernels#24`

## Mission
The blinded cross-family adversarial audit (`AUDIT_ASTRA82_VERDICT.md`, `a3c078189088`) returned **`VERDICT: PASS | P0: 0 | P1: 0 | P2: 3`**.
Ship the **exact audited clean-room bundle** (with ONLY the 3 minor P2 wording clarifications + clean public naming + `apros` prose polish, ZERO mathematical logic changes) as **ONE PR** to `Moissanite-Labs/weft-loom` and post **ONE concise summary comment** on `Moissanite-Labs/kernels#24`.

## Mandatory Pre-Read (Do First!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` (and check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`). Every public markdown file (`README.md`, `MANUSCRIPT.md`, PR body, issue comment) MUST pass `verify_apros_gate.py --dupes --strict` with `0` errors and `0` warnings (and MUST also be re-checked on the LIVE fetched GitHub PR body and live comment!).
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch/astra82_deep_synthesis/AUDIT_ASTRA82_VERDICT.md` (lines 1-51) for the exact 3 P2 wording fixes.
3. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch/astra82_deep_synthesis/build_blind_snap.py` to see how the clean public filenames (`verify_operators.py`, `mutate_operators.py`, `run_r4.py`, `bench_ring.py`, `audit_digits.py`, `RING_CPU.json`, `DIGITS_CPU.json`, `MANUSCRIPT.md`) were scrubbed and packaged cleanly!

## Source & Staging Directories
- Source directory (DO NOT modify source files directly; copy to staging):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch/astra82_deep_synthesis`
- Staging directory (MUST delete completely at the end after verifying live PR & fresh shallow clone!):
  `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/sparse_cayley_vliw_ship`
- Target repo & path:
  - Repo: `Moissanite-Labs/weft-loom` (clone into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/sparse_cayley_vliw_ship/weft-loom`)
  - Branch: `study/sparse-cyclic-cayley-vliw-audit`
  - Folder: `studies/sparse-cyclic-cayley-vliw-audit/`

## Exact Files to Include in `studies/sparse-cyclic-cayley-vliw-audit/`
1. `README.md` — concise, clean `apros`-compliant overview of the study (covering sparse cyclic Cayley Lie closure $g=\gcd(d,S)$ & $O(d|S|)$ ordered sparse cycle-Cayley orthogonal transport, VLIW tree-walk cut bounds excluding uniform hoisting at `854` cycles, and 1962 Alpha-Perceptron provenance / MNIST-10k reproduction, with exact replay commands and links to `Moissanite-Labs/weft-loom#98` and `#96`).
2. `MANUSCRIPT.md` — copied and scrubbed via the same clean-room scrub as `build_blind_snap.py` (ZERO internal IDs, ZERO model/vendor/CLI names, ZERO `/home/` paths, ZERO em/en dashes `—`/`–`, ZERO `@`-mentions), PLUS folding in ALL 3 P2 wording fixes from `AUDIT_ASTRA82_VERDICT.md`:
   - **P2.1 (`MANUSCRIPT.md` around line 238):** Replace `"proportional to 3 and 2"` with the exact scores `"3/13 and 1/7"`.
   - **P2.2 (`MANUSCRIPT.md` around line 208):** Add one clear scoping sentence noting that the partial-policy scan (`1,043` cycles at `m = 17..22` of 64 visits) covers the fifth-level restriction family, while the 13-op mix bound (`53,248 > 51,240`) and the pooled compute bound (`>= 1,037 > 854`) are policy-independent across the template family.
   - **P2.3 (`MANUSCRIPT.md` line 7):** Remove or replace internal scratch evidence-contract SHA-256 prefixes (which referred to local harvest files not in the repo) with clean public source descriptions (arXiv `2601.06793`, JPRS 37,803, LeCun et al. 1989/1998, public VLIW roofline specification).
   - Also check `MANUSCRIPT.md` with `verify_apros_gate.py --dupes --strict` (replace any em/en dashes `—`/`–` with ASCII hyphens/parentheses/commas/colons, ensure clean British/direct prose, zero leaked internal IDs or host paths).
3. `verify_operators.py` (from `verify_lpi440_operators.py`, with clean filenames, zero internal IDs — ZERO logic changes!).
4. `mutate_operators.py` (from `mutate_lpi440_operators.py`, pointing to `verify_operators.py` — ZERO logic changes!).
5. `run_r4.py` (adapted cleanly to the repo filenames `README.md`, `MANUSCRIPT.md`, `verify_operators.py`, `mutate_operators.py`, `bench_ring.py`, `audit_digits.py`, `RING_CPU.json`, `DIGITS_CPU.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt` — check that `run_r4.py --write --jobs 4` and `run_r4.py --check --jobs 4` BOTH exit 0 with `984 cases | 46 killed | 0 survivors | 0 misattributed | 0 caches`!).
6. `bench_ring.py` and `RING_CPU.json` (zero internal paths/IDs; confirm `bench_ring.py` replays exact deterministic residuals & drift256).
7. `audit_digits.py` and `DIGITS_CPU.json` (scrub any `/home/` dataset path in `audit_digits.py` or `DIGITS_CPU.json` if present — use CLI `--data-dir` / env var default instead of hardcoded home paths!).
8. `R4_RECEIPT.json` and `SHA256SUMS.txt` (generated strictly by `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 4`!).

## Strict Pre-Push Hygiene & Verification Gates
Before committing and pushing:
1. Run inside `studies/sparse-cyclic-cayley-vliw-audit/`:
   - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 4`
   - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4`
   - `sha256sum -c SHA256SUMS.txt` (100% OK)
   - Verify `find . -name "__pycache__" -o -name "*.pyc"` is empty!
2. Run a strict leak scan across the entire `studies/sparse-cyclic-cayley-vliw-audit/` directory AND staged PR body AND staged issue comment:
   - ZERO `/home/`, ZERO `shahid`, ZERO secrets/tokens
   - ZERO internal IDs (`LPI-`, `ASTRA-`, `OPUS-`, `EXP-`, `AUDIT-`, `Track S`, `SOP-`, `CS-`, `KG-`)
   - ZERO model/vendor/CLI names (`claude`, `opus`, `sonnet`, `gpt-6`, `astra`, `codex`, `gemini`, `mistral`, `vibe`, `devin`, `qwen`, `hermes`, `opencode`, `muse`)
   - ZERO em dashes (`—`) or en dashes (`–`) in PR body, issue comment, `README.md`, `MANUSCRIPT.md`
   - ZERO `@`-mentions anywhere
   - ZERO unlicensed third-party code copied (confirm 100% clean-room original code)
3. Run `verify_apros_gate.py --dupes --strict` on:
   - `studies/sparse-cyclic-cayley-vliw-audit/README.md`
   - `studies/sparse-cyclic-cayley-vliw-audit/MANUSCRIPT.md` (note: if `--dupes` flags intentional math notation, verify cleanly with `--strict`; aim for `0` errors / `0` warnings!)
   - Staged PR body markdown file
   - Staged `kernels#24` comment markdown file
   - Every GitHub PR body and comment MUST end with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`

## Shipping Steps
1. Push branch `study/sparse-cyclic-cayley-vliw-audit` to `Moissanite-Labs/weft-loom` and open PR targeting `main` (reference `Moissanite-Labs/weft-loom#98` and `#96` cleanly in the body, do NOT auto-close them!).
2. Fetch the LIVE PR body via `gh pr view <num> -R Moissanite-Labs/weft-loom --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the LIVE body (`0/0` PASS).
3. Wait up to 90s for GitHub Actions / PR checks (`gh pr checks <num> -R Moissanite-Labs/weft-loom`) and record status.
4. Perform a **fresh shallow clone** of `Moissanite-Labs/weft-loom` branch `study/sparse-cyclic-cayley-vliw-audit` into `/tmp/verify_sparse_cayley_clone` (or inside staging dir before cleanup), run `sha256sum -c SHA256SUMS.txt` and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4`, confirm 100% PASS and `PYCACHE=0`, then delete the clone!
5. Post ONE concise, technical `apros 0/0` summary comment on `Moissanite-Labs/kernels#24` (Breakthrough Tracker) highlighting the VLIW tree-walk cut bounds (`1,048` uniform / `1,043` partial 5th-level / `53,248 > 51,240` policy-independent mix exclusion + `>= 1,037` pooled compute floor vs `854` cycles) and linking the live `Moissanite-Labs/weft-loom` PR URL; fetch the LIVE comment and run `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
6. **MANDATORY CLEANUP:** Delete `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/sparse_cayley_vliw_ship` completely (`rm -rf`) and confirm `STAGING_SPARSE_CAYLEY_DELETED_OK`.

## Deliverable
Write a compact receipt (`<= 45` lines) at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch/astra82_deep_synthesis/SHIP_SPARSE_CAYLEY_VLIW_RECEIPT.md`
containing:
- Live PR URL, branch name, commit SHA, CI check status
- Live `Moissanite-Labs/kernels#24` comment URL
- `verify_apros_gate.py --dupes --strict` results on README, MANUSCRIPT, live PR body, and live comment
- Fresh shallow clone `sha256sum -c SHA256SUMS.txt` + `run_r4.py --check --jobs 4` exact output + `PYCACHE=0`
- Leak scan result (`0` leaks) + `STAGING_SPARSE_CAYLEY_DELETED_OK` confirmation.
