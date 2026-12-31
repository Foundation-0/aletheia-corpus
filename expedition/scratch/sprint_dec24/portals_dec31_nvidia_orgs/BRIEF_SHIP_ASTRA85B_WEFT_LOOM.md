# Ship Verified Study to `Moissanite-Labs/weft-loom`: `studies/quant-kl-gated-ssm-convergence/`

You are shipping a verified, blinded-audit-passed (`P0:0 | P1:0 | P2:1`) exact-arithmetic + SM_86 GPU-custody study to **`Moissanite-Labs/weft-loom`** as a clean pull request (`feat/quant-kl-gated-ssm-convergence`).

## Source Bundle & Non-Negotiable Custody Invariants
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/astra85_nvidia_quant_rl_ssm/`
- **ABSOLUTE IMMUTABILITY LOCK (ZERO GPU EXECUTION, ZERO BYTE CHANGES):**
  The following 3 GPU-custody files MUST remain **100% byte-identical** throughout the entire PR workflow (never run `gpu_validate_nvidia_convergence.py`, never touch GPU):
  1. `gpu_results.json` = `d34da1ab` (verify exact full SHA-256 from `SHA256SUMS.txt` before AND after!)
  2. `DESIGN.md` = `0b2afe8b` (verify exact full SHA-256 from `SHA256SUMS.txt` before AND after!)
  3. `gpu_validate_nvidia_convergence.py` = `9bcde7b6` (verify exact full SHA-256 from `SHA256SUMS.txt` before AND after!)
- Staging directory: `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/quant_kl_gated_ssm_weft_loom_ship/` (delete completely at the end and verify `test ! -e` -> `STAGING_ASTRA85B_ABSENT_OK`!).

## Exact Shipping Protocol (Strict Zero-Bloat, Zero-Leak, `apros 0/0`)
1. **Read Mandatory Writing Skill:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
2. **Inspect Target Repo Conventions:**
   - Clone `Moissanite-Labs/weft-loom` shallowly into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/quant_kl_gated_ssm_weft_loom_ship/repo` (`gh repo clone Moissanite-Labs/weft-loom ... -- --depth 1`).
   - Check recent `studies/` folders (e.g. `studies/sparse-matching-cayley` or latest merged/open PRs like `#99`, `#100`) to match directory layout and `README.md` structure.
   - Check `gh api repos/Moissanite-Labs/weft-loom/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT add duplicate `.github/workflows/codeql.yml`!).
3. **Copy Sealed Bundle & Run `apros` Gate:**
   - Copy all 14 manifested files + `SHA256SUMS.txt` from `astra85_nvidia_quant_rl_ssm/` into `studies/quant-kl-gated-ssm-convergence/`.
   - Write a crisp `studies/quant-kl-gated-ssm-convergence/README.md` (following `apros`, Raz's direct voice, zero hype, zero em/en dashes, zero internal IDs `LPI-*`/`SOP-*`/`ASTRA-*`/`OPUS-*`/`AUDIT-*`/`EXP-*`/`CS-*`/`K-*`, zero `/home/<user>` paths, zero model/vendor/CLI names, exact CPU-only replay command `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `STUDY_REPORT.md`, and `MANUSCRIPT.md`.
   - **If `STUDY_REPORT.md` or `MANUSCRIPT.md` already pass `0/0` hard failures:** DO NOT modify ANY of the 15 sealed files! Keep `README.md` outside `SHA256SUMS.txt` (or verify whether `run_r4.py --check` checks `inventory` against directory contents — **CRITICAL:** remember the delta audit noted `run_r4.py --check` enforces `Invalid: inventory` if a 16th file sits in the same directory! Check `run_r4.py` inventory logic carefully! If `run_r4.py` expects exact 15 files in its directory, place `README.md` in `studies/quant-kl-gated-ssm-convergence/README.md` and the 15 sealed files inside `studies/quant-kl-gated-ssm-convergence/bundle/` OR check how `weft-loom#99`/`#100` structured `README.md` + `SHA256SUMS.txt`! Wait: if we keep all 15 sealed files inside `studies/quant-kl-gated-ssm-convergence/bundle/` (or update `run_r4.py`? NO — NEVER modify `run_r4.py` unless strictly required; putting `README.md` at `studies/quant-kl-gated-ssm-convergence/README.md` and the 15 untouched sealed files in `studies/quant-kl-gated-ssm-convergence/bundle/` keeps ALL 15 sealed files 100% byte-identical AND makes `cd bundle && run_r4.py --check --jobs 2` pass with ZERO inventory error AND ZERO re-sealing!! Check if `STUDY_REPORT.md` and `MANUSCRIPT.md` pass `apros --dupes --strict` `0/0` first!).
   - **If `STUDY_REPORT.md` or `MANUSCRIPT.md` have ANY `apros --dupes --strict` hard failure:** fix the prose cleanly in `report.py` (preserving ALL math/numbers/disclaimers and the 3 GPU-custody files byte-identical!), update `CPU_PINS` in `run_r4.py` for the touched CPU script(s) if required, sync back to source dir, and re-run `assemble.py` + `run_r4.py --write --jobs 2` + `run_r4.py --check --jobs 2` + `sha256sum -c SHA256SUMS.txt` confirming `212/212` mutants killed, `0` survivors, `PYCACHE=0`, and all 3 GPU-custody SHAs 100% byte-identical!
4. **Leak & Cleanliness Check:**
   - Verify across ALL staged PR files: ZERO internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `P1-*`, `P2-*`, `CS-*`, `K-*`), ZERO `/home/<user>` or `/Users/<user>` paths, ZERO em/en dashes (`U+2013`/`U+2014`) in prose, ZERO `@`-mentions in prose, ZERO `__pycache__`/`*.pyc` (`PYCACHE=0`), ZERO model weights/binaries.
   - Note: `ALETHEIA_RESOURCE_GUARD_ACTIVE` in immutable `gpu_validate_nvidia_convergence.py` and its live-extracted references in docs/cert is an expected host-guard env var (explicitly documented per delta audit); do NOT break GPU-custody immutability over it.
5. **Draft PR Body (`apros 0/0`), Push Branch & Open PR:**
   - Draft PR body to `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/quant_kl_gated_ssm_weft_loom_ship/PR_BODY.md`:
     - Concise summary of the study (quantization-step non-commutativity `[Q, D] != 0` `209/1000`, upward-E2 `49 -> 54` with explicit float64 attribution disclaimer, KL-gated policy convergence, rank-1 SSM/WY/SPD exact arithmetic, and SM_86 GPU custody).
     - **External trust anchor (resolving delta audit N1 P2!):** Include the complete verbatim 14-file `SHA256SUMS.txt` table AND the 3 immutable GPU-custody digests (`gpu_results.json`, `DESIGN.md`, `gpu_validate_nvidia_convergence.py`) directly in the PR description so the root manifest is pinned outside the bundle!
     - Exact CPU-only replay command and exact R4 counts (`212/212` mutants = `176` input + `36` source, `3` modes, `8` usage probes, `PYCACHE=0`).
     - Exact closing line: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Run `verify_apros_gate.py --dupes --strict PR_BODY.md` (`0/0` hard failures required!).
   - Create branch `feat/quant-kl-gated-ssm-convergence`, commit cleanly, push (`git push -u origin feat/quant-kl-gated-ssm-convergence`), and open PR via `gh pr create --repo Moissanite-Labs/weft-loom ...`.
6. **Verify Live PR, CI & Fresh Shallow Clone:**
   - Fetch live PR body via `gh pr view <num> --repo Moissanite-Labs/weft-loom --json body --jq .body` and re-run `verify_apros_gate.py --dupes --strict` (`0/0` hard failures!).
   - Wait for all CI checks on the PR (`gh pr checks <num> --repo Moissanite-Labs/weft-loom --watch`) until ALL checks are green (fix cleanly if any check fails!).
   - Perform a fresh shallow clone of branch `feat/quant-kl-gated-ssm-convergence` into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/quant_kl_gated_ssm_weft_loom_ship/verify_clone` and run:
     - `sha256sum -c SHA256SUMS.txt` (`14/14 OK`)
     - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` (`R4 CHECK PASS`, `212/212` mutants killed)
     - confirm exact byte-match of all 3 GPU-custody SHAs + `PYCACHE=0`.
7. **Cleanup & Receipt:**
   - Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/SHIP_ASTRA85B_WEFT_LOOM_RECEIPT.md` containing PR URL, commit SHA, CI status table, verbatim 3 GPU-custody SHAs, fresh-clone R4 output, staged & live `apros 0/0` table, and staging cleanup proof.
   - Delete `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/quant_kl_gated_ssm_weft_loom_ship/` completely and verify absent (`STAGING_ASTRA85B_ABSENT_OK`).
