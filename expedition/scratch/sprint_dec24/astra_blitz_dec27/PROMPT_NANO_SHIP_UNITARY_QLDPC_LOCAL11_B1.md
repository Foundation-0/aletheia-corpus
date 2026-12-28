# Task: Submit Batch 1 (12 Exact-Certified CSS qLDPC Codes) to `unitaryfoundation/qldpc-challenge`

You are a meticulous upstream PR engineer. The PI explicitly approved submitting our independently audited, exact-certified CSS qLDPC codes to `unitaryfoundation/qldpc-challenge` (`ahrazzle` already has 4 merged PRs `#18384, #18385, #18386, #18389` and 8 open PRs `#18451..#18460`).

## Source Data (READ-ONLY — NEVER mutate!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2/deliverable/data/codes/`
- Dedup manifest reference: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/UNITARY_QLDPC_DEDUP_MANIFEST.md` (Section 4 lists the 35 ready-now codes from this already-audited study, shipped in `Foundation-0/math0#389`).

## Batch 1 Scope: Top 12 Non-Duplicate Codes (Ranked by `kd^2/n` score and weight-6 priority)
Select the **first 12** non-duplicate codes from `local11_qldpc_sweep2/deliverable/data/codes/` prioritized as follows:
1. All **weight-6** codes in `local11_qldpc_sweep2/deliverable/data/codes/` (especially `[[115,10,9]]`, `[[164,10,13]]`, `[[186,12,13]]`, and any other `w=6` codes there).
2. Next, the highest `kd^2/n` **weight-7 and weight-8** codes in `local11_qldpc_sweep2/deliverable/data/codes/` (especially `[[230,62,11]]` w=8 `kd^2/n = 3751/115` and the other codes with `kd^2/n > 32`) until you have **12 codes total** for Batch 1!
- **SKIP** `bonus/` completely (`158-44-9` is already open PR `#18453`, `126-42-8-qc` is handled separately).
- **SKIP** any code that already matches an existing board entry or open PR in `(n,k,d,w)`! For any code sharing `(n,k,d)` with a higher-weight board entry (like `90-30-7-b`, `138-46-8-b`, `138-48-6-b`, `144-50-6-b`, `168-56-8-b`), use the `-b` slug (`--auto-slug`) as required by `SUBMIT.md`.

## Strict Upstream Protocol
1. **Isolated Workspace:** Work ONLY inside `$HOME/.cache/aletheia-snaps/unitary_qldpc_local11_b1/`. Clone `unitaryfoundation/qldpc-challenge` fresh (`--depth 1` or minimal clone), sync `ahrazzle`'s fork with upstream `main`, and inspect `SUBMIT.md` plus `gh pr view 18451 --repo unitaryfoundation/qldpc-challenge --json title,body,files` to match the exact working format (one code per PR: `codes/<slug>.json`, `notes/<slug>.md`, `certs/<slug>.json`).
2. **Pre-Submission Gate:** For EVERY code in Batch 1:
   - Verify exact CSS commutation `H_X H_Z^T = 0 (mod 2)`, exact `(n, k, d, w)`, and run `./qldpc gate codes/<slug>.json` and `./qldpc preflight --body-file <body_file>` (both MUST exit 0!).
   - If `./qldpc` requires `--peer-audit` or rejects a code for any reason (e.g. dominated on live `main` or timeout >120s), skip that code cleanly, document why in the receipt, and move on to the next code so you never hang!
3. **Mandatory External Writing Gate (`apros`) & Zero Leakage:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Zero `/home/` paths, zero internal IDs (`LOCAL11`, `LPI-`, `SOP-`, `sprint_dec24`, `aletheia`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes in every PR body and `notes/<slug>.md`!
   - End each PR body with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <body_file> --dupes --strict` (`0` failures, `0` warnings) on EVERY PR body BEFORE opening AND on live read-back (`gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body`) AFTER opening!
4. **Polite Pacing & Clean Teardown:**
   - Open the 12 PRs cleanly (brief 2–3s spacing between `gh pr create` calls to respect GitHub API rate limits).
   - Remove `$HOME/.cache/aletheia-snaps/unitary_qldpc_local11_b1/` and all `/tmp/` body files completely before exiting (`chmod -R u+w` first).
5. **Write Receipt:** Write your exact summary receipt (`<= 40 lines`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/NANO_SHIP_UNITARY_QLDPC_LOCAL11_B1_RECEIPT.md`
   listing every opened PR number, URL, `(n,k,d,w)`, slug, `apros` pass status, any skipped codes with reason, and the exact list of remaining unsubmitted `LOCAL11` codes for Batch 2 & Batch 3.
