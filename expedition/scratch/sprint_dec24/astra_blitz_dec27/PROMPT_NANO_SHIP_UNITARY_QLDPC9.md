# Task: Submit Nine Exact-Certified CSS qLDPC World-Record Codes to `unitaryfoundation/qldpc-challenge`

You are a clean upstream PR engineer. The PI explicitly approved submitting our independently verified, exact-certified CSS qLDPC record codes to `unitaryfoundation/qldpc-challenge` following the exact repo schema and our prior accepted/open submission pattern (`unitaryfoundation/qldpc-challenge#18384..#18389`).

## Nine Verified Source Codes (ALL PASSED Independent Blinded Verification!)
1. **`[[158, 44, 9]]` (w=8, `kd^2/n = 1782/79 = 22.5570`):** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/deliverable/`
2. **`[[152, 16, 11]]` (w=7, `kd^2/n = 242/19`):** from same `local3_qldpc_records/deliverable/`
3. **`[[120, 12, 11]]` (w=7, `kd^2/n = 121/10`):** from same `local3_qldpc_records/deliverable/`
4. **`[[138, 12, 11]]` (w=6, `kd^2/n = 242/23`):** from same `local3_qldpc_records/deliverable/`
5. **`[[96, 16, 9]]` (w=8, `kd^2/n = 27/2`):** from same `local3_qldpc_records/deliverable/`
6. **`[[94, 26, 7]]` (w=8, `kd^2/n = 637/47`):** from same `local3_qldpc_records/deliverable/`
7. **`[[118, 10, 10]]` (w=6, `kd^2/n = 500/59`):** from same `local3_qldpc_records/deliverable/`
8. **`[[116, 8, 11]]` (w=6, `kd^2/n = 242/29`):** from same `local3_qldpc_records/deliverable/`
9. **`[[126, 42, 8]]` (w=8, `kd^2/n = 64/3 = 21.3333`):** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud1_qldpc_126_42_8_w8/deliverable/`

*(Source directories are READ-ONLY — NEVER mutate them!)*

## Strict Upstream Protocol
1. **Inspect Upstream Format & Prior PRs FIRST:**
   - Work ONLY inside an isolated temp clone `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc9_submit/`. Delete it completely when done.
   - Run `gh pr view 18384 --repo unitaryfoundation/qldpc-challenge --json title,body,files,headRefName` (and check `#18386`) plus read `CONTRIBUTING.md`, `README.md`, and any validation script / GitHub workflow in `unitaryfoundation/qldpc-challenge` to match the EXACT file format, directory layout, metadata JSON/YAML, and one-PR-per-code (or batch) policy required by `unitaryfoundation/qldpc-challenge`!
2. **Fresh Live-Board Dominance Check BEFORE Opening Each PR:**
   - Check the latest `main` branch of `unitaryfoundation/qldpc-challenge` (and open PRs by `ahrazzle`) to confirm:
     (a) NO duplicate PR already exists for any of these 9 parameter triples `(n, k, d, w)`.
     (b) Each code STRICTLY improves the live `main` board (or adds an exact-certified record entry per the repo's exact rules). If any of the 9 codes is already matched/beaten on live `main`, SKIP that code cleanly and record why in your receipt!
3. **Run Upstream Local Validator (if present) on Every Submission:**
   - Run whatever verification script `unitaryfoundation/qldpc-challenge` uses in CI (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`) on every staged submission before pushing. Verify commutation $H_X H_Z^T = 0 \pmod 2$, exact `(n, k, d, w)`, and zero extra/stray files.
4. **External Writing Gate (`apros`) & Zero Leakage:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Zero `/home/` paths, zero internal IDs (`LPI-`, `SOP-`, `LOCAL3`, `CLOUD1`, `sprint_dec24`, `aletheia`), zero model/vendor/CLI names, zero em-dashes.
   - End each PR body with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <body_file> --dupes --strict` (0 failures, 0 warnings) on EVERY PR body BEFORE opening AND on live read-back (`gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body`) AFTER opening!
5. **Submit Cleanly & Record CI Status:**
   - Push each branch to `ahrazzle`'s fork of `unitaryfoundation/qldpc-challenge` (sync fork with upstream `main` first!) and open each PR against `unitaryfoundation/qldpc-challenge:main`.
   - Wait briefly (up to 60s on the last PR) and record all live PR numbers, URLs, commit SHAs, CI check statuses, and any skipped codes.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/unitary_qldpc9_submit/` and all temp body files.
6. **Write Receipt:** Write your complete receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/NANO_SHIP_UNITARY_QLDPC9_RECEIPT.md`.
