You are shipping **PR #105** (`studies/factoring-trust-coupled-and-bounded/`) to **`Foundation-0/math0`** from the 7/7-audited deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/deliverable`

First read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/OPUS56_V30_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

### Strict Shipping Rules & Hygiene
1. **Clean Clone & Branch:** Clone `Foundation-0/math0` off latest `origin/main` into `/tmp/ship_math0_pr105` (delete `/tmp/ship_math0_pr105` when done!). Branch name: `feat/factoring-trust-coupled-and-bounded`.
2. **Copy Deliverable Cleanly:**
   - Copy ALL contents of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/deliverable/` (including `.gitignore`!) into `studies/factoring-trust-coupled-and-bounded/`.
   - **CRITICAL `Foundation-0/math0` `.gitignore` RULE:** Root `.gitignore` ignores `*.log`, and `deliverable/lean/` contains `build.log`, `axioms.log`, and `checker.log` which ARE listed in `SHA256SUMS`! After `git add studies/factoring-trust-coupled-and-bounded`, explicitly run `git add -f studies/factoring-trust-coupled-and-bounded/lean/build.log studies/factoring-trust-coupled-and-bounded/lean/axioms.log studies/factoring-trust-coupled-and-bounded/lean/checker.log` and confirm `git ls-files studies/factoring-trust-coupled-and-bounded` matches EVERY file in `SHA256SUMS`!
   - Verify `(cd studies/factoring-trust-coupled-and-bounded && sha256sum -c SHA256SUMS)` = **20/20 OK**!
   - Confirm ZERO `.lake/`, ZERO `__pycache__/`, ZERO binaries, ZERO `/home/` host paths, and ZERO internal IDs (`OPUS56`, `V30`, `LPI-`, `SOP-`, `SOP27`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/factoring-trust-coupled-and-bounded/README.md --dupes --strict` -> `0/0` PASS.
3. **Commit & PR Hygiene:**
   - Author & committer: `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`.
   - Draft PR title & body per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (zero em dashes, zero internal IDs/host paths/agent names, honest scope noting 94 theorems in `Init`-only Lean 4.37.1, 50 axiom-free / 44 standard axioms, `leanchecker --fresh` exit 0, independent 31-check Python verifier, credit to DeHerrera & Collier's Apache-2.0 `Cyphrme/factoring-trust`), ending with:
     `> Automated posting by agentic team with human oversight.`
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr105_body.md --dupes --strict` passes `0/0` BEFORE creating PR AND on the live read-back via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body`.
4. **Push, Open PR, Wait for 100% CI + CodeQL GREEN:**
   - Push branch & open PR against `Foundation-0/math0` `main` (DO NOT post anything to `Cyphrme/factoring-trust`!).
   - Poll `gh pr checks <num> --repo Foundation-0/math0` until EVERY check finishes **100% GREEN** (fix cleanly on the same branch if any check fails!).
5. **Cleanup & Receipt:**
   - Delete `/tmp/ship_math0_pr105`, `/tmp/pr105_body.md`, `/tmp/pr105_live.md`.
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/NANO_SHIP_OPUS56_V30_PR105_RECEIPT.md`
     with PR URL, PR number, commit SHA, `20/20 SHA256SUMS` status, live `apros 0/0` read-back, all CI + CodeQL check conclusions, and `Status: SHIPPED_100PCT_GREEN`.
