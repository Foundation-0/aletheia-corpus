# Fast-Ship PR Task (Mistral 5 Flash): `Foundation-0/math0` — Cross-Family Operator Gold Veins & Premise-Audit Reopen Study for `openai/math` Dec 31 Families 388–391

You are shipping two completed, independently cross-verified studies (combined **9,572 exact `int`/`Fraction` checks**, 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/neon_cross_family_peel/`
   - `DEC31_CROSS_FAMILY_GOLD_MINING_SYNTHESIS.md`
   - `verify_neon_gold_veins.py` (`5,596` exact checks)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/reopen_archaeology/`
   - `SHATTERED_ASSUMPTION_REOPEN_AUDIT.md`
   - `verify_reopen_toy_checks.py` (`3,976` exact checks)

Target repo & directory: **`Foundation-0/math0`**, under:
`studies/dec31-cross-family-gold-veins-and-premise-reopens/`

## IMPORTANT SCIENTIFIC REFINEMENTS TO FOLD IN CLEANLY BEFORE SHIPPING
During live adversarial cross-checks, three sharp mathematical refinements were established — make sure the staged markdown notes (without breaking any verified script hash unless cleanly re-run and re-verified!) accurately reflect:
1. For `U = [[2,1],[1,1]]` (normal SPD) and diagonal damping `D`, `[D, U U^T] = 0` is *sufficient* for no `RD` norm gain, NOT necessary (`U = [[0,1],[-1,1]]` has no `RD` gain for any diagonal `D` despite `[D, U U^T] != 0`); the exact necessary & sufficient condition for arbitrary real `U = [[a,b],[c,d]]` (`Delta = ad - bc != 0`) is `a^2(c^2+d^2)/Delta^2 <= 1` and `d^2(a^2+b^2)/Delta^2 <= 1`, and for spectral radius `rho(RD) <= 1` across all diagonal dampings iff `-2 <= bc/Delta <= 0`.
2. In `SHATTERED_ASSUMPTION_REOPEN_AUDIT.md`, ensure `A-6` notes `65/16` and `1025/256` are `||R_k e_2||^2` (column squared norms), `A-5` notes that on `(Z/16)^2` the Cat map acts as a permutation (an `l^2` isometry), and `C-4` notes the no-reciprocal-eigenvalue-pair qualification (`G = diag(2, 1/2), M = [[0,1],[1,0]]`).
3. Rename files cleanly for public consumption (NO internal prefixes or model names!):
   - `CROSS_FAMILY_GOLD_MINING_SYNTHESIS.md`
   - `PREMISE_REOPEN_AUDIT.md`
   - `verify_cross_family_gold_veins.py`
   - `verify_premise_reopen_checks.py`
   - `README.md` (written in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, British spelling where natural, zero em/en dashes!)
   - `SHA256SUMS.txt` (verified with `sha256sum -c SHA256SUMS.txt`)

## Mandatory Public Hygiene & `V0` Gates (ZERO EXCEPTIONS)
1. Clone `Foundation-0/math0` freshly to `/tmp/ship_math0_dec31_reopens/` on branch `studies/dec31-cross-family-gold-veins-and-premise-reopens`.
2. Scrub EVERY staged file (`.md`, `.py`, PR title & body) of:
   - ALL `/home/` or username paths (`shahid`, `/Users/`, `expedition/scratch`)
   - ALL internal campaign IDs (`LPI-*`, `SOP-*`, `SOP27`, `Track S*`, `EXP-Q*`, `Swarm #*`, `KG-*`, `CS-*`, `AUDIT-*`, `OPUS56*`, `door2_closed_doors`, `PI_IDEAS_LEDGER`, `AUDIT_LOG`, `reopen-archaeologist`, `neon-why-peeler`, `def-conv-neon`)
   - ALL model/vendor/CLI names (`opus`, `claude`, `gpt`, `codex`, `astra`, `gemini`, `neon`, `mistral`, `vibe`, `devin`) — retain `openai/math` ONLY where required as upstream provenance!
   - ALL em dashes (`—`) and en dashes (`–`) in staged markdown files (`README.md` and edited prose) — verify with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <all_staged_md_files>` (MUST pass `0/0`!).
3. Run 3-mode byte-identical verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH staged Python scripts: identical stdout SHA-256 per script, `0 B` stderr, `PYCACHE=0`.
4. Generate `SHA256SUMS.txt` over all staged files (excluding `SHA256SUMS.txt`), confirm `sha256sum -c SHA256SUMS.txt`, commit, push, and open the PR via `gh pr create -R Foundation-0/math0` with an `apros`-checked PR body!
5. Write compact receipt (`<= 25L`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_DEC31_REOPENS_PR_RECEIPT.md`
   and delete `/tmp/ship_math0_dec31_reopens/`.
