# Task: Apply Audit Fixes, Verify, Gate, and Ship Exact-Rational Tournament Flag-Algebra Certificates (`I(G_3) = 7/64`) to `Foundation-0/math0`

You are a CPU-only verification, prose-gating, and PR-shipping worker (`CUDA_VISIBLE_DEVICES=""` at all times).

## Source Assets
- Candidate study tree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra35_flag_algebras_exact/`
  - Contains `certificates/` (12 exact-rational JSON certificates: `G3`, `E7`, `P7`, `other7`, `E5`, `sandwich`, `twotop`, `cone`, `Reg7`, `C3`, `Mantel`, `two_triples`), `verify_flag_algebras.py`, `mutate_flag_algebras.py`, `generate_flag_algebras.py`, `audit_flag_algebras.sh`, `ASTRA35_FLAG_ALGEBRAS_REPORT.md`, `PRIOR_ART_FLAG_ALGEBRAS.md`, `verification.txt`, `mutation_audit.txt`, `parity.txt`, `SHA256SUMS`.
- Independent blinded audit directory (contains hardening patch and independent verifiers):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/flag_algebras_blinded_audit_r1/`
  - `candidate_hardening.patch` (fixes ALL 6 low/doc findings F1–F6: F1 AST allowlist for `math.{comb,factorial,gcd,prod}` + rejection of `__truediv__/__rtruediv__/__float__/__pow__/__rpow__`, F2 generic chunk folding + word-range check in `orbit_function`, F3 relative `__file__` fix in `read()`, F4 map malformed JSON / `RecursionError` / `UnicodeDecodeError` cleanly to `Rejected`, F5 E7 novelty disclosure noting Sikora-Kuc v3 App. B uncertified numerical remark `1.7` vs certified `64*U_E7 ~ 1.8843`, F6 Coregliano Lemma 3.2 anchor `#page=13`)
  - `independent_flag_algebras_recheck.py` (zero-shared-code pure-stdlib exact `Fraction` LDL^T verifier over all 456 unlabeled / 2,097,152 labeled 7-tournaments)
  - `check_boundaries.py` (`97`-test boundary suite — `97/97` passing with patch!)
  - `BLINDED_AUDIT_VERDICT.md` (reference for exact verified values, F1–F6 details, and novelty verifications — do NOT include internal audit metadata or model/vendor names in the PR!)
- Target GitHub repository: `Foundation-0/math0`
- Target branch: `feat/tournament-flag-algebra-certificates`
- Target study folder in repo: `studies/tournament-flag-algebra-certificates/`
- Receipt to write on completion: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_FLAG_ALGEBRAS_SHIP_RECEIPT.md`

## Mandatory Skills & Rules
1. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before drafting or editing any public markdown (`README.md`, `REPORT.md`, `PRIOR_ART.md`) or the PR body. Follow Raz's voice, concise register, British/clean cadence, and strict formatting discipline.
2. **WEIGHTS=0 & Size Hygiene**: Zero `.log`, `.pt`, `.pth`, `.bin`, `.safetensors`, `.npz`, `.npy`, `.so`, `.o` files. Confirm every staged file is compact (`<= 2 MB`).
3. **ZERO LEAKS (strict fail-closed)**: Across ALL staged files (code, comments, markdown, certificates, transcripts, SHA256SUMS) AND the PR title/body, there must be ZERO occurrences of:
   - Host paths (`/home/`, `/Users/`, username)
   - Internal sprint/track/agent/model/vendor/CLI names (`ASTRA`, `OPUS`, `CLAUDE`, `CODEX`, `GEMINI`, `VIBE`, `MISTRAL`, `SWARM`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`, `kaizen`, `aletheia`, `sprint_dec24`, `pure_math_physics`, `flag_algebras_blinded`, `CANDIDATE-FA`)
   - Em dashes (`—`) or en dashes (`–`) in prose/markdown/PR body (use `-`, `:`, commas, or parentheses)
   - GitHub `@`-mentions (`@username`) anywhere in files or PR body
4. **Honest Scientific Accounting (Carry All F1–F6 Fixes & Disclosures)**:
   - **Theorem 1 (`G3`, `N2` confirmed):** Exact closed-form inducibility **$I(G_3) = 7/64$** for Sikora-Kuc's 7-vertex pivot tournament $G_3 = H_{(RB)^3}$ (arXiv:2612.14000v3 §5.5), halving the previous `7/32` upper bound, with an exact 15-block PSD dual over all `456` unlabeled (`2,097,152` labeled) 7-tournaments where exact equality holds on **precisely the 10 locally transitive 7-tournaments**; quantitative stability (`slack >= 0.00917 > 1/125` on all non-tight 7-tournaments; rank-one weight `1/1000` PSD; `144/1000` coefficient verified) and carousel limit uniqueness via Coregliano (arXiv:1503.04124v2 `#page=13`, Lemma 3.2 — F6).
   - **3 additional `N2` certificates:**
     - `P7` (Paley 7-tournament): `5/817 <= I(P_7) <= 30844564081627/5040000000000000` (gap `< 2.151e-9`, strictly beating `120/19607` via Besevic Thm 1.1).
     - `other7` (third regular 7-tournament): `5/817 <= I(other7) <= 3710977427979/560000000000000` (`< 0.006626746`, first individual-type bound improving on `1/64`).
     - `E7`: `U_E7 = 29677956948497/1008000000000000` (`< 0.029442418`), **explicitly carrying F5 disclosure**: `64 * U_E7 ~ 1.8843`, whereas Sikora-Kuc v3 Appendix B remarks (uncertified numerically) that in their computations with odd $m$ the normalised $E_m$-density stayed below `1.7`; the `N2` tag holds relative to rigorous bounds (`C_7 ~ 0.0518`).
   - **`1` `N1` certificate:** `E5`: `16 * I(E_5) <= 493500608922449/315000000000000 < 1.5668` (first exact rational certificate matching/tightening Sikora-Kuc Appendix B's numerical `1.5668`).
   - **`7` `N0` controls:** `Reg7=1/64` (`26` tight), `C3=1/4` (`2` tight), `Mantel=1/2` (`2` tight), `two_triples=3/4` (`3` tight), plus conservative `sandwich`, `twotop`, `cone`.

## Step-by-Step Procedure

### Step 1: Clone & Inspect `Foundation-0/math0` in `$HOME/.cache/pr_stage/math0_flag_algebras/`
NEVER use `/tmp`!
1. `rm -rf "$HOME/.cache/pr_stage/math0_flag_algebras"` and clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0_flag_algebras/`.
2. Inspect `studies/` to match repo layout cleanly (`math0#505` / `math0#506` conventions).
3. Create branch `feat/tournament-flag-algebra-certificates` off `main`.

### Step 2: Stage Study + Apply ALL 6 Audit Fixes (`F1-F6`) + Independent Recheck Tools
Into `studies/tournament-flag-algebra-certificates/`:
1. Copy `certificates/` (all 12 JSON files), `verify_flag_algebras.py`, `mutate_flag_algebras.py`, `generate_flag_algebras.py`, and `audit_flag_algebras.sh` from `astra35_flag_algebras_exact/`.
2. Apply ALL FOUR code fixes (`F1`, `F2`, `F3`, `F4`) from `candidate_hardening.patch` cleanly to `verify_flag_algebras.py`!
3. Also copy `independent_flag_algebras_recheck.py` and `check_boundaries.py` from `flag_algebras_blinded_audit_r1/` into `studies/tournament-flag-algebra-certificates/`, adapting default paths cleanly so BOTH scripts run directly inside `studies/tournament-flag-algebra-certificates/` with ZERO hardcoded host paths, ZERO `flag_algebras_blinded` / `CANDIDATE-FA` / `CANDIDATE_REPORT` strings, pure stdlib, `0` bare `assert`s, `0` floats!
4. Sanitize all staged `.py`, `.sh`, and `.json` files for zero host paths, zero internal IDs, zero model/vendor/CLI names.
5. Draft clean public documentation following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - `README.md` (concise overview, Theorem 1 `I(G_3) = 7/64` + full 12-certificate table, quick commands to run all four verifiers)
   - `REPORT.md` (complete mathematical statement & proof architecture for Theorem 1 stability/uniqueness, exact flag multiplication, exact Bareiss & independent LDL^T PSD verification, lower-bound witnesses, mutation/boundary/3x-R4 summaries, F5 E7 disclosure, F6 `#page=13` anchor, honest scope limits)
   - `PRIOR_ART.md` (full prior-art comparison with Sikora-Kuc arXiv:2612.14000v3, Schubr, Besevic, Coregliano arXiv:1503.04124v2 `#page=13`, exact inequalities, and F5 disclosure)
6. Re-generate clean transcripts inside `studies/tournament-flag-algebra-certificates/` (`verification.txt`, `mutation_audit.txt`, `independent_recheck.txt`, `boundary_audit.txt`, `parity.txt`) via `python3 -I -B`, confirming ZERO host paths appear in any transcript!
7. Generate `SHA256SUMS` (sorted `LC_ALL=C`, relative paths inside `studies/tournament-flag-algebra-certificates/`, covering every staged file except `SHA256SUMS`).

### Step 3: Mandatory Verification & `apros 0/0` Gate (Pre-Push)
1. Run `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on:
   - `verify_flag_algebras.py` (`12/12` PASS, `0` floats/`/`/`**`/`assert` AST OK, byte-identical stdout, `0` stderr)
   - `independent_flag_algebras_recheck.py` (`12/12` PASS, exact match, `456` 7-tournaments / `2,097,152` labeled, byte-identical stdout, `0` stderr)
   - `mutate_flag_algebras.py` (`1,547/1,547` killed, `0` survivors, byte-identical stdout, `0` stderr)
   - `check_boundaries.py` (`97/97` PASS, `0` deviations, byte-identical stdout, `0` stderr)
2. Run `sha256sum -c SHA256SUMS` -> 100% OK.
3. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, `PRIOR_ART.md`, AND staged `$HOME/.cache/pr_stage/math0_flag_algebras_pr_body.md` -> fix every finding until **`0/0`** on ALL files!
4. Run strict zero-leak scan (`rg -inE '/home/|/Users/|shahid|ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|flag_algebras_blinded|CANDIDATE-FA|—|–'`) across the ENTIRE `studies/tournament-flag-algebra-certificates/` directory -> confirm **`0` hits**! Also confirm `0` `@`-mentions in `.md` files and PR body, `WEIGHTS=0`, and zero files `> 2 MB`.
5. Check `git status` -> ONLY `studies/tournament-flag-algebra-certificates/` added.

### Step 4: Push Branch, Open PR, Re-Fetch Live PR Body & Fresh-Clone Verify
1. Commit with a clean, leak-free commit message and push `origin feat/tournament-flag-algebra-certificates`.
2. Open PR on `Foundation-0/math0` using `gh pr create --base main --head feat/tournament-flag-algebra-certificates --title "..." --body-file "$HOME/.cache/pr_stage/math0_flag_algebras_pr_body.md"`.
   - PR body MUST end with: `Posted via an automated research workflow on behalf of ahrazzle.`
3. Re-fetch LIVE PR body (`gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > "$HOME/.cache/pr_stage/math0_live_pr_body.md"`) and run `verify_apros_gate.py --dupes --strict` + leak scan on `math0_live_pr_body.md` -> confirm **`0/0`**!
4. Fresh-clone verify in `$HOME/.cache/pr_stage/math0_flag_algebras_verify/`:
   - `sha256sum -c SHA256SUMS` -> 100% OK
   - `3x R4` on `verify_flag_algebras.py`, `independent_flag_algebras_recheck.py`, `mutate_flag_algebras.py`, `check_boundaries.py` -> exact matching SHA-256 digests, `0` stderr
   - Zero-leak scan + `WEIGHTS=0` -> PASS
5. Remove all temporary staging dirs (`rm -rf "$HOME/.cache/pr_stage/math0_flag_algebras" "$HOME/.cache/pr_stage/math0_flag_algebras_verify" "$HOME/.cache/pr_stage/math0_flag_algebras_pr_body.md" "$HOME/.cache/pr_stage/math0_live_pr_body.md"`).

### Step 5: Write Compact Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_FLAG_ALGEBRAS_SHIP_RECEIPT.md` with live PR URL, branch, commit SHA, file count, total size, all `3x R4` SHA-256 digests (both verifiers + mutation + boundary), `apros 0/0` gate results (all `.md` + staged & live PR body), fresh-clone verification status, and staging cleanup confirmation.
