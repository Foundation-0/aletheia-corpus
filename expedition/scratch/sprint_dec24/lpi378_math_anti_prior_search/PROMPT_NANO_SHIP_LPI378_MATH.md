You are applying 3 small pre-ship hygiene fixes (zero mathematical changes!) and shipping the audited Zeckendorf carry-free duality & blind-chart obstruction study to `Foundation-0/math0` as a clean pull request.

### Source Material
- Audited deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_math_anti_prior_search/deliverable/`
- Audit verdict (`PASS_WITH_MINOR_FIXES`, 0 mathematical failures, 56/56 Lean theorems with only `{propext, Quot.sound}`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_math_anti_prior_search/AUDIT_FLASH_VERDICT.md`

### Target Repository & Branch
- Repo: `Foundation-0/math0`
- Branch: `study/carry-free-zeckendorf-duality` (branch cleanly from latest `origin/main` in a clean temp clone `/tmp/ship_lpi378_math` — delete `/tmp/ship_lpi378_math` after pushing and verifying!)
- Target path inside repo: `studies/carry-free-zeckendorf-duality/`
- Do NOT touch any files outside `studies/carry-free-zeckendorf-duality/`.

### Exact Pre-Ship Steps
1. Clone `Foundation-0/math0` fresh into `/tmp/ship_lpi378_math`, create branch `study/carry-free-zeckendorf-duality`, copy all files from `deliverable/` into `studies/carry-free-zeckendorf-duality/` (NEVER include `.lake/` or `*.olean` build caches!).
2. Apply ALL THREE hygiene fixes from `AUDIT_FLASH_VERDICT.md` Section 3 inside `studies/carry-free-zeckendorf-duality/`:
   - **Fix 1:** Rename `WHY_PEEL_AND_THEOREMS.md` to `PROOFS_AND_THEOREMS.md`, and update all filename references in `README.md` and `FINDINGS.md`.
   - **Fix 2:** In `PROOFS_AND_THEOREMS.md`, replace the section header `## Recursive why-peel` with `## Structural derivation` and replace `"accompanying peel"` with `"accompanying analysis"`. Ensure ZERO occurrences of `why-peel` / `Why-Peel` / `WHY_PEEL` remain anywhere in `studies/carry-free-zeckendorf-duality/`.
   - **Fix 3:** In `PROOFS_AND_THEOREMS.md` around lines 170-172, remove ALL five internal scratch paths (`eim1_pure_math_opus56/...`, `astra_eim1_bare_chip_and_laver/...`, `phi_keystone_continuum_strike/...`, `opus56_laver_second_order/...`, `portal_dec26_conjectures_laver/...`) and reword neutrally without referencing internal/private directories or vendor/model names (`opus56`, `astra`, etc.). Check if `Math0/Frontier/OEIS/A373359.lean` exists in `Foundation-0/math0`; keep that path only if it actually exists in the repo, otherwise mention OEIS A373359 cleanly.
3. Regenerate `SHA256SUMS` inside `studies/carry-free-zeckendorf-duality/` (covering all non-cache deliverable files, excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits 0!
4. Run independent post-fix verification inside `studies/carry-free-zeckendorf-duality/`:
   - Confirm 0 bare `assert`s in `.py` files and confirm 3-mode Python parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `verify_exact_oracle.py` (matches `results.json`).
   - Confirm forbidden-string grep returns ZERO hits across the entire `studies/carry-free-zeckendorf-duality/` tree: `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `why-peel`, `WHY_PEEL`, `opus`, `astra`, `claude`, `codex`, `gemini`, `mistral`, and U+2014 em-dashes (`—`).
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `PROOFS_AND_THEOREMS.md` (must exit 0 with 0 failures!).
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, then draft `/tmp/pr_body_zeckendorf.md` in crisp, grounded, Raz-clean prose:
   - Zero em-dashes (U+2014), zero internal IDs, zero `/home/` paths, zero hype.
   - Highlight the verified headline theorems & exact counts:
     - Corner-deficit identity $2 F_n - F_{a+1} F_{b+1} = F_{a-2} F_{b-2}$ ($a,b \ge 2, a+b = n+1$).
     - For every $N \ge 4$ with $F_{n+1} < N \le F_{n+2}$, the carry-free Zeckendorf rectangle peak area $\max |A||B|$ ($|A|,|B|\ge 2$) equals $2 F_n$, AND the exact number of ordered inclusion-maximal carry-free rectangles ALSO equals $2 F_n$ via an explicit bijection.
     - Across 8 numeration systems (`Zeckendorf`, `Lucas`, `binary`, `ternary`, `decimal`, `Pell`, `Tribonacci`, `plastic`) over 125 cutoffs ($N=4..128$), peak = maximal-count holds on `[125, 0, 125, 0, 0, 0, 1, 5]` (only Zeckendorf and binary hit `125/125`).
     - Minimal $1+3=4$ failure breaking Beatty-floor and reflected-$A_3$ transfer; across 19,173,960 triples per law in $A_1..A_8$, only the $m+1$ low-prefix masks preserve every Laver product.
     - 56 named Lean 4 theorems (`lean/AntiPriorChartObstruction.lean`), kernel-replayed via `leanchecker --fresh`, axiom footprint at most `{propext, Quot.sound}` (zero `Classical.choice`, zero `sorry`, zero custom axioms), C++ + Python 3-mode parity exact, `SHA256SUMS` verified.
   - End `/tmp/pr_body_zeckendorf.md` with the exact once-per-thread footer:
     `> Automated posting by agentic team with human oversight.`
   - Verify `/tmp/pr_body_zeckendorf.md` passes `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py /tmp/pr_body_zeckendorf.md --dupes --strict` with 0 failures!
6. Commit cleanly, push `study/carry-free-zeckendorf-duality`, and open the PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/carry-free-zeckendorf-duality --title "Add carry-free Zeckendorf peak-count duality and blind-chart obstructions" --body-file /tmp/pr_body_zeckendorf.md`.
7. Live verification:
   - Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/live_pr_body_zeckendorf.md` and run `verify_apros_gate.py /tmp/live_pr_body_zeckendorf.md --dupes --strict` (0 failures!).
   - Check CI status (`gh pr checks <num> --repo Foundation-0/math0`, waiting up to ~120s for checks to finish).
   - Clean up `/tmp/ship_lpi378_math` and `/tmp/*zeckendorf*`.
8. Write a concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_math_anti_prior_search/NANO_SHIP_LPI378_MATH_RECEIPT.md`
   containing: PR URL, PR number, branch, commit SHA, all 3 hygiene fixes confirmed, `SHA256SUMS` count, `apros` local+live results, and exact CI check states.
