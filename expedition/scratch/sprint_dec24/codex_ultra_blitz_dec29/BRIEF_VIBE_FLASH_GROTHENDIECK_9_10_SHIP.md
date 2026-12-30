# Repair All Blinded-Audit Findings (F1–F7) & Ship `studies/grothendieck-real-9-10-complex-radial/` -> `Foundation-0/math0`

## Source Artifacts (CPU-only: `CUDA_VISIBLE_DEVICES=""`, ZERO Lean/GPU)
- Study source: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra22_complex_grothendieck/`
- Blinded audit verdict (read carefully for exact F1–F7 fixes!):
  `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/complex_kg_blinded_r1/BLINDED_AUDIT_VERDICT.md`
  (Also inspect `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/complex_kg_blinded_r1/finite_transfer_check.py` if present for the exact HJM Theorem 7.1 transferred rational bounds at $n=2..6$!)

## Mandatory Repairs Before Shipping (Apply ALL 7 Findings F1–F7!)
Work inside a clean fresh clone `$HOME/.cache/pr_stage/math0_kg_real910_complex_ship/` on branch `feat/grothendieck-real-9-10-complex-radial` off `origin/main` of `Foundation-0/math0`, placing ALL study files cleanly under `studies/grothendieck-real-9-10-complex-radial/` (do NOT modify source scratch files in `$B/astra22_complex_grothendieck/`!):

1. **F1 (MAJOR — Honest Scope & Prior-Art Framing):**
   - Add the finite-dimension transferred bound column from **Heilman–Jones–Malavolta (`arXiv:2609.25462`, Theorem 7.1)** ($n=2: 1.160778349648$, $n=3: 1.229010158722$, $n=4: 1.266782489288$, $n=5: 1.290830638180$, $n=6: 1.307503140526$) to the main findings table and §"Prior work" in `REPORT.md` and `README.md`.
   - Relabel complex orders 3–6 honestly: e.g. `IMPROVES_SHIFTED_BELOW_HJM_TRANSFER` ("improves the shifted-projection baseline; strictly below the transferred arXiv:2609.25462 Theorem 7.1 bound").
   - Headline **Real orders 9 and 10** ($K_G^{\mathbb{R}}(9) > 1.645078777822548$ vs critical cubic `1.640474...` / Gaussian `1.625708...`; $K_G^{\mathbb{R}}(10) > 1.657152619501032$ vs critical cubic `1.652675...` / Gaussian `1.639133...`) as the **two genuine finite-rank lower-bound improvements** (extending `Foundation-0/math0#502`'s $K_G(4..8)$ series to orders 9 and 10!), and state explicitly in §C4 that the complex radial-method ceilings (`1.219320120`, `1.251721780`, `1.271720860`, `1.285285390`) lie strictly **below** the transferred HJM Theorem 7.1 lower bounds, proving that single-radial-weight multipliers cannot match HJM Theorem 7.1 at orders 3–6 even with arbitrarily many harmonic levels!
2. **F2 (MINOR — Portable `run_parity.sh` & `SHA256SUMS`):**
   - Update `run_parity.sh` to accept an optional output directory argument (`OUT_DIR="${1:-.}"`) so it works cleanly from read-only directories too.
   - Ship a complete `SHA256SUMS` covering every study file (excluding `SHA256SUMS` itself).
3. **F3 (MINOR — Transparent Mutation Accounting):**
   - In `audit_mutations.py`, report **table/record-consistency kills** vs **mathematical-inequality kills** separately, AND add genuine mathematical-inequality mutants that bypass table equality checks so both categories are thoroughly exercised with `0` survivors! Re-run `audit_mutations.py` and save updated `audit_results.txt`.
4. **F4 (MINOR — Power `**` Float-Purity Check):**
   - Extend the float-purity check in `audit_mutations.py` to trace `**` (power) results as well (verifying zero `float` values ever appear from negative variable exponents!).
5. **F5 (MINOR — Proof Text in §C4):**
   - Add the one-sentence justification that $w \ge 0$ a.e. in $\mathcal{L}_d$ is automatic because radial functions of $|z_1|$ are orthogonal to every charge-one level, so the two inequalities force $w \ge |\lambda|$ a.e.
6. **F6 (MINOR — Proof Text in §E4):**
   - Add the explicit clause that for $0.1 \le X \le 0.19$, dropping the $j_0$ term in (6) uses $2 - \varepsilon(D_0 + \bar{Y}) \ge 0$, which holds trivially since $\varepsilon = 0.38$ and $D_0 + \bar{Y} \le 0.38$.
7. **F7 (MINOR — Separate Labels):**
   - Replace overloaded `NEGATIVE_BARRIER` on failed comparisons (complex 2 and global rows) with `BELOW_KNOWN`, reserving method-obstruction wording strictly for the proved §C4 ceilings.

## Zero-Tolerance Hygiene, Verification & PR Ship Protocol
1. **Exclude scratch/log/zip files:** Do NOT commit `BRIEF_*`, `*.log`, `*.zip`, or `__pycache__/`. Commit ONLY clean study files (`README.md`, `REPORT.md`, `verify_complex_grothendieck.py`, `audit_mutations.py`, `run_parity.sh`, `cert_*.json.gz`, `r4_plain.txt`, `r4_optimized.txt`, `r4_warnings.txt`, `audit_results.txt`, `SHA256SUMS`).
2. **Scrub ALL leaks across EVERY committed file:**
   - ZERO `/home/` paths (`git grep -n '/home/'` = `0`).
   - ZERO internal IDs (`ASTRA-22`, `ASTRA-17`, `OPUS-24`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `AUDIT-*`). Replace any `ASTRA-17` references cleanly with "the prior finite-rank meridian proof (`Foundation-0/math0#502`)".
   - ZERO model/vendor/CLI names (`codex`, `astra`, `claude`, `opus`, `gemini`, `mistral`, `vibe`, `openai`, `anthropic`, etc.) — also omit any model/vendor co-author trailer in the git commit message!
   - ZERO bare `assert` statements in all `.py` files (AST scan).
3. **`apros 0/0` Gate (MANDATORY):**
   - Read `$HOME/.agents/skills/apros/SKILL.md` and run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, staged `PR_BODY.md`, and re-fetched live PR body until **ALL FOUR pass with `0` failures and `0` warnings**!
   - End `PR_BODY.md` with: `Posted via an automated research workflow on behalf of ahrazzle.`
4. **3× R4 Parity, Mutation Audit & `SHA256SUMS`:**
   - Run `verify_complex_grothendieck.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES=""`), verify exit 0, empty stderr, byte-identical stdout (`r4_plain.txt == r4_optimized.txt == r4_warnings.txt`), run `audit_mutations.py` (`0` survivors, reporting both equality and inequality kill counts + `**` float-purity check), regenerate `SHA256SUMS` after final doc edits, and verify `sha256sum -c SHA256SUMS` passes `100%`.
5. **Push, Open PR & Fresh-Clone Verify:**
   - Push `feat/grothendieck-real-9-10-complex-radial` to `Foundation-0/math0`, open PR via `gh pr create`, re-fetch live PR body and confirm `apros 0/0`!
   - Fresh-clone the pushed branch into `$HOME/.cache/pr_stage/math0_kg_real910_fresh_verify/`, confirm `git grep -n '/home/'` = `0`, `sha256sum -c SHA256SUMS` = `100%` OK, and `3× R4` byte-identical stdout matching staged run!
   - Delete BOTH `$HOME/.cache/pr_stage/math0_kg_real910_complex_ship/` and `$HOME/.cache/pr_stage/math0_kg_real910_fresh_verify/` after verification.
6. **Write Final Ship Receipt** to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/GROTHENDIECK_REAL910_COMPLEX_MATH0_SHIP_RECEIPT.md`
   confirming PR URL, commit SHA, all F1–F7 fixes applied, `SHA256SUMS` (staged + fresh clone), `3× R4` SHA-256, mutation counts (inequality vs consistency), `apros 0/0` on all 4 texts, `0` leaks, and stage cleanup.
