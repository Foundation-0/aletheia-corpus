ALETHEIA-SCOPE: systems

# EXP-LPI119-DUAL — Exact Integer Farkas Certificate Compression & Minimal-Support Lower Bounds on Zarankiewicz 13x15 Incidence Duals (Exact-Z/Q Verifier, SOP-27 Peel & math0 PR)

You are an autonomous discrete-mathematics & verification systems engineer executing **`EXP-LPI119-DUAL`** (second top-ranked pure-math strike from our `LPI-119` portal excavation of `JENW1N/zarankiewicz-13x15-certificates`).

## Primary Inputs (Read Before Starting)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_jenw1n/` — especially `portal_jenw1n_receipt.txt`, `PORTFOLIO_VALUE_AUDIT.md`, `FUTURE_BACK_UNLOCKS.md`, `verify_portal_jenw1n.py`, and `PORTAL_JENW1N_CERT.json` (which already found `27` smaller integer duals saving `44` nonzeros across the `6,019` duals in `JENW1N/zarankiewicz-13x15-certificates`, plus `2,234` further cases to translate to exact `S154` Farkas form!).
2. Clone `https://github.com/JENW1N/zarankiewicz-13x15-certificates.git` read-only via HTTPS into `$HOME/.cache/aletheia-work/jenw1n-zarankiewicz-ro` to access the exact published dual certificates, and `rm -rf` it before exiting!
3. Check our existing `S154` Farkas duality conventions in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (search `rg -l "Farkas\|S154" [REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/ [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ | head -n 20`) so the certificate translation is exact and schema-compatible.
4. Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL public GitHub prose.

## Hard Constraints & Hygiene
- **100% Pure Combinatorics & Exact Integer Linear Duality ONLY.**
- **`THIRD_PARTY_PRS=0`:** Push ONLY to `Foundation-0/math0` (credit `JENW1N/zarankiewicz-13x15-certificates` accurately; NEVER open PRs/issues on `JENW1N`).
- **`LAKE_BUILDS=0`:** Host `MemAvailable < 8 GiB`; do NOT run `lake build` or `leanchecker`, and keep child process peak RAM `< 600 MiB`!
- **`SPEND_USD=0`:** Zero paid API/cloud calls.
- **Exact Verification (`Laws 3 & 4`):** Pure exact integer / `fractions.Fraction` arithmetic (`0` floats in certificates/proofs!), ZERO bare `assert`s, `3× -I` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), `$HOME/.local/bin/aletheia audit-check --safety-scan PASS` (`0` findings).
- **Public Hygiene:** Author+committer `Ahraz Arifuddin <shahid@askaconsult.com>`, `0` `Co-Authored-By` trailers, `0` internal IDs (`LPI-*`, `EXP-*`, `SOP-*`, `K-*`, `S154`, `Track *`), `0` AI vendor/model names, `0` `/home/<user>` paths, HTTPS clone in `$HOME/.cache/aletheia-work/math0-lpi119-dual` + `rm -rf` all clones post-push (`CLEANUP_OK`).

## Mathematical & Verification Objectives (Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi119_zarankiewicz_duals/`)
1. **Complete Exact Farkas Translation Across the Full Certificate Corpus:**
   - Translate ALL `27` already-compressed replacements AND ALL `2,234`+ (or full `6,019`!) Zarankiewicz $13 \times 15$ integer duals from `JENW1N/zarankiewicz-13x15-certificates` into a single canonical, exact integer Farkas certificate format $y^\top A \ge c^\top$, $y^\top b < \text{target}$ (or exact inequality convention of the incidence polytope) with ZERO sign drift and ZERO acceptance drift!
   - Re-verify every single translated dual independently from scratch in exact integer arithmetic (no shortcuts, no floating-point tolerances!).
2. **Exact Sparsity / Support-Size Compression & Structural Lower Bounds (`N1` Discovery!):**
   - Go beyond the initial `27` replacements (`44` nonzeros saved): run an exact integer support-minimization / redundant-row-elimination / exact Gomory–Farkas tightening pass across the ENTIRE certificate corpus (`6,019` duals!) using exact integer arithmetic (`fractions.Fraction` / integer LP pivoting / exact subset pruning — fast, deterministic, `< 500 MiB` RAM!).
   - Measure exact total duals strictly compressed, total nonzeros saved, total $L_1$-norm reduction, AND **prove exact structural lower bounds on minimal Farkas dual support size** (and exact characterization of irreducible/extremal facets vs. reducible positive combinations!).
   - Explicitly separate `N0` (the upstream $z(13, 15; 2, 2)$ certificate corpus & known value by `JENW1N`) from `N1` (new exact Farkas canonicalization, provable support-size lower bounds, and strict exact certificate compressions)!
3. **Zero-Shared-Code Verifier (`verify_zarankiewicz_farkas.py`) & Adversarial Controls:**
   - Verify the complete compressed Farkas certificate set (`CERT.json` — keep shipped public repo compact: include exact reproducible certificate summary + all compressed witness duals & structural lower-bound proofs cleanly without committing bloated multi-hundred-MB raw dumps!).
   - Include `>= 8` adversarial mutation kills (sign flip on a dual multiplier, `-1` entry violating nonnegativity, off-by-1 objective bound, deleted mandatory support row, dropped incidence constraint, perturbed right-hand side, acceptance drift on a valid feasible incidence matrix, etc.) that MUST fail when mutated.
   - Enforce `3× -I`, `SHA256SUMS`, and `$HOME/.local/bin/aletheia audit-check --safety-scan PASS` (`0` findings).
4. **Mandatory `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`) + `LPI-103` `FUTURE_BACK_UNLOCKS.md`:**
   - Write `SOP27_WHY_PEEL_LPI119_ZARANKIEWICZ_DUALS.md` (`BEDROCK_MARKER: YES`) and `FUTURE_BACK_UNLOCKS.md`, and clear `K-15` cleanly via `breakthrough_autopeel_check.py --mark-peeled lpi119_zarankiewicz_duals --treatise ...` (and `__emergence` if flagged).
5. **Ship Clean Public PR to `Foundation-0/math0` (`SOP-11b`, `apros`):**
   - Branch `feat/zarankiewicz-13x15-farkas-duals`, study directory `studies/zarankiewicz-13x15-farkas-duals/` (`README.md`, `THEOREMS.md`, `WHY_PEEL_ANALYSIS.md`, `FUTURE_BACK_UNLOCKS.md`, `verify_zarankiewicz_farkas.py`, `CERT.json`, `SHA256SUMS`) + path-scoped 3-mode CI `.github/workflows/verify-zarankiewicz-13x15-farkas-duals.yml`.
   - Verify `3× -I`, `sha256sum -c SHA256SUMS`, and `aletheia audit-check --safety-scan` inside the clone before pushing; open PR via `--body-file - <<'EOF'`; post concise `apros` note to `Foundation-0/math0#54`; `rm -rf` ALL clones (`jenw1n-zarankiewicz-ro` and `math0-lpi119-dual`, `CLEANUP_OK`).
6. **Final Receipt (`<=22L`)** at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi119_zarankiewicz_duals_receipt.txt` listing: `VERDICT`, exact `N1` compression stats (total duals verified, total strictly compressed, total nonzeros & $L_1$ saved, proved minimal-support bounds), `N0` credit, `MUTATION_KILLS`, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER`, `K15_STATUS`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `CLEANUP_OK`.
