ALETHEIA-SCOPE: systems

# Three-Part Pure-Math & Aletheia Systems Strike: (1) `aletheia#165` SOP-26 Sync, (2) `portal_1337_dec16_wave` Auto-SOP27 Why-Peel, (3) Law-4 Prior-Art Audit (`Besevic v2` / `ivan-fr/maxwell-three-charges-proof`) & `FrankTheRopeOrg/lonelyrunner-spectrum`

You are an autonomous pure-mathematics researcher and verification systems engineer applying The Aletheia Method (Laws 1–5, `SOP-9`, `SOP-24` `apros`, `SOP-26`, `SOP-27`, `LPI-95`). This task is 100% pure mathematics and software tooling.

## STRICT CONSTRAINTS
1. **ZERO `lake build`, `lean`, or heavy compilation** (keep RAM < 1 GiB). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. **Mandatory `apros` Prose Style:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST before writing any PR comment or public markdown.
3. **Public Hygiene (ZERO leaks):** ZERO internal tracking IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `LPI-*`, `CS-*`, `AUDIT-*`), ZERO local `[REDACTED_SECRET:unix_home_path]` paths, ZERO secrets, ZERO AI vendor/model names, ZERO `Co-Authored-By` trailers in public repos/PRs. Git author: `Ahraz Arifuddin <shahid@askaconsult.com>`. Clone via HTTPS under `$HOME/.cache/aletheia-work/<dir>`, pass `gh` bodies via `--body-file - <<'EOF'`, and `rm -rf` ALL temp clones before finishing!

## Part 1: Fast-Forward Sync `SOP-26` Auto-SOP27 Detector Fix to `Foundation-0/aletheia#165`
1. Clone `https://github.com/Foundation-0/aletheia.git` into `$HOME/.cache/aletheia-work/aletheia_pr165_sop26_sync`, checkout branch `feat/auto-sop27-breakthrough-peel-and-pdf-gate` (PR `#165`).
2. Copy the updated local plugin files into `adapters/antigravity/aletheia-research/`:
   - `$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py` -> `adapters/antigravity/aletheia-research/scripts/breakthrough_autopeel_check.py`
   - `$HOME/.gemini/config/plugins/aletheia-research/tests/test_breakthrough_autopeel.py` -> `adapters/antigravity/aletheia-research/tests/test_breakthrough_autopeel.py`
   Verify byte-equality (`sha256sum`) between local plugin and repo mirror.
3. Run:
   - `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `adapters/antigravity/aletheia-research/tests/test_breakthrough_autopeel.py` (`13/13 PASS`)
   - `python3 -I -B tests/run_all.py` (full repo test suite — verify all pass!)
   - `$HOME/.local/bin/aletheia audit-check adapters/antigravity/aletheia-research/scripts/breakthrough_autopeel_check.py` and `...tests/test_breakthrough_autopeel.py` (`PASS`, `PYCACHE=0`)
4. Commit & push fast-forward to `feat/auto-sop27-breakthrough-peel-and-pdf-gate` (PR `#165`), post a concise `apros` comment on PR `#165` noting the broadened detector (`VERIFY_3X_I[:=]PASS`, `CERT_SHA256[:=]`, non-negated `N1`/`N2` claims, `REPORT_*.md` prefix, + regression test `13/13 PASS`). Clean up temp clone.

## Part 2: Automated `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` Neighbor Excavation on `portal_1337_dec16_wave`
Triggered live by `[ALETHEIA AUTO-SOP27 TRIGGER]` on `portal_1337_dec16_wave`!
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/REPORT_1337_DEC16_WAVE.md` and `verify_1337_dec16_wave.py`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/SOP27_WHY_PEEL_1337_DEC16_WAVE.md` peeling:
   - **Why #1 (Trifference 4th-Moment Constant Collapse `9 -> 10/3`, `5 -> 219/50`):** Why does the tight row lemma `sum_{y != x} rho^d <= 2 rho` slash the constant by nearly 3x while leaving the exponential rate untouched, and what is the exact algebraic obstruction pinning ALL pair-LP / Delsarte bounds at rate `3/2` (`1 + (3^n - 1)/(2^n - 1)`) vs the `B_3` additive collision obstruction (`360` collisions at `n=3`) and the `q=4` rainbow-detector group order `>= 256`?
   - **Why #2 (Cerny Connected Swaps Sharp Quadratic Drop `n(n+1)/2 - 2 < (n-1)^2`):** Why does restricting generators to connected transpositions/swaps plus a single singular letter collapse the extremal reset length from `(n-1)^2` by an exact asymptotic factor of `2` to `n(n+1)/2 - 2` (verified exhaustively for `n = 3..6` and attained by path+end-merge for `n <= 14`)? Can you prove a clean exact-$\mathbb{Z}$ algebraic **lower-bound witness** (path+end-merge gives `n(n+1)/2 - 2` for ALL `n >= 3`!) AND test `n = 7` or prove the general-`n` exact lower bound formula in a zero-shared-code verifier `verify_sop27_1337_wave.py` (`0` bare `assert`s, `3× -I PASS`, cert `SOP27_1337_WAVE_CERT.json`, `audit-check PASS`)?
   - Include full `L0->L5` Why-Peel + `U-1..U-5` 5-Lens Neighbor Excavation!
3. Clear the auto-peel hook:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled portal_1337_dec16_wave --treatise [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_1337_dec16_wave/SOP27_WHY_PEEL_1337_DEC16_WAVE.md`

## Part 3: Law-4 Prior-Art Guard (`Besevic v2` & `ivan-fr/maxwell-three-charges-proof`) + `FrankTheRopeOrg/lonelyrunner-spectrum`
1. **Critical Law-4 Prior-Art Check (DO NOT SKIP!):**
   - Fetch/inspect `https://hexagonmath.org/pdf/2612.01132v2` (Besevic v2) and `https://github.com/ivan-fr/maxwell-three-charges-proof` (public read-only, check non-main branches & open PRs too!).
   - Compare **line-by-line** against our `math0#134` & `frontier_riesz_open_strike` results (`T2` universal planar triangle 0-physical-cusp / 1 smooth oval / 3 image cusps via `|b/c|^2 = 1 - 4 A^2 prod(mu)/J^2 < 1`, Contact-Normal Anti-Conformal Incenter Theorem, `T1` `M_2^{convex}(4) >= 3`, `T3` all-`D` regular simplex ray classification):
     - What did Besevic / `ivan-fr` ALREADY prove (`N0` prior art — specify exact exponent `alpha` scope, e.g., `alpha = 1` Coulomb only vs ALL `alpha > 0`, triangle only vs convex quad/general `D`)?
     - What in our `math0#134` work is genuinely **new beyond Besevic v2** (`N1`) vs overlaps (`N0`) — and do we need to cite Besevic v2 in `math0#134` and `OUTREACH_MORAN_CORDELLA_APROS.md`? (Honesty under Law 4 is sacred!)
2. **Author-Graph Excavation of Francesco Cordella's `FrankTheRopeOrg/lonelyrunner-spectrum`:**
   - Inspect `https://github.com/FrankTheRopeOrg/lonelyrunner-spectrum` (all branches, open PRs, README, code, proofs, open questions!) and check `FrankTheRopeOrg` public repos (`SOP-9`, `SOP-10`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py` on its bare mathematical operator (Diophantine distance-to-nearest-integer / Lonely Runner covering spectrum) and check whether our `incentre-lattices` / `quotient-lp-bounds` / `math0` exact tools have a real exact-operator bridge!
3. Save Part 3 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sjmoran/PRIOR_ART_AND_CORDELLA_LONELYRUNNER.md` (`aletheia audit-check PASS`, `0` leftover temp clones).
4. Write a concise final receipt (`<= 25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/aletheia_sync_1337_peel_priorart_receipt.txt` covering all 3 parts (`aletheia#165` SHA, `1337` peel cert + `K-15` scan status, exact Besevic v2 Law-4 verdict, and `lonelyrunner-spectrum` summary).
