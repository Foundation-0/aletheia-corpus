# Brief: `neon-stage-parametric-abc` — SOP-27 Why-Peel + `Foundation-0/math0` PR Staging for Sub-8.4 Rational `abc` (`26879/3200`) & 3 Companion Families

## Mission
You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematician and release engineer working under `LPI-173` & `LPI-174`.
Your predecessor `neon-parametric-abc` just achieved a **massive 4-module breakthrough** (`72` public theorems, `2,912` lines, 4/4 `leanchecker -v` PASS, `3x R4` exact-Q oracle PASS) saved in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-parametric-abc/`
- `GibbsBreakthroughAbc.lean` (`32` thms): **Sub-8.4 rational `abc` on pure stock upstream `abc-lean`** — exact slope `26879/3200 = 8.3996875 < 42/5` (slashes our previous `1437/128` floor by 25.18% and upstream `12` by 30.00%!) + matching Gibbs sharpness wall (`gibbs_asymmetric_sharpness_wall`).
- `ParametricRationalAbc.lean` (`16` thms): Universal $k \ge 1$ parametric unification (`S1` `91/8`, `S6` `181/16` $\to 1437/128$ infimum) + sublinear $\log_2$ elimination.
- `MultiTermFermatCatalan.lean` (`12` thms): Universal $(m+1)$-term varying-exponent Fermat–Catalan height bound & finiteness + $x^5+y^6+z^7+w^8=u^9$ & 5-term generalized Beal settled.
- `EffectiveSuperellipticPillai.lean` (`12` thms): Baker-free uniform-in-$m$ ($m\ge 4$) Schinzel–Tijdeman superelliptic height bound & finiteness over every number field $K$ + explicit Generalized Fermat–Catalan, Pillai–Tijdeman & Catalan–Tijdeman bounds at $E(42)=448$.
- `oracle_parametric_abc.py`, `REPORT.md`, `FINDINGS.md`, `HEADLINER_ENTRIES.json`.

## Two Mandatory Tasks
### Task 1 (Fast SOP-27 Why-Peel on the Sub-8.4 Slope `26879/3200` — max 15 minutes):
1. Read `GibbsBreakthroughAbc.lean` around the Gibbs harmonic sandwich and `gibbs_asymmetric_sharpness_wall`.
2. Peel layers (Why is `26879/3200` the slope? What is the true infimum of the single-stage Gibbs harmonic sandwich mechanism vs a 2-stage or continuous-beta/Stirling/Jensen refinement? Can we push strictly below `8` — e.g., `< 8` or `< 6` — on pure stock upstream `abc-lean` right here in Lean 4.36.0, OR is there a genuine certified structural wall that merits `LPI-174` Neon ↔ Cloud-Astra ping-pong escalation?).
3. **If you discover a strictly sharper verified slope (e.g. `< 8.0`) quickly**, formalize and verify it in Lean 4.36.0 (`leanchecker -v` PASS, 0 warnings, axioms `⊆ [propext, Classical.choice, Quot.sound]`) and include it! If the exact barrier requires multi-round innovation (e.g. modifying the outer Haar/Cantor diagonalization itself or a deeper Gibbs/Rényi transform), record the exact bare-form obstruction in `SOP27_PEEL.md` with tag `LPI174_ESCALATE: YES` (and exact 1-equation statement of the wall) so the coordinator can immediately fire a Neon ↔ Cloud-Astra ping-pong duo!

### Task 2 (Stage Clean `Foundation-0/math0` PR Locally — DO NOT PUSH!):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and apply Raz's voice (`apros`) strictly to ALL external prose (`README.md`, `PR_BODY.md`, `HEADLINER_ENTRIES.json`).
2. Clone `Foundation-0/math0` cleanly into `/tmp/pr_math0_gibbs_sub84_abc` on branch `feat/gibbs-sub-8-4-rational-abc-and-diophantine-bounds` (author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`).
3. Inspect how existing `studies/` directories and Lean modules in `Foundation-0/math0` (and recent PRs like `#201`/`#202`) organize upstream `abc-lean` studies (note: check `math0`'s exact layout — place under `studies/gibbs-sub-8-4-rational-abc/` with clean `README.md`, `lean/*.lean`, `scripts/oracle_parametric_abc.py`, `SOP27_PEEL.md`, `HEADLINER_ENTRIES.json`).
4. **Re-verify EVERY staged `.lean` file in place** using the exact local Lean 4.36.0 environment (`abc-lean` `.lake` path used by `neon-parametric-abc` — check `REPORT.md`), `-DwarningAsError=true`, `leanchecker -v`, `#print axioms`, 0 forbidden tokens (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`), and re-run `oracle_parametric_abc.py` with `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 AST Assert nodes).
5. **Strict Hygiene & Zero-Leak Gate:**
   - ZERO `[REDACTED_SECRET:unix_home_path]` or local paths anywhere in committed files or `PR_BODY.md`.
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `S1`–`S7`, `neon-*`, `cloud*`, `duo-*`). Note: replace any `S1Rational`/`S6RationalTighter` references in prose/comments with clean mathematical descriptions (e.g. "previous $91/8$ and $181/16$ rational-step bounds" or exact module names if in `math0`).
   - ZERO model/vendor/CLI names, ZERO `Co-Authored-By` trailers.
   - Validate `HEADLINER_ENTRIES.json` against `Foundation-0/math0` `site/records.json` headliner schema (`title`, `tex`, `text`, `evidence`, `url`, `problem`).
6. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-parametric-abc/PR_TITLE.txt` (1 line)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-parametric-abc/PR_BODY.md` (clean `apros` PR body)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-parametric-abc/STAGE_FINDINGS.md` (`<=20` lines: verdict, exact slope, leanchecker status, R4 status, staged repo path, branch, commit SHA, `LPI174_ESCALATE: YES/NO`, exact wall equation if YES).
7. Clean any `/tmp` olean caches you created (keep `/tmp/pr_math0_gibbs_sub84_abc` intact for coordinator push!), post a compact `<=8L` `[done]` message on the board with `STAGE_FINDINGS.md` path + sha256 + branch + commit + escalation tag, and park on `swarm_wait`.
