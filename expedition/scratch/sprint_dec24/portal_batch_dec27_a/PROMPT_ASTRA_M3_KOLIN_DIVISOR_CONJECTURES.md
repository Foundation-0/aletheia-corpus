# MATH FRONTIER M3 — Attacking the Open Residual of Ben-Aroya–Ta-Shma Remark 4.3 (`deg(G)/g(F) -> 0`) + Mining `kolinhuang0427/open-conjectures` (26 P≠NP Conjectures)

You are an independent frontier mathematician (`gpt-6.3-astra`). Do NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`) and cap multiprocessing to `<= 4` workers.

## Working Directory & Source Context
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/m3_research`
- Harvested T0 context (`ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound`, `verify.py`, `EXCAVATION_BRIEF.md`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/`

## Two High-Impact Research Objectives
1. **Part A — Push Past `kolinhuang0427`'s Disproof of Ben-Aroya–Ta-Shma *ToC* 2013 Remark 4.3:**
   - `kolinhuang0427` used Garcia–Stichtenoth $T_2$ ($q=16$, char 2) + 2 iterated Artin–Schreier extensions to get $\dim(G) > \ell$, $\deg(G) < g(F)$, and $f(\ell) < 12$, explicitly leaving OPEN:
     1. Does $k$-step ($k \ge 3$) Artin–Schreier / Kummer tower extension on $T_2$ (or optimal Drinfeld–Vlăduţ towers over $\mathbb{F}_{r^2}$) **drive the constant $f(\ell)$ arbitrarily close to $1$ (or to the exact sharp Drinfeld–Vlăduţ / Castelnuovo–Severi floor) at FIXED $q$, AND/OR break the $\deg(G)/g(F) \to 0$ Castelnuovo regime**?
     2. Or does Castelnuovo's inequality (Theorem 4.4 of Ben-Aroya–Ta-Shma) prove a **sharp exact lower bound** separating the $\deg(G)/g(F) = \Theta(1)$ regime from the $\deg(G)/g(F) \to 0$ regime?
   - Derive the exact sharp theorem (whether tighter counterexample tower OR exact Castelnuovo obstruction!), verify every genus/Riemann–Hurwitz/Riemann–Roch/ramification calculation in exact integer/rational Python (`verify_divisor_tower.py`, zero bare `assert`s), AND formalize the exact arithmetic/genus/bound certificate in standalone Lean 4 (`HighDimDivisorTower.lean` + `$HOME/.local/bin/leanchecker --fresh` PASS, zero `sorry`, zero custom axioms!).
2. **Part B — Excavate & Strike `kolinhuang0427/open-conjectures` (26 P≠NP-Direction Conjectures):**
   - Clone `https://github.com/kolinhuang0427/open-conjectures` cleanly into `/tmp/kolin_open_conjectures` (clean up `/tmp/kolin_open_conjectures` after harvesting the 26 conjecture statements into `deliverable/open_conjectures_triage.md`).
   - Triage all 26 conjectures (Waring border rank, BitPHP $\mathbb{F}_2$-Nullstellensatz, Chow debordering, Schatten-6/5 rigidity, etc.) against exact algebraic/LP/Farkas/Sylvester-inertia/exact-$\mathbb{Q}$ obstruction tools!
   - Pick the **1–2 highest-signal open conjectures** where an exact small-dimension construction, exact counterexample, or exact algebraic/LP/rank improvement is achievable NOW — compute and prove a genuine new exact bound or counterexample (with zero-shared-code exact verification script `verify_conjecture_strike.py` + honest `N0`/`N1` prior-art check!).

## Deliverable (`deliverable/`)
- `deliverable/verify_divisor_tower.py`, `deliverable/HighDimDivisorTower.lean`, `deliverable/open_conjectures_triage.md`, `deliverable/verify_conjecture_strike.py`, `deliverable/run_all.py` (zero bare `assert`s; passes `python3 -I -B`, `-I -O -B`, `-I -B -W error` + `leanchecker --fresh`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`; write crisp, honest `deliverable/FINDINGS.md` (`<= 42` lines) and `deliverable/README.md` (zero em-dashes, zero internal IDs, zero `/home/` paths) passing `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
- Generate & check `deliverable/SHA256SUMS` (`100%` OK).
