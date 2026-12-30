# Fast T0 Excavation: `continuum#102` Commit `d5c6033c` + `solved-conjectures` #3910–#3914 + `gln#150`

## Objective (Read-Only `gh` Fetch + Domain-Stripped Primitives)
Perform a fast, read-only excavation using `gh` CLI (ZERO GitHub writes) and write a concise structured digest (`<= 70` lines) to `EXCAVATION_DIGEST.md` inside your current working directory.

## Targets
1. **`Foundation-0/continuum#102` (`orda-aska` latest commits `edd114cc..d5c6033c`):**
   - Inspect commit messages and changed files (`gh api repos/Foundation-0/continuum/commits/d5c6033c` and `gh pr view 102 -R Foundation-0/continuum --json commits,files`).
   - Extract the exact numerical/physics findings of `"one case counts and passes all seven predictions of #106 (0.9, 0.1, 30)"` AND what failed or remained open in `e9f0baca` ("first/second attempt outcomes") and whether any new open problem / Bounce-4 challenge is stated!
2. **`1337isnot1337/solved-conjectures` PRs `#3910`, `#3911`, `#3912`, `#3913`, `#3914`:**
   - Fetch title, body, and main theorem statement(s) for each PR via `gh pr view` / `gh api` (bounded to first 80 lines of the primary file if large).
   - For each PR, strip labels to the **bare mathematical operator/invariant** (e.g., packing constant / Lipschitz / Banach-space geometry in `#3913`, topological dynamical entropy/mean dimension in `#3914`, graph rigidity in `#3911`) and note any exact structural seam with our active tracks (Grothendieck $K_G(d)$, Hubbard SOS, quotient-LP bounds, spinor/operator dynamics, or `math0`).
3. **`constantterm/gln` PR `#150` ("Strengthen block-preserving permutation codes via fixed-subset counting"):**
   - Fetch title, body, and main lemma/bound statement via `gh pr view 150 -R constantterm/gln`.
   - Note whether it tightens the arithmetic tensor complexity lower bound or absolute shtuka construction in `constantterm/gln`.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/excavation_dec30_0852z/EXCAVATION_DIGEST.md` (`<= 75` lines, factual, zero speculation, exact URLs and theorem statements).
