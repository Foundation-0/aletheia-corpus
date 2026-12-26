Complete the final two `SOP-29` `B3` Breakthrough Cascade deliverables for our **Bala Supercongruence Classification + All-$r$ Genus-1 CM Modular ASD** breakthrough wave:
(A) Push the clean **All-$r$ CM Modular ASD Draft PR** to `Foundation-0/math0` (`feat/bala-cm-asd-genus1`) + write the honest Palomar `#9` spec `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/09_bala_cm_asd_genus1_SPEC.md`.
(B) Upgrade `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/` to **Unified AlphaXiv Paper v3** (`paper.tex`, `paper.md`, `references.bib`, `METADATA.json`), fixing EVERY blocking & minor issue from the v2 audit AND integrating ALL verified Wave 2 & Wave 3 results!

MANDATORY WRITING & HYGIENE RULES:
- Read and strictly apply `~/.agents/skills/apros/SKILL.md` (`apros` voice: concise, direct, dense causal math prose, British spelling where natural, zero stock intros, zero AI fluff/hype).
- Author: **Ahraz Arifuddin** (`METADATA.json` and `paper.tex`/`paper.md`).
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO internal tracking IDs (`Track S*`, `EXP-*`, `SOP-*`, `LPI-*`, `CS-*`, `Wave 1/2/3`, `B1..B4`, `AUDIT-*`, `KG-*`), ZERO secrets, `WEIGHTS=0`, `0` bare `assert`s, `PYTHONDONTWRITEBYTECODE=1`.
- Read these exact primary inputs FIRST:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_BALA_ATY_V2.md` (ALL `3 BLOCKING` `B1`–`B3` + `8 MINOR` items — EVERY SINGLE ONE MUST BE RESOLVED IN PAPER v3!)
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md` (address EVERY minor/scope note!)
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean/FINDINGS.md` (`274` Pure-`Init` Lean `v4.36.0` theorems: `Bala.rationalClassification`, `Bala.integerClassification`, `Bala.fiveAdicLocus`, `Bala.fiveAdicLocusQ`, `11 [] + 263 [propext]`, `leanchecker --fresh RC=0`)
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md`, `CM_ASD_WHY_PEEL_AND_UNLOCKS.md`, `CM_ASD_SESSION_TIMELINE.md`, `ASTRA_CM_ASD_SELF_METAREFLECTION.md`
  5. Existing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/{paper.tex,paper.md,references.bib,METADATA.json}`

TASK A — `Foundation-0/math0` DRAFT PR (`feat/bala-cm-asd-genus1`) + HONEST PALOMAR `#9` SPEC:
1. Clone `https://github.com/Foundation-0/math0.git` to `/var/tmp/math0_cm_asd_pr`, create branch `feat/bala-cm-asd-genus1` off `origin/main` (NEVER rewrite history).
2. Add clean directory `results/bala-cm-asd-genus1/` containing:
   - `README.md` (`apros`, exact theorem statements, exact Lean-vs-prose-vs-conjecture boundary table, reproduction commands)
   - `CmAsdCore.lean`, `lakefile.toml` / `lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `verify_asd.py`, `verify_bridge.py`, `verify_locus.py`, `probe_inert_digit.py` (verify `0` bare `assert`s)
   - `FINDINGS.md` (scrubbed of any host paths/internal IDs), `WHY_PEEL_AND_UNLOCKS.md` (from `CM_ASD_WHY_PEEL_AND_UNLOCKS.md`), `SESSION_TIMELINE.md` (from `CM_ASD_SESSION_TIMELINE.md`), `SOLVER_METAREFLECTION.md` (from `ASTRA_CM_ASD_SELF_METAREFLECTION.md`).
3. Verify `$HOME/.local/bin/aletheia audit-check /var/tmp/math0_cm_asd_pr/results/bala-cm-asd-genus1` -> `PASS`.
4. Commit, push `origin feat/bala-cm-asd-genus1`, and open a **Draft PR** (`gh pr create --draft`) on `Foundation-0/math0` with clean `apros` PR description!
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/09_bala_cm_asd_genus1_SPEC.md` honestly distinguishing:
   - Already Lean-certified (`Bala.fiveAdicLocus`/`Bala.fiveAdicLocusQ` in `bala_full_lean` + 12 algebraic cores `7 [] + 5 [propext]` in `CmAsdCore.lean`),
   - Proved in prose + `2,090` exact checks + independently audited (Theorems 1 & 2),
   - Exact missing Lean lemmas (`U(h)` continuity, formal-series `PF = -4y`, CM formal-group Frobenius) before Palomar `#9` promotion,
   - Empirically verified open conjectures (`floor(5r/2)-2` inert staircase & `Q_a^(2) Q_a^(1) >= 3r-4` Tate-twist tower).

TASK B — UNIFIED ALPHAXIV PAPER v3 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/`):
1. Fix ALL `3 BLOCKING` (`B1`, `B2`, `B3`) + ALL `8 MINOR` findings from `BLIND_AUDIT_ALPHAXIV_BALA_ATY_V2.md` with surgical precision (verify every number, equation, table row, and citation!).
2. Integrate the three major new verified components with total Law-4 scope honesty:
   - **Universal Pure-`Init` Lean `v4.36.0` Classification:** `Bala.rationalClassification` (`∀ c ∈ ℚ, ∀ s ≥ 1`), `Bala.integerClassification`, and `Bala.fiveAdicLocus` / `Bala.fiveAdicLocusQ` (`274` theorems, `0` Mathlib, `11 [] + 263 [propext]`, `leanchecker --fresh RC=0`).
   - **All-$r$ Genus-1 CM Modular ASD ($s\in\{3,4\}$, mod $p^{2r-1}$, sharp at $p=m=13, n=5$) & $s=6$ Split Jacobian Euler Product (mod $p^{2r-2}$ for $r\ge 4$, sharp at $p=7, m=-1, n=1$, order `6`):** explicitly distinguishing the 12 Lean-checked algebraic core identities (`CmAsdCore.lean`, e.g., `poisson` constant-mode numerator identity) from the full written all-$r$ proof + `2,090` exact verification cases.
   - **Higher Tate-Twist Conjectures & Methodology Section:** Clearly label the inert-prime staircase $\lfloor 5r/2 \rfloor - 2$ (`409/409` checks, $r\le 8$), the $H^1(2)$ cancellation witness, and the $Q_a^{(2)} Q_a^{(1)} \Delta_r \ge 3r-4$ / $s=2$ $4r-1$ Tate-twist tower (`268/268` checks) as **empirically verified conjectures backed by an explicit Dwork-crystal / Tate-twist cohomological mechanism** (NOT proved theorems!). Include a concise, high-signal methodology & self-audit discussion distilled from the Why-Peel and solver reflection.
3. Update `paper.tex`, `paper.md`, `references.bib`, and `METADATA.json` (version `v3`, author `Ahraz Arifuddin`, matching exact theorem claims). If `pdflatex` is available, test-compile `paper.tex` in `/var/tmp/paper_v3_build` to verify zero LaTeX errors (`0` undefined refs/citations)!
4. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper` -> `PASS`.
5. Write a compact (`<= 18` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/cm_asd_pr_and_paperv3_receipt.txt` listing the `Foundation-0/math0` Draft PR URL + SHA, `09_bala_cm_asd_genus1_SPEC.md`, exact resolution of `B1`–`B3` & `M1`–`M8`, `pdflatex` compile status, and `audit-check` status.
