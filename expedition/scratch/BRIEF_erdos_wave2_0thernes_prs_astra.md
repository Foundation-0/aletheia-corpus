# Mission: PI-Approved `0thernes` Cross-Pollination & Upstream Return PRs (`gpt-6.3-astra --thinking ultra`, `SOP-23`)

## Authorization & Context
The PI explicitly pre-approved sending high-value, verified upstream PRs back to past collaborator **`0thernes`**'s repos wherever our work surfaces genuine bug fixes, sharpenings, or exact-operator cross-pollinations.
Primary local intel (READ FIRST!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/ERDOS_7PILLAR_CONVERGENCE_MATRIX.md` (especially §4 `0thernes` leads!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/COLLAB_SWEEP_1337_0THERNES.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/probes/` (inspect `Probe 5C` / `#1150` Sloane `Had.16.3` exact matrix!)

## Strict `SOP-23` Third-Party Upstream Rules (NON-NEGOTIABLE)
1. **Live Pre-Check Before Any Edit:** For EACH candidate `0thernes` repo, inspect live `main`, ALL open PRs (`gh pr list`), non-`main` branches, `LICENSE`, `CONTRIBUTING.md`, and CI workflows. If a bug or result is ALREADY fixed on `main` or in an open PR, **STOP on that repo cleanly** (0 duplicate PRs!) and move to the next target.
2. **Surgical, High-Signal PRs Only:** Every PR MUST match the target repo's exact style, directory layout, build/test tooling, and conventions. Zero bloat, zero unsolicited refactors.
3. **Mandatory `apros` Voice & Total Public Hygiene:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing any text, code comment, LaTeX, or PR body.
   - Commit author: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - Automated grep-verify **ZERO** internal IDs (`LPI-`, `SOP-`, `STRIKE-`, `EXP-`, `CS-`, `P698`, `P702`, `O08`, `O10`, `Probe `, `AUDIT-`, `Wave `, `K-06`..`K-15`), **ZERO** host paths (`/home/`, `/Users/`, `.gemini/`, `expedition/`), **ZERO** AI model/vendor/CLI names (`Astra`, `Codex`, `Gemini`, `Neon`, `Claude`, `GPT`, `OpenAI`, `Aletheia`, `Co-Authored-By`), **ZERO** secrets, **ZERO** weights (`WEIGHTS=0`), **ZERO** `__pycache__` (`PYCACHE=0`), `GPU_RUNS=0`.

## Priority Targets (Attack in Order — Ship 2–3 Clean Verified PRs!)
1. **Target 1 — `0thernes/erdos142-z4-4-exact128-hadamard`:**
   - Inspect live `paper/main.tex`, tests, and Lean/Python files on `main` and open PRs.
   - Independently verify the `d != 0` vs `2d != 0` statement bug for four-term arithmetic progressions in $(\mathbb{Z}/4\mathbb{Z})^n$ (construct the exact minimal counterexample showing an order-2 step $2d = 0$ produces a degenerate 2-point collision `{x, x+d, x, x+d}` when only $d \ne 0$ is required!).
   - Verify whether the generalized odd-circuit fiber density bound ($\alpha_4 / 4^n \le \frac{1}{2} - \frac{1}{2L} + \frac{\min(2^n, (n+1)^2)}{2L \cdot 2^n} + \frac{1}{2^{n+1}}$ where $L$ is the largest odd $\le n+1$) and exact $n=5$ check are genuinely new and exact — prove & verify with pure exact Python (`0` floats, `0` bare `assert`s, `3x` R4 parity, 0-shared-code crosscheck + mutants!).
   - Fork under `ahrazzle` (`gh repo fork 0thernes/erdos142-z4-4-exact128-hadamard --clone=false` then clone to `$HOME/.cache/aletheia-work/pr-0thernes-z4`), apply a razor-clean fix + exact verifier/theorem note, run all repo tests, push branch to `ahrazzle`'s fork, and open a clean `apros` PR to `0thernes/erdos142-z4-4-exact128-hadamard`!
2. **Target 2 — `0thernes/barker-hadamard-frontier`:**
   - Inspect live repo structure, open PRs, exact Barker/Hadamard merit-factor & flatness conventions, and tests.
   - Verify our exact rational/integer `SLOANE_HAD_16_3_INT` Hadamard-16 (inequivalent class `Had.16.3`) cross-pollination: exact `2.067x` merit-factor lift over Sylvester $H_{16}$ (`MF` exact rational fractions, `t=6` minimax `-3/7` vs `-1/3`, plus exact comparison across all 5 Hadamard-16 equivalence classes / Erdős `#1150` polynomial flatness & `BH(16, 2) = 0` exact certificate — ZERO floats, 0-shared-code crosscheck, `>=10` mutants killed, `3x` R4 parity!).
   - Fork cleanly under `ahrazzle`, add a self-contained, repo-idiomatic contribution + exact verifier, run all repo tests, push to `ahrazzle`'s fork, and open a clean `apros` PR to `0thernes/barker-hadamard-frontier`!
3. **Target 3 (Time/Signal Permitting) — `0thernes/erdos142-exact-renyi-entanglement` OR `0thernes/erdos142-mrst-all-prime`:**
   - Inspect `0thernes/erdos142-exact-renyi-entanglement`: verify live whether the order-16 group atlas still has the old `(16,13)` vs `(16,3)` labeling mismatch noted in `0thernes/erdos-142-frontier-dossier/CORRECTIONS-2026-12-17.md`; if genuinely unfixed on `main` and no open PR fixes it, verify exact group invariants (`|Z(G)|`, exponent, abelianization, character degrees) and submit a crisp surgical fix PR!
   - (Do NOT run heavy Lean builds that could blow RAM or timeout; if touching any Lean repo, verify `LAKE_BUILDS=0` unless a tiny single-file `lean` check runs in `<30s`.)

## Local Record, Cleanup & Receipt
- Save a compact summary of every verified finding + exact PR diffs/checks to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/wave2_0thernes_return_prs/RETURN_PRS_REPORT.md` (and `SOP27_WHY_PEEL_0THERNES_CROSS.md` for any new mathematical discovery made in Target 1/2/3!).
- Delete ALL temp clones in `$HOME/.cache/aletheia-work/pr-0thernes-*` via Python `shutil.rmtree` (`CLEANUP_OK=YES`).
- Write concise receipt (`<=24L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_wave2_0thernes_prs_receipt.txt` with `PRS_OPENED_COUNT`, `PR1_URL`, `PR2_URL`, `PR3_URL` (or `SKIPPED` + exact reason), `CHECKS_TOTAL`, `MUTANTS_KILLED`, `R4_PARITY=PASS`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `HYGIENE=PASS`, `PYCACHE=0`, `CLEANUP_OK=YES`.
