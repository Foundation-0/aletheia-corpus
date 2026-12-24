# Task: Trace the Binary-Form Shift, Height Threshold & Six-Factor Unit Product in `Guides/AbcInequalityFields.md` (`1337isnot1337/alpoge-lean-deobfuscated`)

Working directory: `$HOME/.cache/aletheia-work/alpoge_solo27` (already on branch `guide/abc-inequality-fields-assembly`, clean working tree).

## Goal
Following the exact concise mathematical style of recently merged PRs (`git show 495ecbe6`, `git show d57af814`, `git show c58d0e09` — inspect one first!), add one clean, self-contained mathematical subsection (~25–45 net lines) to `Guides/AbcInequalityFields.md` tracing the concrete construction inside `## Inside the binary-form estimate` (`P.M84219 72–249`, `P.M09725 20–22`, `P.M47063 26–44`) — specifically:
- how the height threshold and small-radical assumption select the shift $j$ for $G'(X,Y) = G(X - jY, Y)$ and fix the scale parameter $J$ and cutoff $k$,
- what the six factors of the prescribed nonzero product $M$ are and why each factor is kept invertible under the Witt map $\sigma : \mathcal{O}_F \to W(\overline{\mathbb{F}}_p)$,
- and how the resulting unit property connects to the final contradiction at lines 238–249 (cross-referencing the existing section `## Why the final Witt evaluation must be both zero and nonzero` without duplicating it).

## Strict Rules
1. Edit ONLY `Guides/AbcInequalityFields.md`. Do NOT touch any `Statements.*` or `P.M*` line numbers that already exist in the file unless you verify them against the ORIGINAL MIT source recovered via `python3 scripts/inventory.py --read . project-13 <Module> | cat -n` (NEVER substitute `Edition/` shifted line numbers for original `P.Mxxxxx` line citations!).
2. **Every mathematical formula, inequality, factor, and original line range MUST be verified directly against `python3 scripts/inventory.py --read . project-13 <Module> | cat -n`.**
3. **ZERO raw obfuscated identifiers (`w...`/`v...`) inside LaTeX math mode (`$...$` / `$$...$$`)!** Name mathematical quantities cleanly in prose/math (e.g., $J$, $k$, $M$, $G'$), citing original declaration names only sparingly in backticks when anchoring a reader to the source.
4. Match the repository's crisp, direct scholarly voice (like commits `495ecbe6` and `d57af814`: plain English, display-math fences `$$` for key formulas, zero hype, zero AI/tool mentions, zero internal tags).
5. Run `python3 -B scripts/check.py` and verify exit code `0` (NO local `lake build`!).
6. Do NOT commit or push — leave `Guides/AbcInequalityFields.md` cleanly edited on disk and write a `<=15`-line summary to `$HOME/Projects/expedition/scratch/v0_alpoge_solo27_receipt.txt` listing the exact lines added, every original `project-13` module+line range checked via `inventory.py`, and `CHECK_PY=RC0`.
