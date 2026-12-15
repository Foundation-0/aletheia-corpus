# Task: Trace Plücker-Line Uniqueness, Height Elimination & Signed-Minor Normal Vector in `Guides/EffectiveSubspace.md` (`1337isnot1337/alpoge-lean-deobfuscated`)

Working directory: `$HOME/.cache/aletheia-work/alpoge_solo28` (already on branch `guide/effective-subspace-trace`, clean working tree).

## Goal
Following the exact concise, source-verified mathematical style of recently merged PRs (`git show 32f0baac`, `git show d5f3cc91`, `git show 7f013e01` — inspect one quickly first!), add one crisp, self-contained mathematical subsection (~35–55 net lines) inside `## From a large gap to a short equation` of `Guides/EffectiveSubspace.md` tracing how a large gap yields the short hyperplane equation $y \cdot x = 0$ with $h(y) \le 4^r(r+1)^2(1+h_L)$:
1. Inspect the ORIGINAL `project-11` sources via `python3 scripts/inventory.py --read . project-11 <Module> | cat -n` for `P.M49589` (lines 250–287), `P.M25325` (lines 224–246, 355–377), `P.M63654` (lines 186–212), and `P.M16428` (lines 43–60) (and `P.M30141` lines 79–91 if helpful). Note: each `inventory.py --read` call takes ~20–30s, so save each output to `/tmp/` or read only the needed modules once — do NOT call `inventory.py` repeatedly on the same module!
2. Trace concretely:
   - how `P.M49589 250–287` turns the gap $\log(\lambda_k/\lambda_{k-1}) \ge \delta$ + the large-gap height bound (`P.M30141 79–91`) into the Plücker-line uniqueness property `w833705` and transfers vanishing relations back from the scaled integral forms $L'$ to the original forms $L$;
   - how `w070808` (`P.M25325`) eliminates $x$ to bound $h(\omega) \le 4^r r(h_L + r)$ (showing the exact matrix/minor height estimate and where $\binom{r}{k} \le 2^r$ enters);
   - how `w919296` (`P.M63654`) constructs the nonzero normal vector $y$ to $U$ from signed coordinates of $\omega$ (Laplace expansion / alternating contraction) so that $y \cdot x = 0$ and every local norm satisfies $\|y\|_v \le \|\omega\|_v$, giving $h(y) \le h(\omega)$, and how `P.M16428 43–60` closes the arithmetic to $4^r(r+1)^2(1+h_L)$.
   - Link the corresponding `Edition/P/...` reading-edition file(s) if verified directly on disk.

## Strict Rules
1. Edit ONLY `Guides/EffectiveSubspace.md`. Do NOT alter any existing `Statements.*` or `P.M*` line numbers unless verified against `inventory.py --read . project-11 <Module>`.
2. **Every mathematical formula, inequality, and original line range MUST be verified directly against `inventory.py --read . project-11 <Module> | cat -n`.**
3. **ZERO raw obfuscated identifiers (`w...`/`v...`) inside LaTeX math mode (`$...$` / `$$...$$`)!** Use clean mathematical notation in formulas, citing original declaration names only sparingly in backticks in prose.
4. Match the repository's crisp, direct scholarly voice (plain English, display-math fences `$$` for key formulas, zero hype, zero AI/tool mentions, zero internal tags).
5. Run `python3 -B scripts/check.py` and verify exit code `0` (NO local `lake build`!).
6. Do NOT commit or push — leave `Guides/EffectiveSubspace.md` cleanly edited on disk and write a `<=15`-line summary to `$HOME/Projects/expedition/scratch/v0_alpoge_solo28_receipt.txt` listing the exact lines added, every original `project-11` module+line range checked via `inventory.py`, and `CHECK_PY=RC0`.
