SINGLE agent; 0 workflow tools.

# Task: Independent Zero-Shared-Code Verification of ProjectDXAI/math Paper XXV Open Problem 6.5(1) Counterexamples & Paper XL Errata

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/`.

## Constraints
- CPU-only. Do NOT run GPU commands, do NOT run Lean, do NOT post anything to GitHub or network.
- Keep all work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/op65_verify/` (never `/tmp`, never modify existing files in the parent directory).
- Write completely fresh, zero-shared-code exact integer / finite-field (`int`, `fractions.Fraction`) Python verification scripts (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).

## Steps
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/SOP27_WHY_PEEL_PROJECTDXAI_MATH_PURE.md` and locate the local clone / cached text of `ProjectDXAI/math` Paper XXV (matroid / Open Problem 6.5(1)) and Paper XL (section numbering and Hexagon ID reference). Check `PORTAL_INVENTORY.md` or subdirectories to find where the raw Paper XXV and Paper XL source files live on disk.
2. **Exact Statement Audit (Paper XXV Open Problem 6.5(1)):**
   - Quote verbatim from the actual raw Paper XXV source file the exact definitions (every hypothesis, field restriction, rank/size restriction, connectedness/simplicity, and the exact statement of Open Problem 6.5(1) / any surrounding theorems).
   - Check carefully whether there is ANY hidden hypothesis in Paper XXV that rules out ANY of the three claimed counterexamples (`U_{2,6}/F_7`, `AG(2,3)/F_3`, rank-4 12-pt `F_3`). Do NOT assume the prior report's reading is right; steelman Paper XXV first!
3. **Zero-Shared-Code Exact Finite-Field Verification:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/op65_verify/verify_op65_independent.py` using ONLY Python standard library exact integer arithmetic over `GF(p)` (`int`, modulo prime `p`, exact Gaussian elimination / exact independent-set / circuit / flat / whatever property Paper XXV defines). Zero bare `assert`s (`if not cond: raise RuntimeError(...)`).
   - Independently construct each candidate witness from scratch and check EVERY hypothesis and EVERY conclusion of Paper XXV Open Problem 6.5(1) exhaustively.
   - Run in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical deterministic JSON receipt.
4. **Paper XL Exact Errata Check:**
   - Read the actual raw Paper XL source file directly and verify verbatim (with exact file paths and line numbers) whether:
     (a) the claimed section/theorem numbering off-by-one exists in the live source, and
     (b) the claimed `hexagon:2612.09969` (or similar) ID typo exists in the live source.
5. **Staged Upstream Issue Draft (ONLY if >= 1 finding is independently verified TRUE):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write a crisp, respectful, collaborator-grade GitHub issue draft at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/op65_verify/UPSTREAM_ISSUE_DRAFT.md` (zero em dashes, zero internal IDs, zero `/home/` paths, exact reproducible Python snippet or witness matrices).
   - Gate it with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/op65_verify/UPSTREAM_ISSUE_DRAFT.md` and confirm `0 failure(s), 0 warning(s)`.
   - Do NOT post to GitHub!
6. **Final Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/op65_verify/MUSE_OP65_INDEPENDENT_VERIFICATION.md` starting with `# VERDICT: VERIFIED` or `# VERDICT: REFUTED` or `# VERDICT: PARTIAL` followed by exact verbatim quotes from Paper XXV / Paper XL, exact R4 3-mode verification outputs, witness statuses, and `apros` result.
