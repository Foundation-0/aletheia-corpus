# Fast-Ship PR Task: `Foundation-0/math0` — Arithmetic Tensor Curve (40 Manuscripts) Operator Index & Finite-Shadow Verifier
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/curve389_all29_index`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/arithmetic-tensor-curve-operator-index-and-shadows/`
Branch: `studies/arithmetic-tensor-curve-operator-index-and-shadows`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_curve389_all40` (depth 1). Create branch `studies/arithmetic-tensor-curve-operator-index-and-shadows` from `main`.
3. Copy `CURVE389_ALL29_OPERATOR_INDEX.md` -> `ARITHMETIC_TENSOR_CURVE_OPERATOR_INDEX.md` and `verify_curve389_finite_shadows.py` -> `verify_arithmetic_tensor_curve_shadows.py` into `studies/arithmetic-tensor-curve-operator-index-and-shadows/`.
4. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete numbers: 40 manuscripts = 29 numbered + 10 lettered + Guide, 80 exact checks across 8 distinct parts I, II, IV, V, VII.A, XII/XIII, XVIII, XX, Top 5 open operator frontiers).
5. Scrub EVERY staged file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths (make sure the Python script has ZERO hardcoded local paths!)
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `Track S`, `EXP-Q`, `Swarm #`, `KG-`, `CS-<digit>`, `AUDIT-`, `PI targets` -> change `PI targets` if present to `Core targets`)
   - ZERO model/vendor/CLI names (retain `openai/math` ONLY as upstream provenance for commit `a2bbc6fd`)
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
6. Run 3-mode verification inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`).
7. Generate `SHA256SUMS.txt` over all 3 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
8. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
9. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_curve389_all40`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_CURVE389_ALL40_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256, and check count!
