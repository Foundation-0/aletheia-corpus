# Push LPI-292 Hadamard Copy-Tensor-Contract Study to Foundation-0/continuum PR #96

Package and push the verified public study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/` onto `Foundation-0/continuum` PR #96 (branch `feat/trace-one-gram-moment-envelope`).

## Strict Rules
- **ZERO** mention of any private repository name anywhere in any file, commit message, or PR comment! Check with `grep -i` before committing.
- **ZERO** internal tracking IDs (`LPI-`, `SOP-`, `EXP-`, `CS-`, `Track S`, `AUDIT-`, `#45`, `#80`, `#81`), **ZERO** em dashes or en dashes (`—`, `–`), **ZERO** `/home/` paths, **ZERO** `__pycache__`, **ZERO** stray files in `/tmp`.
- Use clean, direct technical prose (British spelling is fine where natural, no AI stock filler, no hype).

## Exact Steps
1. Create a clean disk worktree (NOT in `/tmp`):
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum fetch origin feat/trace-one-gram-moment-envelope
   git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum worktree add [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_lpi292 -B feat/trace-one-gram-moment-envelope origin/feat/trace-one-gram-moment-envelope
   ```
2. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_lpi292`, create `studies/hadamard-copy-tensor-contract/` and copy:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/ASTRA_WHY_PEEL_BEDROCK.md` -> `studies/hadamard-copy-tensor-contract/WHY_PEEL_BEDROCK.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/verify_why_peel_hadamard_mechanism.py` -> `studies/hadamard-copy-tensor-contract/verify_why_peel_hadamard_mechanism.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/QWEN_NN_HADAMARD_PEEL.md` -> `studies/hadamard-copy-tensor-contract/NN_BILINEAR_AND_QUANTIZATION_PEEL.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/verify_qwen_nn_peel.py` -> `studies/hadamard-copy-tensor-contract/verify_nn_bilinear_peel.py`
3. Clean any internal tags (`LPI-292`, `SOP-27`, `SOP-25`, etc.) from comments/docstrings in `verify_nn_bilinear_peel.py` and the markdown files without changing a single mathematical check or computation. Also double-check that `WHY_PEEL_BEDROCK.md` and `verify_why_peel_hadamard_mechanism.py` contain zero private repo names or internal IDs (if `WHY_PEEL_BEDROCK.md` mentions any private repo path or internal label, replace with generic mathematical description such as "the finite-characteristic Witt lifting construction").
4. Write a concise `studies/hadamard-copy-tensor-contract/README.md` (~40-60 lines) summarizing:
   - The coordinate-free bedrock: copy a label, tensor its features, and contract; canonical split into `Sym^2` (diagonal Hadamard pullback `G o G`, 3D trace-one Gram envelope `|D| <= 2 r^3`, Sharaf al-Din al-Tusi cubic margin `1/27 - F(s) = 2(s - 1/3)^2(s + 1/6) >= 0`, Khayyam conic-tangency cusp `Delta = 27(4 r^6 - D^2) >= 0`) vs `Alt^2` (transpose rigidity `rank(SWAP_M - P x Q^T) >= C(M,2)`).
   - Exact three-way locus lock on the 3D envelope: square incentre Gram at `tau = -1`, `2K_2`-conditioned Clebsch block at the singular median `D = 0` (`s = (4/9, 1/3, 2/9)`, `E = 26/81`, `F = 8/243`), and heptagon cone at `tau = +1`.
   - Two-sided Hadamard polarity inside `DNN \ CP`: permanent `CP_9` exponent `k = 3` (beating positive-diagonal DD `73` and correlation DD `120`), immediate healing `k = 2` on the Clebsch block, and a rational curve inside `DNN \ CP` with an explicit neither-exposing-nor-healing gap between `(2, 3)/10^10` and `(1/400, 1/390)`.
   - Exact neural-network bilinear lifts (`ReLU^2 = D(x)(x o x)`, SwiGLU `u o v = Delta^*(u x v)`, rank lift `3 -> 6` with Frobenius metric `(1,1,1,2,2,2)`, softmax cubic obstruction `-1/48`, `N = 3` multi-Kronecker swap residual `351 > 271`), quantization geometry (`H_a = (H + a hbar I)/(1 + a)` shrinking `r^2` at fixed `tau = +1` while Hadamard rotation flattens `kappa_diag` at fixed `(E, F, tau)`), and honest disanalogies (non-polynomial softmax, signed weights breaking `DNN`/`CP` cone duality, fixed-matrix cone theorem != SGD dynamics).
   - Reproduction commands (`python3 -I -B ...`).
5. Run 3-mode R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_why_peel_hadamard_mechanism.py` and `verify_nn_bilinear_peel.py` inside the worktree; confirm rc=0, empty stderr, bit-identical stdout SHA-256 across all 3 modes, zero bare asserts, and zero `__pycache__`.
6. Run the hygiene auditor on ALL files in `studies/hadamard-copy-tensor-contract/`:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/audit_hygiene.py studies/hadamard-copy-tensor-contract/*
   ```
   (If `audit_hygiene.py` is elsewhere, locate it with `find [REDACTED_SECRET:unix_home_path]/Projects/expedition [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research -name audit_hygiene.py`). Fix any finding until `ok=True` with zero findings!
7. Stage, commit with a clean commit message, and push to `origin feat/trace-one-gram-moment-envelope`.
8. Post a short, factual update comment on `Foundation-0/continuum` PR #96 and on Breakthrough Tracker issue #21 (using `gh pr comment 96 --repo Foundation-0/continuum` and `gh issue comment 21 --repo Foundation-0/continuum`) with commit SHA, exact R4 hashes, and zero internal IDs / zero dashes / zero private repo mentions.
9. Remove the worktree cleanly: `git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum worktree remove [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_lpi292`.
10. Write a <= 18 line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/RECEIPT_PUSH_CONTINUUM_LPI292.md` with commit SHA, PR comment URL, tracker comment URL, both R4 stdout SHA-256s, hygiene `ok=True`, and worktree cleanup confirmed.
