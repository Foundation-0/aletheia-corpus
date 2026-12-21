# W18-QUANT-FIX — Tighten Proposition 1 Wording on `Moissanite-Labs/quant#205` (`vibe/mistral-5-0-nano`)

## Context
In our referee review (`REVIEW_W18P2_ASTRA63.md`, item `C4`), Astra 6.3 flagged a minor cross-metric phrasing issue in our earlier draft: comparing a `2^{-2b}` prose-KL weight-MSE scaling argument against an arithmetic-accuracy ratio (`2.125×`). In the finalized published paper (`scratch/lpi206_ml_campaign/interp_headline_paper/paper.md`), Proposition 1 was tightened to the exact conditional quadratic-variance bound:
- For `3 bpw` vs uniform `G3_V3` under the equal-rate quadratic model (`w_g` vs `w_v` with `2^{-2b}` per-bit scaling), an asymmetric `(4,2)` split beats uniform `(3,3)` iff the variance ratio satisfies `w_v / w_g > 4` (equivalently `w_v / (w_g + w_v) > 4/5`); and `(3,3)` yields lower error than `(2,4)` vs `(4,2)` by the exact `17/8` convexity factor when `w_v = w_g` (`(2^{-4} + 2^{-8}) / (2 \cdot 2^{-6}) = 17/8`, i.e., `2.125×` in equal-weight MSE, NOT a cross-metric arithmetic-accuracy ratio!).

## Task (Surgical 1-Commit Tightening on Open Draft PR `Moissanite-Labs/quant#205`)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`SOP-24`).
2. Read the exact Proposition 1 wording in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/paper.md` (search for `Proposition 1` / `17/8`).
3. Checkout branch `circuit-aware-swiglu-l27-clipping` of `Moissanite-Labs/quant` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18_quant_fix` (NEVER `/tmp`!).
4. Inspect ONLY the files added/modified by PR `#205` (`git diff origin/main...HEAD --stat` and grep for `2.125`, `2^{-2b}`, `Proposition`, `barrier`, `siliquant`, `transverse-interp`).
5. Apply surgical wording tightening:
   - Align any prose/doc/comment describing the `2^{-2b}` bit-convexity barrier with the exact conditional quadratic-variance model (`17/8` at equal weights, threshold `w_v / w_g > 4` for asymmetric `(4,2)` to beat `(3,3)`), removing any cross-metric prose-KL vs arithmetic-accuracy ratio phrasing.
   - Add a crisp reference link to the published AlphaXiv paper (`https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`) and make sure repo links use `Moissanite-Labs/quant` and `Moissanite-Labs/interp` (no stale `siliquant`/`transverse-interp` URLs in the PR's new docs!).
   - Keep ZERO bare `assert`s, ZERO internal IDs (`W18-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`), ZERO `/home/` paths, `WEIGHTS=0`.
6. Re-run ALL verification tests in PR `#205` (`3× R4`: `-I -B`, `-I -O -B`, `-I -B -W error`) and confirm 100% PASS!
7. Commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`, push to `circuit-aware-swiglu-l27-clipping`, and update the PR `#205` description (`gh pr edit 205 -R Moissanite-Labs/quant ...`) cleanly with the live AlphaXiv link and tightened Proposition 1 note.

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_QUANT_FIX.md` in strictly **`<= 16 lines`**: PR `#205` URL, new commit SHA, files touched, `3× R4` test result, hygiene (`0` stale/internal/host hits), and confirmation of AlphaXiv URL included.
