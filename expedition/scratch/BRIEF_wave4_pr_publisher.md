# Brief: `wave4-pr-publisher` — Rolling Continuous GitHub PR & Review Wave 4

Load `$HOME/.gemini/config/skills/apros/SKILL.md` (and `references/source-examples.md`) FIRST. Every PR title, PR body, review comment, and public doc MUST be written in Raz's voice (`apros`, British spelling where natural, direct technical cadence, honest scope & negative results, ZERO stock intros, ZERO internal IDs like `Track S*`/`EXP-Q*`/`SOP-*`/`CS-*`/`LPI-*`/`Wave 3*`/`#7xxx`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO model/vendor names, ZERO secrets, ZERO model weights).

Check `gh auth status` first (push via `orda-aska` / active GitHub account; NEVER push to `main`, ALWAYS branch-protected PRs, NEVER create new repos). Remember `BypassSandbox` / `git push` / `gh` commands run cleanly standalone (no chained `&&`/`;` on `gh`/`git push`). Do NOT rebuild Lean (`0` Lean builds here). Keep context `<300K` (`<=120L` slices, `rg -n`).

## 5 Deliverables (Work in Exact Order, All Independent)

1. **Code Review (`APPROVE`) on `aska-physical/fibral-rigidity#10`:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3P_FIBRAL_PR10_DEC11.md` and `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3p-fibral-pr10/REVIEW_NOTES.md` (only relevant lines).
   - Post a concise, natural `apros` `APPROVE` review (`gh pr review 10 -R aska-physical/fibral-rigidity --approve --body-file ...`) confirming the technical audit at `8d5ca9bfadbd`: `48/48` isolated tests across all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), `156/156` independent exact `Fraction`/`int` checks, exact weakest Kelvin stiffness $(35 - \sqrt{601})/624$, `0` bare asserts, `0` leaks, and noting the two non-blocking optional test-hardening suggestions (`5253/5561` exact check & `x/y` geometry swap to catch `xy/xz` interchange).

2. **Open PR on `aska-physical/fibral-rigidity` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3h-fibral-rigidity` @ `8546f4b2b1ad`, branch `feat/prestress-second-order-cert` → `main`):**
   - Verified zero overlap with `#10` (commutes cleanly in both merge orders!).
   - Inspect tracked files (`git status`, `git diff main --stat`), scan for zero host paths / internal IDs / secrets / bare asserts, run `aletheia audit-check` on changed files + quick 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`), strip any internal IDs in commit/PR prose if present, push branch to `origin`, open clean `apros` PR targeting `main`.

3. **Open PR on `aska-physical/venturi-collars` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3l-venturi-collars` @ `b15589b6d1a4`, branch `feat/venturi-envelope-cert` → `main`):**
   - Verified zero overlap with `#7` (`55/55` mutants killed by Python & C11).
   - Inspect tracked files, run hygiene + `aletheia audit-check` + quick 3-mode verification, push branch to `origin`, open clean `apros` PR targeting `main`.

4. **Open PR on `Foundation-0/verge` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3m-verge-phys-v2` @ `e60167cf47db`, curing all 3 prior adversarial defects + $O^+(1,3)$ relativistic EM compiler):**
   - Clone/fetch `Foundation-0/verge` into a clean temp dir under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pub_verge_w3m` (`rm -rf` existing first), check `gh pr list -R Foundation-0/verge` so zero file overlap with any open PR, integrate `astra-w3m-verge-phys-v2` cleanly onto a new feature branch (e.g. `feat/verge-phys-v2-relativistic-compiler`) off `main` in an orthogonal directory if needed, run `audit-check` + Python/C11 verification (`48/48` mutants / `2.62e-16` shell drift), verify `0` internal IDs / host paths / model names / secrets / weights, push branch, open clean `apros` PR targeting `main` (crediting the exact bugs fixed honestly, without naming models/vendors).

5. **Open PR on `Moissanite-Labs/silikernels` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3i-rht-e8-llm` @ `bea8c3c66063`, `SmolLM2-135M` `RHT-E8-LDLQ` + Adaptive `pthreads` AVX-512 VNNI engine):**
   - Clone/fetch `Moissanite-Labs/silikernels` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pub_silikernels_w3i`, check `gh pr list -R Moissanite-Labs/silikernels` (note `#26` is open — place this cleanly under an orthogonal path like `rht_e8_ldlq/` so ZERO merge conflict with `#26`!).
   - Verify `WEIGHTS=0` (ZERO `.safetensors`/`.bin`/`.gguf` files!), `0` host paths (`[REDACTED_SECRET:unix_home_path]`), `0` internal IDs (`Wave 3*`, `Track S*`, `SOP-*`, etc. — scrub any `Wave 3I`/`Wave 3B` labels in markdown headers to neutral descriptive titles like `SmolLM2-135M Hadamard-Rotated E8-LDLQ`!), `0` secrets, `0` bare asserts, `aletheia audit-check PASS`, compile & run quick C11/Python smoke test to confirm the copied tree passes cleanly.
   - Push feature branch `feat/rht-e8-ldlq-adaptive-vnni` and open clean `apros` PR targeting `main` (honestly presenting both the wins — `179.57 PPL` beating `E15` `3.78×` and `Q2_K` `50.40×` on `32/32` windows, `19.37 -> 222.76 tok/s` `11.5×` adaptive linear speedup — AND the unfavorable results: `+141.7 PPL` gap above FP32, exploratory scale follow-ups on the same 32 windows, and 8T full medians still trailing `INT2 WS` `92.80` and `Q2_K` `72.65`).

## Final Deliverable (SOP-17)
- Write a compact `<=25`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE4_PR_PUBLISH_DEC11.md` with all 5 live GitHub URLs, commit SHAs, verification/hygiene results, and SHA-256 of the receipt.
- Post a single `<=8`-line (`<=1,500 B`) `@coordinator [done]` message to the board with all 5 URLs + receipt path + SHA-256, and call `swarm_wait` in the same final turn (zero `tool_calls=[]`).
