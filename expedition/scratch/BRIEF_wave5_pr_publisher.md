# Brief: `wave5-pr-publisher` — Rolling Continuous GitHub PR Wave 5 (`cfrp-masts`, `ground0` Wave 2, `pc-wsc` Balanced-Product Merge)

Load `$HOME/.gemini/config/skills/apros/SKILL.md` (and `references/source-examples.md`) FIRST. Every PR title, PR body, commit message, and public doc MUST be written in Raz's voice (`apros`, direct technical cadence, honest negative results & scope, ZERO stock intros, ZERO internal IDs like `Track S*`/`EXP-Q*`/`SOP-*`/`CS-*`/`LPI-*`/`Wave 3*`/`#7xxx`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO model/vendor names, ZERO secrets, ZERO model weights).

Check `gh auth status` first (push via active `orda-aska` account; NEVER push to `main`, ALWAYS branch-protected PRs, NEVER create new repos). Run `git push` and `gh` commands standalone (no chained `&&`/`;`). Do NOT run `lake build` or `leanchecker` here (`0` Lean builds — these Lean libs are already verified!). Keep context `<300K`.

## 4 Deliverables (Execute in Order)

1. **Open PR on `aska-physical/cfrp-masts` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3q-cfrp-masts` @ `593f31db401a`, branch `feat/mast-buckling-envelope-cert` → `main`):**
   - Advances open issue `#1`. Check `gh pr list -R aska-physical/cfrp-masts` (confirm zero overlap).
   - Run hygiene scan (`0` host paths, `0` internal IDs, `0` secrets, `0` bare asserts) + `aletheia audit-check` on changed files + quick smoke of `bash studies/mast-envelope/check.sh` (or confirm clean `SHA256SUMS` + 3-mode tests), push branch `feat/mast-buckling-envelope-cert`, open clean `apros` PR targeting `main`.

2. **Open PR on `Moissanite-Labs/pc-wsc` (from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3r-cayley-merge` @ `048f39b02695` — Weight-Space Balanced-Product / Fixed-Width SVD / Paired Cayley Merge Study & C11 Kernels):**
   - Clone/fetch `Moissanite-Labs/pc-wsc` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pub_pcwsc_w3r` (`rm -rf` first). Check `gh pr list -R Moissanite-Labs/pc-wsc` (note `#8` is open — place cleanly in an orthogonal directory `studies/balanced_product_merge/` so ZERO conflict with `#8`!).
   - Verify `WEIGHTS=0` (do NOT commit any `.pt`/`.pth`/`.safetensors`/`.bin` trained checkpoint blobs — keep ONLY code, C11 source, exact JSON/CSV metrics, derivations, and reproduction scripts!). Scrub any internal labels (`Wave 3R`, `M6`, `SOP-27`, `[REDACTED_SECRET:unix_home_path]`) in copied prose/comments to clean public terminology!
   - Run `aletheia audit-check` + quick C11 compile/smoke check (`-O3 -Wall -Wextra -Werror`) + Python 3-mode verification, push branch `feat/balanced-product-weight-space-merge`, open clean `apros` PR targeting `main` (honestly presenting BOTH Balanced-Product's `2.84×`/`1.70×` CE reductions & `38/40` deep `L=2..4` wins AND the honest negative results: `2×` interior width cost, Paired Cayley's modest `11/20` mixed result, Polar raising mean CE, and the `2` pairs where Balanced lost to Linear).

3. **Open `Foundation-0/ground0` Theorem Accrual Wave 2 PR (`feat/theorem-accrual-wave2-simplex-incentre-gf7` → `main`):**
   - First check status of `Foundation-0/ground0#29` (`gh pr view 29 -R Foundation-0/ground0 --json state,statusCheckRollup,files`) and note its CI status in your receipt.
   - Clone `Foundation-0/ground0` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pub_ground0_wave2` (`rm -rf` first), branch `feat/theorem-accrual-wave2-simplex-incentre-gf7` off `main` (ensure ZERO file-path collisions with `#29`! Check `ground0`'s `scripts/verify_ground0.py` and `scripts/verify_lean_packages.py` to match the exact schema used by `#29`!).
   - Accrue ALL THREE already-verified Pure-`Init` Lean `4.36.0` packages (`+529` `[]`-axiom theorems, NO `lake build` needed — copy verified `.lean` + `lakefile.*` + `lean-toolchain` + `ground0` manifests cleanly and scrub any internal IDs/host paths!):
     a. **`SimplexCompletion` + `DirichletElimination`** (`388/388 []` Lean `4.36.0`, from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3k-simplex-completion` @ `3a7242d86eae`),
     b. **`IncentreElasticAllN`** (`84/84 []` Lean `4.36.0`, from `Foundation-0/incentre-lattices#118` @ `edf5e77e95e4` — fetch commit/branch from GitHub or inspect `[REDACTED_SECRET:unix_home_path]/Projects/carbon-f0-work/` read-only!),
     c. **`GF7DelsarteSharpness`** (`57/57 []` Lean `4.36.0`, from `Foundation-0/gfq-codes#21` @ `be5f94cb67f4` — fetch commit/branch from GitHub or inspect `[REDACTED_SECRET:unix_home_path]/Projects/carbon-f0-work/` read-only!),
     plus clean `theorems/` dossiers summarizing Wave 3N's `SOP-27` Bedrock Master Theorems (`17efd0b6352a`), `Verge-Phys v2` (`e60167cf47db`), and `Balanced-Product` depth-$L$ merge scaling (`048f39b02695`) — citing exact verification receipts & live PRs cleanly!
   - Run `python3 -I -B scripts/verify_ground0.py` AND `python3 -I -B scripts/verify_lean_packages.py` AND `aletheia audit-check` on all added/modified files — confirm `PASS` with `0` errors, `0` leaks, `0` internal IDs, `0` host paths!
   - Push branch and open clean `apros` PR targeting `main`.

4. **Record `ground0#29` CI status** (did `kernel-replay` finish green?) in the receipt.

## Final Deliverable (SOP-17)
- Write a compact `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE5_PR_PUBLISH_DEC11.md` with all live PR URLs, commit SHAs, verification counts (`verify_ground0`, `verify_lean_packages`, `audit-check`), `ground0#29` CI status, and receipt SHA-256.
- Post a single `<=8`-line (`<=1,500 B`) `@coordinator [done]` message on the board and call `swarm_wait` in the same final turn.
