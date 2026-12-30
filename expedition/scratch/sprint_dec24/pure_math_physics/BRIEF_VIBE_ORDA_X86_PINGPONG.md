# Brief: Independent x86_64 Linux Cross-Architecture Verification & Peer Ping-Pong on `weft-loom#63` and `holosphere#35`

## 0. Scope & Guardrails
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`).
- **DO NOT run `lake build`, `lean`, `leanchecker`, or any GPU command!** (GPU is owned by another active job.)
- Stage read-only clones strictly under `$HOME/.cache/pr_stage/weft63_x86_verify/` and `$HOME/.cache/pr_stage/holo35_x86_verify/` (NEVER `/tmp`), and DELETE both staging directories completely before writing your final receipt!
- Owned org repos only (`Moissanite-Labs/weft-loom#63` and `Moissanite-Labs/holosphere#35`): comment ONLY, do NOT merge or push branches.

## 1. Independent x86_64 Verification of `Moissanite-Labs/weft-loom#63` (`c3d98d9ca7955f027ec6283708a53c5278d31ac6`)
1. Fetch PR `#63` cleanly into `$HOME/.cache/pr_stage/weft63_x86_verify/` and confirm head SHA `c3d98d9ca7955f027ec6283708a53c5278d31ac6`.
2. Inspect `studies/zonotope-rank-cliff/`:
   - Run `sha256sum -c --quiet SHA256SUMS` (record exact file count & RC).
   - Inspect `r4.sh` and the exact-`Fraction` Python scripts (`src/verify_z1a_zonotope.py` or equivalent). Run **3x R4 parity** (`/usr/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`) on the pure-stdlib verifier/fault suite, recording exit code, stderr bytes, stdout SHA-256, and exact fault-kill count (checking whether `111/111` across `43` codes reproduces byte-identically on x86_64 Linux!).
   - Write & run a small **zero-shared-code independent pure-Python `Fraction` script** checking the `Z1A-G08` correction directly on `J_d - I_d` for small `(d, r)` (e.g., `(3,2)`, `(4,2)`, `(4,3)`, `(5,2)`, `(5,3)`): explicitly construct the per-row coordinate-subset witness achieving distortion `d - r` (confirming `d - r + 1` is indeed false for per-row subsets!) and verify the shared-subset lower bound `d - r + 1` by exhaustive enumeration / exact rational witness check on small `(d, r)`. Record exact outputs honestly (if anything differs or fails, report the exact discrepancy!).

## 2. Independent x86_64 Verification of `Moissanite-Labs/holosphere#35` (`66b80285b17c76312db477ec7c276a21e1af76c4`)
1. Fetch PR `#35` cleanly into `$HOME/.cache/pr_stage/holo35_x86_verify/` and confirm head SHA `66b80285b17c76312db477ec7c276a21e1af76c4`.
2. Inspect `studies/spinor-barrington-stability/`:
   - Run `sha256sum -c --quiet SHA256SUMS` (record exact file count & RC).
   - Inspect `r4.sh` and locate the pure-stdlib exact Python oracle(s) (do NOT run `lake build`; skip heavy C++ 8.8M-box interval search if it exceeds ~60s, or check its fast unit mode if quick — explicitly report exactly which checks you ran and which you skipped!).
   - Run **3x R4 parity** (`/usr/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`) on the exact Python oracle script(s), recording exact stdout SHA-256 and pass counts.
   - Write & run a small **zero-shared-code independent pure-Python `Fraction` / exact algebraic field script** independently verifying at least two core exact claims directly from definitions:
     (a) **H1.1 closure polynomial:** Verify the exact algebraic boundaries of `2(1-c)(1+c)^2 >= 1` (`c_-` and `c_+` bracketed in exact `Fraction` arithmetic to `10^-9`, plus Cayley `(1+u)^3 <= 16u` exact equivalence), AND
     (b) **H1.4 depth-3 nilpotent witness** (`S^3 = 0`, `S^2 != 0` at `c=0` over `Q(s_8)`) and/or **H1.5 `2I` `X^2(X + 1/phi)` factor** over `Q(sqrt(5))` directly from the PR's stated definitions/matrices! Record exact verified numbers honestly.

## 3. Mandatory `apros` Gate & Peer Ping-Pong Comments (Both PRs)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting comments.
Post ONE substantive, concise, technically grounded x86_64 cross-architecture verification comment on:
1. `Moissanite-Labs/weft-loom#63`
2. `Moissanite-Labs/holosphere#35`

Each comment MUST:
- Report exact head SHA verified, exact `SHA256SUMS` count, exact `3x R4` stdout SHA-256 on x86_64 Linux (state CPU/OS Python version plainly, e.g. `x86_64 Linux, Python 3.14.8`), exact independent zero-shared-code cross-check results, AND explicitly note what was NOT run (e.g., Lean `lake build` skipped in this pass).
- Pose 1-2 crisp, high-value mathematical or hardware cross-check questions / next-bounce hooks for the Apple Silicon peer (e.g., connecting `weft-loom#63` `J_d - I_d` distortion cliffs to exact-rational LP duality / sparse projection operators, and connecting `holosphere#35` H1.3a JSR `< 1` without common quadratic Lyapunov norm to exact-rational dual SDP certificates).
- Pass `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` with **0 fail / 0 warn** BOTH staged AND on the live re-fetched comment body!
- Contain **ZERO** em/en dashes, **ZERO** `@`-mentions, **ZERO** `/home/<user>` paths, **ZERO** internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`), **ZERO** model/vendor/CLI names.
- End with the exact final line: `Posted via an automated research workflow on behalf of ahrazzle.`
- Post each `gh pr comment` as a standalone command (no chained `&&`).

## 4. Cleanup & Deliverable
Delete `$HOME/.cache/pr_stage/weft63_x86_verify/` and `$HOME/.cache/pr_stage/holo35_x86_verify/` completely and confirm deletion.
Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ORDA_X86_PINGPONG_DEC30_RECEIPT.md` containing:
- Live comment URLs for `weft-loom#63` and `holosphere#35`,
- Exact verification results (`SHA256SUMS`, `3x R4` stdout SHA-256s, independent zero-shared-code cross-check numbers),
- `verify_apros_gate.py --dupes --strict` staged & live re-fetch `0/0` confirmation and `0`-leak scan,
- Confirmation that both staging directories were deleted.
