# Task: Package, Clean, Verify, and Ship Exact-Rational Flag-Algebra SOS Certificates, `ex(n, K_{2,3})` Analytical Upper Proofs, and Ramsey/Turán Witnesses to `Foundation-0/math0`

You are a meticulous release engineer shipping an exact extremal-combinatorics & flag-algebra certificate study to `Foundation-0/math0`. Do NOT use GPU or Lean. Stage ONLY inside `$HOME/.cache/pr_stage/math0_flag_algebras_turan` (NEVER `/tmp`). Delete the staging directory after the PR is opened.

## 1. Source Artifacts
Source directory (read-only reference):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door61_ramsey_turan_flag_algebras`

Key verified results to preserve with 100% scientific precision and honest novelty accounting:
- **Analytical `ex(n, K_{2,3})` upper bounds (`turan.md`):**
  - $304 \le \mathrm{ex}(56, K_{2,3}) \le 305$ (strict analytical reduction from `308` in Mattheus's table; narrows gap to `1` edge).
  - $162 \le \mathrm{ex}(37, K_{2,3}) \le 164$ (strict analytical reduction from `166` in Mattheus's table).
- **14 exact-rational $LDL^T$ flag-algebra SOS certificates (`211` PSD blocks, `6,622` strictly positive rational pivots, zero floating-point trust):**
  - Sharp exact proofs: $\pi(F_5) = 2/9$, $M(K_3) = 1/4$, triangle-free pentagon density $= 24/625$, $I(K_{1,3}) = 1/2$.
  - Order-6 tetrahedron $\pi(K_4^{(3)}) \le 56166560183 / 10^{11}$ (`964` hosts), order-7 $\pi(K_4^{(3)-}) \le 7378663803 / 25000000000$ (`8,157` hosts), tight $C_5^{(3)}$ $\pi \le 46828663633 / 10^{11}$, order-7 $M(K_4)$, $M(K_5)$, $I(P_4)$, $I(C_5)$, and oriented-graph directed-triangle bound $\delta^+/N < 344359/10^6$.
- **Exhaustively verified finite witnesses (`N0`):** `10` Ramsey colorings (`R(3,10)>40` through `R(3,3,3,3)>51`), `164` ordinary Turán graphs across $25 \le n \le 65$ ($C_4, C_6, K_{2,3}, K_{3,3}$), and `1` weighted $K_5$ construction.
- **`34/34` adversarial mutations rejected**; R4 3-flag parity byte-identical.

## 2. Clean Staging & Scrub (ZERO Internal IDs / Host Paths / Logs)
1. Clone `Foundation-0/math0` cleanly to `$HOME/.cache/pr_stage/math0_flag_algebras_turan`. Create branch `feat/exact-flag-algebra-sos-turan-ramsey`.
2. Inspect recent PRs on `Foundation-0/math0` (`gh pr list -R Foundation-0/math0 --limit 6`) to match the exact directory convention.
3. Read `STAGING.md` in the source directory for file guidance, then copy clean artifacts (`DOOR61_RAMSEY_TURAN_FLAG_REPORT.md` -> `README.md`, `verify_door61_exact.py` -> `verify_flag_turan_exact.py`, `ramsey.md`, `turan.md`, `R4.txt`, `certificates/`, `witnesses/`, `prior_art/`, `search/` scripts excluding compiled binaries/logs). EXCLUDE `astra_ultra_door61.log`, any `*.o`/compiled executables, `__pycache__`, `.pyc`, and any files `> 15 MB`. Update all internal references to renamed files (`README.md`, `verify_flag_turan_exact.py`).
4. Scrub EVERY occurrence of:
   - Internal IDs (`Door 61`, `door61`, `Door61`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`)
   - Local host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`, `expedition/scratch`)
   - Model/vendor/CLI names (`codex`, `astra`, `vibe`, `mistral`, `gemini`, `claude`, `opus`)
   - Em dashes and `@`-mentions.

## 3. Verification (R4 3-Flag Parity + `SHA256SUMS` + `apros --dupes --strict`)
1. Run `verify_flag_turan_exact.py` inside the staged repo under ALL THREE R4 modes with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming exit `0`, `0` bare `assert`s, byte-identical stdout, and `34/34` mutations rejected. Refresh `R4.txt` and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `turan.md`, `ramsey.md`, PR title, and PR body until `0` failures!
3. Verify zero scrub grep hits (`git grep -iE 'door.?61|LPI-|SOP-|CS-[0-9]|Track S|KG-|/home/|shahid|codex|astra|vibe|mistral|gemini|claude|opus'` -> 0 hits).

## 4. Push, Open PR, Cleanup, Receipt
1. Commit cleanly, push branch, open PR on `Foundation-0/math0` via `gh pr create`.
2. Delete `$HOME/.cache/pr_stage/math0_flag_algebras_turan` completely (`rm -rf`).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door61_ramsey_turan_flag_algebras/MATH0_DOOR61_PR_RECEIPT.md` with live PR URL, commit SHA, staged directory path, R4 3-flag parity & mutation count, `sha256sum -c` result, `apros --dupes --strict` result, scrub grep `0`, and cleanup confirmation.
