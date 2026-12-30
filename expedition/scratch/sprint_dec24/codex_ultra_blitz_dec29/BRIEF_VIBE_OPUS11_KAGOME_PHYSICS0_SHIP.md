# Brief: Package & Ship `OPUS-11` (Exact-Arithmetic Lower Bound `e_0 >= -447865601/10^9 = -0.447865601` on Infinite 2D Kagome Spin-1/2 Heisenberg Antiferromagnet + Pure-`Init` Lean 4.37.1 `-0.4781` Torus Theorem) to `Foundation-0/physics0`

## Context & Hardware Guard (`K-06`)
Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus11_kagome_heisenberg_sos`
**STRICTLY CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`).**
- **NEVER run `leanchecker --help` or `leanchecker --version`** (known 15+ GiB RAM leak in Lean 4.37.1).
- Serialize ALL Lean commands (`lake build`, `leanchecker --fresh`) under `flock "$HOME/.cache/aletheia-pools/lean.lock"`, checking `MemAvailable >= 10 GiB` and GPU idle (`< 200 MiB`) first.

`OPUS-11` established a **new strongest exact-arithmetic lower bound** on the ground-state energy per site of the infinite 2D Kagome spin-1/2 Heisenberg antiferromagnet ($H = \sum_{\langle ij\rangle} S_i \cdot S_j$):
- **Main 14-site cluster exact-arithmetic + weak-monotonicity entropy inequality bound:** **$e_0 \ge -447865601/10^9 = -0.447865601$** (`6,864` strictly positive `LDL^T` pivots, beating the prior strongest exact-integer certificate `-0.449032` by `+0.001166`, the 19-site `avonlabs` exact rational `-0.452310` by `+0.004444`, and Misguich–Bernu 24-site numerics `-0.454976` by `+0.007110`).
- **12-site star exact-arithmetic bound:** **$e_0 \ge -451638801/10^9 = -0.451638801$** (`1,848` strictly positive pivots, `8/8` adversarial mutations rejected).
- **Pure-`Init` Lean 4.37.1 theorem (`80` theorems):** **$E_0 \ge -0.4781$ per site on every $L \times L$ torus with $L \ge 3$** (`lake build` + `leanchecker --fresh` RC=0, standard axioms only).

## HARD RULES (ZERO EXCEPTIONS)
1. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before drafting `README.md` or the PR body.
   Gate EVERY public text file (`README.md`, staged PR body, and re-fetched live PR body) with:
   `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> MUST return `0 failure(s), 0 warning(s)`.
   Zero em dashes, zero `@`-mentions, zero internal IDs (`OPUS-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `EXP-Q*`, `Track *`, `Door *`), zero `/home/<user>` paths, zero model/vendor/CLI names. End the PR body with `Posted via an automated research workflow on behalf of ahrazzle.`.
2. **Preserve FULL Law-4 scientific honesty from `OPUS11_KAGOME_HEISENBERG_REPORT.md`:**
   - Explicitly separate what Lean 4.37.1 proves (`-0.4781` on every $L \times L$ torus $L \ge 3$) from what the zero-float exact Python verifier checks (`-0.447865601` 14-site & `-0.451638801` 12-site, combined with the published weak-monotonicity / reduced-density-matrix entropy inequality step to the infinite lattice).
   - Explicitly cite the prior-art comparison table honestly, including `-0.449032` (exact integer, unreviewed PR `#344906`) and `-0.446080` (controlled floating-point, unreviewed PR `#382474`, which remains stronger in floating point than our exact-arithmetic bound), `avonlabs` `-0.452310`, Misguich–Bernu `-0.454976`, Raikos–Capponi–Alet `-0.475194`, Anderson `-1/2`, and DMRG `-0.4386(5)`. Do NOT quote any fabricated PRX Kagome bound.
   - Explicitly note that the 8/8 adversarial mutations were run on the 12-site certificate (and explain clearly if 14-site takes ~7m per run).
3. **Close the tiny R4 receipt gap cleanly:**
   - Read `OPUS11_KAGOME_HEISENBERG_REPORT.md` and `R4.txt` to check which 3× R4 runs already have verified stdout SHA-256 + RC=0 + 0-byte stderr.
   - Run 3× R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_opus11_exact.py` for the 12-site certificate (fast, seconds, including 8/8 mutations!) AND ensure the 14-site certificate has clean recorded RC=0 + 0-byte stderr + byte-identical SHA-256 across all 3 modes (NOTE: check `r4/` directory first — if `r4/` already has all 3 byte-identical 14-site outputs with 0-byte stderr, verify one clean RC=0 run in `-I -B -W error` or re-run cleanly if fast enough within budget; never exceed your timeout!).
4. **File size & git hygiene:** Check sizes of `cert_main14.json.gz` (~4.1 MB) and `cert_star12.json.gz` (~1.7 MB) — both are clean compact gzipped JSON certificates (well under GitHub's 50 MB warning limit and consistent with `Foundation-0/physics0#31`!). Do NOT commit `.lake/`, `opus11_kagome.log`, `.pkl`, `.cur`, or `search/` scratch artifacts. Commit ONLY clean study deliverables (`README.md`, `verify_opus11_exact.py`, `cert_main14.json.gz`, `cert_star12.json.gz`, `lean/{lakefile.*,lean-toolchain,*.lean,...}`, `SHA256SUMS`).
5. **Stage strictly under `$HOME/.cache/pr_stage/physics0_kagome_heisenberg/`** (NEVER `/tmp`), and remove `$HOME/.cache/pr_stage/physics0_kagome_heisenberg*` after fresh-clone verification.

## Exact Checklist
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus11_kagome_heisenberg_sos/OPUS11_KAGOME_HEISENBERG_REPORT.md` + `R4.txt` + `lean_receipt.txt`.
2. Verify `verify_opus11_exact.py` has zero bare `assert`s and zero float/complex operations in the verification path; verify 3× R4 byte-identical SHA-256 & 0-byte stderr & RC=0 on the 12-site certificate (with 8/8 mutations) and confirm 14-site exact verification RC=0 + SHA-256 parity.
3. Clone `Foundation-0/physics0` into `$HOME/.cache/pr_stage/physics0_kagome_heisenberg`, inspect existing `studies/` layout (match `physics0#31` convention cleanly), create branch `feat/kagome-heisenberg-exact-lower-bound`, and populate `studies/kagome-heisenberg-exact-lower-bound/`.
4. Regenerate `SHA256SUMS` covering every file in `studies/kagome-heisenberg-exact-lower-bound/` except itself; verify `sha256sum -c SHA256SUMS`, zero `/home/` paths, zero internal IDs, and `apros --dupes --strict` `0/0` on `README.md`.
5. Commit, push, and open PR on `Foundation-0/physics0` via `gh pr create` with an `apros 0/0`-gated PR body.
6. Re-fetch live PR body via `gh pr view <num> -R Foundation-0/physics0 --json body --jq .body` and confirm `verify_apros_gate.py --dupes --strict` returns `0 failure(s), 0 warning(s)`.
7. Fresh-clone verify in `$HOME/.cache/pr_stage/physics0_kagome_heisenberg_verify`:
   - `sha256sum -c SHA256SUMS` (100% OK)
   - 3× R4 Python verifier on 12-site (and 14-site if time permits, or exact hash match)
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`: `lake build` (RC=0, zero warnings) + `#print axioms` (standard axioms only) + `timeout 240 lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` (RC=0).
8. Delete `$HOME/.cache/pr_stage/physics0_kagome_heisenberg*` and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus11_kagome_heisenberg_sos/PHYSICS0_OPUS11_KAGOME_PR_RECEIPT.md`.
