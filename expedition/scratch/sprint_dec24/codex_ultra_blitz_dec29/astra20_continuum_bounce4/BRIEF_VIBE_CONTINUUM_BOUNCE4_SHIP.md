# Ship ASTRA-20 Continuum Bounce-4 to Foundation-0/continuum#106 & Post Ping-Pong Reply on #102

**Target Repo:** `Foundation-0/continuum`
**Source Dir:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra20_continuum_bounce4`
**Stage Dir (MUST use this, NEVER `/tmp`):** `$HOME/.cache/pr_stage/continuum_bounce4_ship`
**Receipt to write:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra20_continuum_bounce4/CONTINUUM_BOUNCE4_SHIP_RECEIPT.md`

## Step-by-Step Requirements (Zero Shortcuts)
1. **Read `apros` skill FIRST:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so all prose matches Raz's voice and passes `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings).
2. **Inspect open PR #106 and #102 on `Foundation-0/continuum`:**
   - Get PR #106's head branch name (`gh pr view 106 -R Foundation-0/continuum --json headRefName,headRefOid,title,url`) and inspect #102's latest commits (`gh pr view 102 -R Foundation-0/continuum --json headRefName,headRefOid,comments`).
   - Clone `Foundation-0/continuum` into `$HOME/.cache/pr_stage/continuum_bounce4_ship/continuum` and checkout PR #106's head branch cleanly.
3. **Stage Bounce-4 deliverables inside PR #106:**
   - Place the study under `studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/bounce4/` (check existing layout of `studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/` first so it fits seamlessly!).
   - Copy `solver_bounce4.py`, `verify_bounce4.py`, `BOUNCE4_RESULTS.json` (verify exact SHA-256 `73afc4a14c640cf7c165272a68f01825076b8ed08cd08538068933a495d3d866` — keep unmodified!).
   - Create clean `REPORT.md` from `ASTRA20_CONTINUUM_BOUNCE4_REPORT.md` AND a concise `README.md`:
     * Strip ANY `/tmp/...` example paths (replace with `out/spherical.json` etc.), ANY `/home/<user>` host paths, ANY internal IDs (`ASTRA-20`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`), ANY model/vendor/CLI names, ANY `@`-mentions, and ANY em dashes (`—` / `–`).
     * Ensure `README.md` passes `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` with `0` failures, `0` warnings.
     * Ensure `REPORT.md` passes `verify_apros_gate.py --dupes --strict` with `0` failures (and `0` warnings if feasible; fix any failure or warning!).
   - Check `solver_bounce4.py` and `verify_bounce4.py` for zero `/home/<user>` paths, zero internal IDs, zero model/vendor names, zero bare `assert`s.
   - Generate `SHA256SUMS` covering all files in `bounce4/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
4. **Verify `3x R4` Parity + Mutations in Stage:**
   - Run `verify_bounce4.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (empty stderr, byte-identical stdout matching `0081c363bd6265a7329d0f2ed863e8bb6fc86ef9f57465667c8f33d87d0cff72` if unchanged, plus confirm `228/228` negative-control mutation kills!).
5. **Commit, Push to PR #106's Branch, and Fresh-Clone Verify:**
   - Commit cleanly on PR #106's branch, push to `origin` (`git push` standalone, no chained operators).
   - Fresh-clone PR #106's branch into `$HOME/.cache/pr_stage/continuum_bounce4_ship/fresh_verify/`, verify `sha256sum -c SHA256SUMS`, AND run `3x R4` parity on `verify_bounce4.py` in the fresh clone!
6. **Post Collaborative Ping-Pong Reply on `Foundation-0/continuum#102`:**
   - Draft `$HOME/.cache/pr_stage/continuum_bounce4_ship/pr102_comment.md` following `apros` (Raz's voice, direct, honest, zero fluff, zero em dashes, zero `@`-mentions, zero internal IDs/model names/host paths, ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Include concrete, verifiable peer-exchange facts pointing to the new commit on PR #106:
     * Independently reproduced the `(0.9, 0.1, 30)` third-bounce benchmark across all seven checks `T1-T7` with worst 800-vs-1120 grid discrepancy `0.0341%`, and confirmed the momentum-constraint denominator nuance (`self-normalized` vs energy-normalized).
     * Proved the exact smooth axial-peak identity ($\boldsymbol{\lambda} = \epsilon\sqrt{1+\delta}(1,1,-2)/\sqrt{6}$), the vacuum Kasner reflection involution ($p_i^+ = 2/3 - p_i^-$, proving the clock alone does not contract onto one Kasner angle), and the charged spherical infinite-peak radius law ($r_{k+1} \sim (128/27)^{1/3} E_c r_k^3$).
     * Directly investigated the two stalled high-spin $E_c=100$ runs: with a signed clock offset and intermittent coordinate remaps, `(0.5, 0.5, 100)` reaches `2 - 10^-30`, `(0.2, 0.9, 100)` reaches `2 - 10^-26`, and pure Kerr `(0, 0.9, 100)` reaches `2 - 10^-25` — demonstrating that the earlier `2 - 10^-11` stop is a moving numerical barrier rather than a physical scale, while honestly noting that these $E_c=100$ crossings remain **unresolved** due to unacceptable angular-momentum drift at the endpoints (no interpolation across the gap).
     * Showed at common lower wall $E_c=1$ that spin strongly changes third-peak twist share (`7.64e-7` at `(0.9, 0.1)` vs `0.07761` at `(0.2, 0.9)` and `0.07571` for pure Kerr `(0, 0.9)`, non-monotonic in spin at fixed `Q=0.2`), and that five rotating controls (including high-spin and pure Kerr at `E_c=0.3`) cleanly cross phase 3 to phase `3.9` (fourth peak) with `< 0.05%` grid agreement.
     * Invite peer cross-check on the `E_c=0.3` / `E_c=1` high-spin runs and angular-momentum-conserving remap strategies for `E_c=100`.
   - Gate `pr102_comment.md` with `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings) BEFORE posting.
   - Post via `gh pr comment 102 -R Foundation-0/continuum --body-file ...`, then IMMEDIATELY re-fetch the live posted comment via `gh api` into `live_pr102_comment.md` and verify `verify_apros_gate.py --dupes --strict live_pr102_comment.md` passes `0/0`!
7. **Cleanup & Receipt:**
   - Delete `$HOME/.cache/pr_stage/continuum_bounce4_ship/` completely and verify deletion.
   - Write `CONTINUUM_BOUNCE4_SHIP_RECEIPT.md` with: PR #106 URL + new commit SHA, PR #102 comment URL, fresh-clone `SHA256SUMS` count, fresh-clone `3x R4` SHA-256, mutation kill count (`228/228`), `apros` verdicts (`README.md`, `REPORT.md`, staged & live #102 comment), and stage-dir cleanup confirmation.
