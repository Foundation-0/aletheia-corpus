# Brief: Independent Audit, Lean Certification & PR Ship for OPUS-08 (Non-Abelian Sub-200 qLDPC + F4 Hermitian-Rank-Split Bounds)

## Context & Workspace
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188`

An earlier frontier run completed:
- **Track A (`trackA/`):** Non-Abelian 2BGA weight-6 CSS code `[[192, 12, 14]]` over `SmallGroup(96, 17)` (`a={0,1,15}, b={0,20,85}`), independent cluster-DFS exact distance verifier (`scripts/pydist.py`), calibrations (`[[144,12,12]]`, `[[192,16,12]]`), and a partial group census (`trackA/census/*.jsonl`, 285+ groups completed).
- **Track B (`trackB/`):** Complete 3,490-cell `GF(4)` Hermitian-rank-split sweep (`trackB/hsplit_sweep_results.jsonl`, 0 errors), live `codetables.de` HTML snapshots with SHA-256 verification (`trackB/live_codetables_all.json`, `live_codetables_raw/`), including unconditional exclusions at `[98,16]_4 d=61`, `[143,13]_4 d=97`, `[191,10]_4 d=136`, `[195,10]_4 d=139`, `[197,7]_4 d=144` (plus any additional strict wins in the 3,490-cell sweep).
- **Exact Python Verifier:** `opus08_verify.py` (stdlib-only, zero floats, zero bare asserts).
- **Lean 4.37.1 Library (`lean/`):** `lean/LibPart.lean` (GF(2) linear algebra) and `lean/LPPart.lean` (LP weak duality + Hermitian-rank semantic layer), which already compiled with zero errors; only the certificate generator / main Lean module and `lakefile.toml` + `lean-toolchain` need to be finalized and verified.

## CRITICAL HOST & LEAN SAFETY RULES (MUST OBEY)
1. **NEVER run `leanchecker --help` or `leanchecker --version`!** Lean 4.37.1 has a CLI bug where `--help`/`--version` hangs indefinitely and leaks 10–16 GiB RAM. Always invoke `$HOME/.local/bin/leanchecker --fresh <ModuleName>` directly with `timeout 300`.
2. **NO GPU + Lean overlap & Host Guard (`K-06`):** Before running `lake build`, `leanchecker --fresh`, or `opus08_verify.py`, wait until `MemAvailable >= 12 GiB` and GPU memory used `< 200 MiB`, and serialize Lean builds with `flock "$HOME/.cache/aletheia-pools/lean.lock"`.
3. **Staging hygiene:** Stage all git clones strictly under `$HOME/.cache/pr_stage/<slug>/` (NEVER `/tmp`), and delete the staging directory after pushing.

## Tasks (Execute End-to-End)
1. **Audit Track B (3,490-cell sweep) & Track A (Census + Live Prior Art):**
   - Run `opus08_verify.py` 3× under R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout SHA-256, `floats_used: false`, `0` bare asserts, and `ALL CHECKS PASSED`.
   - Tabulate EVERY Track B cell where our unconditional Hermitian-rank-split bound strictly beats LIVE `codetables.de` (`live_codetables_all.json`) and cross-check against `Foundation-0/quotient-lp-bounds` PR #50 (`../vibe_ready3_f4_hermitian_metacyclic_sieve/QLP_F4_HERMITIAN_PR_RECEIPT.md`) and known prior art (Sambale, Maruta, Feulner, Grassl) so every cell is honestly tagged `N0` vs `N1 UNCONDITIONAL` vs `N1 EXT_LICENSED`. Do NOT overclaim `[116,7]_4 d=83` (already known by Sambale, `N0`).
   - Audit Track A `[[192, 12, 14]]` (`SmallGroup(96, 17)`) AND scan all completed `trackA/census/*.jsonl` for any sub-200 `w<=6` CSS code that improves or matches the live `unitaryfoundation/qldpc-challenge` Pareto frontier (see `../nano_peer_scout/PEER_CONVERGENCE_SCOUT_REPORT.md` — note `[[192, 12, 14]]` is ALREADY on the `qldpc-challenge` board as a parameter point, so classify `[[192,12,14]]` honestly as `N0` parameter point unless the specific non-Abelian 2BGA realization or another census code establishes a new Pareto point or structural property). Check whether any census code beats `[[192,12,14]]` or hits an uncovered sub-200 Pareto cell!
   - Also record any Track C (`W(188, w)`) findings from `opus08_qldpc_f4.log` if certified; if Track C only yielded literature reconnaissance without a new matrix, state that honestly and do not inflate it.

2. **Finish Pure-`Init` Lean 4.37.1 Certification (`lean/`):**
   - Inspect `lean/LibPart.lean` and `lean/LPPart.lean`. Create `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml`, and the generated certificate module (pure `import Init`, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only `[propext, Quot.sound, Classical.choice]` via `#print axioms`).
   - Certify ALL unconditional strict `N1` Track B Hermitian-rank-split exclusions (especially `[143,13]_4: 97->96`, `[197,7]_4: 144->143`, `[191,10]_4: 136->135`, `[195,10]_4: 139->138`, `[98,16]_4: 61->60`, plus any newly discovered unconditional strict wins in `hsplit_sweep_results.jsonl`) AND Track A `[[192,12,14]]` (`SmallGroup(96,17)` CSS orthogonality, weight 6, rank/dimension `k=12`, and explicit weight-14 logicals).
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`, verify `lake build` (`RC=0`) and `timeout 300 $HOME/.local/bin/leanchecker --fresh <MainModule>` (`RC=0`).

3. **Open Verified PR(s) with Mandatory `apros` Gate:**
   - Read `$HOME/.agents/skills/apros/SKILL.md` before writing ANY external prose.
   - Check existing open PRs on `Foundation-0/quotient-lp-bounds` and `Foundation-0/math0` (`gh pr list`) to avoid branch or path collisions.
   - Ship Track B (unconditional `GF(4)` Hermitian-rank-split bounds + Lean certificates + 3× R4 exact verifier + live `codetables.de` SHA-256 snapshot) as a clean PR to `Foundation-0/quotient-lp-bounds` (folder-first, distinct from PR #50).
   - If Track A has certified Lean + exact-distance non-Abelian 2BGA sub-200 census & `[[192,12,14]]` verification (or a new Pareto code from `census/*.jsonl`), ship Track A cleanly to `Foundation-0/math0` (or include alongside if unified — prefer clean repo fit: Track B -> `Foundation-0/quotient-lp-bounds`, Track A -> `Foundation-0/math0`).
   - Verify in a **fresh clone** under `$HOME/.cache/pr_stage/<slug>/`: 3× R4 verifier (`RC=0`), `lake build` + `timeout 300 $HOME/.local/bin/leanchecker --fresh` (`RC=0`), `sha256sum -c SHA256SUMS`, zero `/home/` paths, zero secrets, zero internal IDs (`OPUS-*`, `READY-*`, `Track *`, `LPI-*`, `SOP-*`, `CS-*`, `Door *`), zero model/vendor/CLI names, zero em dashes, zero `@`-mentions.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on README, staged PR body, and re-fetched live PR body (`0/0` violations). End PR body with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Delete `$HOME/.cache/pr_stage/<slug>/` after push.

4. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188/OPUS08_FINISH_SHIP_RECEIPT.md` (<= 80 lines) containing:
     - Exact Track B unconditional `N1` win table vs live `codetables.de` (count + cells + what upgraded from PR #50),
     - Exact Track A census top codes + honest `N0/N1` status vs live `unitaryfoundation/qldpc-challenge`,
     - 3× R4 SHA-256, fresh-clone `lake build` + `leanchecker --fresh` receipts, `#print axioms` output, `apros 0/0` receipts, and live PR URL(s) + commit SHA(s).
