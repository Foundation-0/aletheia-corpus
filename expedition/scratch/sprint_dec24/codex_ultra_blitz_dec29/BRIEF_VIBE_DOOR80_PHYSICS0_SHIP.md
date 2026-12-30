# Vibe Flash Ping-Pong Critic + physics0 PR Shipper: Exact Rational Thermodynamic-Limit Many-Body Quantum SDP Brackets (`Door 80`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door80_manybody_thermodynamic_sdp`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `DOOR80_MANYBODY_THERMODYNAMIC_SDP_REPORT.md` and the exact verification/certificate scripts in the workspace.
Write `PINGPONG_CRITIQUE_DOOR80.md` (concise, concrete, physics+math rigorous) covering:
1. **Exactness & Non-Circularity Audit**: Verify how the 19 exact rational thermodynamic-limit ground-state energy brackets across the 5 models (2D Square Heisenberg, $J_1$-$J_2$ at $J_2/J_1=0.50$, Kagome, Triangular, 2D Hubbard $U=8$ at $n=1$ and $n=7/8$) prove rigorous lower bounds (positive-semidefinite exact rational Cholesky/LDL^T certificates over translation-invariant tiles) and upper bounds (exact rational variational states) with zero floating-point gaps or finite-size leaps.
2. **Surgical Round-2 Amplification Targets (for Opus 5.6 / Astra ping-pong)**:
   - Which specific model among the 5 (e.g., 2D Square Heisenberg, Kagome, or Hubbard $U=8, n=7/8$) has the highest ROI for tightening the exact rational lower bound via one larger cluster tile or $SU(2)$/spin-flip/point-group symmetry reduction (without blowing up SDP size)?
   - Can the exact rational PSD certificate verifier plug straight into `META-08`'s `CoreCertKernel.lean` pure-`Init` Lean 4.37.1 kernel?

## Part 2: Ship Verified PR to `Foundation-0/physics0`
1. Clone `Foundation-0/physics0` cleanly into `$HOME/.cache/pr_stage/physics0-door80` (NEVER `/tmp`!). Create branch `feat/manybody-thermodynamic-exact-sdp-brackets`.
2. Inspect existing `studies/` (or top-level) layout in `Foundation-0/physics0` (check existing merged/open PRs on `Foundation-0/physics0`!) and stage ONLY clean study files into the matching path (e.g., `studies/manybody-thermodynamic-exact-sdp-brackets/`). Check total file size before committing — do NOT commit huge redundant zip archives if the unpacked/compact JSONs are already included or vice versa; keep total PR size clean and verifiable (no `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_DOOR80.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! Scrub any internal IDs/host paths inside committed comments/docs (re-verify after edits!).
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run exact Python verification under `-I -B`, `-I -O -B`, `-I -B -W error` (1 pass each mode).
   - If Lean file(s) exist, run `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe), then delete `.lake/` and `lake-manifest.json`.
   - Regenerate & verify `SHA256SUMS`.
5. Push branch, open PR via `gh pr create --repo Foundation-0/physics0`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), confirm `headRefOid` matches local HEAD, delete `$HOME/.cache/pr_stage/physics0-door80`, and write `PHYSICS0_DOOR80_PR_RECEIPT.md` in the workspace.
