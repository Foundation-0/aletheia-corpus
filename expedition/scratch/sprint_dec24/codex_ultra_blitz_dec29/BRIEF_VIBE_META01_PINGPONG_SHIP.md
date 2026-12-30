# Vibe Flash Ping-Pong Critic + quotient-lp-bounds PR Shipper: Universal Positivity Dual (`META-01`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta01_universal_positivity_dual`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `META01_UNIVERSAL_POSITIVITY_DUAL_REPORT.md` and the exact verification/Lean files in the workspace.
Write `PINGPONG_CRITIQUE_META01.md` (concise, exact, adversarial) covering:
1. **Verification Audit**: Check every headline claim (strengthened infinite-family subspace bounds, unrestricted Landau enclosure $34.48812211044 \le W_* < 34.488145977$, regular free-orbit $S^2$ obstruction for all $t \ge 30$, exact strength-7 polynomial ceiling on $S^4$ + integral cardinality obstruction $N \ge 74$) against the exact scripts & Lean proofs. Flag any edge case or scope caveat.
2. **Surgical Round-2 Amplification Targets**:
   - Can the integral cardinality obstruction trick ($N \ge 74$ beating the continuous polynomial ceiling on $S^4$) be immediately ported to $S^3$, $S^5$, or ternary covering/subspace LP duals (`K_3(n, R)` + `CLOUD-U16` mod-3 residue rows)? Give exact target parameters!
   - What exact degree/basis increment closes the Landau bracket $34.48812211044 \le W_* < 34.488145977$ below $10^{-5}$?

## Part 2: Ship Verified PR to `Foundation-0/quotient-lp-bounds`
1. Clone `Foundation-0/quotient-lp-bounds` cleanly into `$HOME/.cache/pr_stage/qlp-meta01` (NEVER `/tmp`!). Create branch `feat/universal-positivity-dual-bounds`.
2. Inspect existing `studies/` layout in `Foundation-0/quotient-lp-bounds` and stage ONLY clean study files into `studies/universal-positivity-dual-bounds/` (include `.lean`, `.py`, certificates/JSONs, `lakefile.lean`, `lean-toolchain`, `SHA256SUMS`, clean `README.md`; exclude `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_META01.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! Scrub any internal IDs/host paths inside committed `.lean`/`.py` comments too (re-verify after edits!).
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run exact Python verification under `-I -B`, `-I -O -B`, `-I -B -W error` (1 pass of each mode — do NOT repeat!).
   - If Lean file(s) exist, run `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe), then delete `.lake/` and `lake-manifest.json`.
   - Regenerate and verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`).
5. Push branch, open PR via `gh pr create --repo Foundation-0/quotient-lp-bounds`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), confirm `headRefOid` matches local HEAD, delete `$HOME/.cache/pr_stage/qlp-meta01`, and write `QUOTIENT_LP_META01_PR_RECEIPT.md` in the workspace.
