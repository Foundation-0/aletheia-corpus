# Vibe Flash Ping-Pong Critic + math0 PR Shipper: Invisible Assumption Barrier Audit (`META-06`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta06_invisible_assumption_barrier_audit`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `META06_INVISIBLE_ASSUMPTION_BARRIER_AUDIT_REPORT.md` and the exact verification/Lean scripts in the workspace.
Write `PINGPONG_CRITIQUE_META06.md` (concise, concrete, adversarial) covering:
1. **Verification Audit**: Check every quantitative finding (87 source docs / 205 obstruction lines / 3,713 passages; Landau $34.48812211044 \le W_* < 34.488145977$; spherical design multiplicity obstruction `< 1,326` points at strength `51`; sharp `672`-data-qubit minimum in the cyclic product qLDPC family; frozen-coloring extension obstruction + minimum `13`-edge modification for the 304-edge extremal graph) against the exact scripts & Lean files. Flag any overclaim or boundary caveat.
2. **Ping-Pong Action Plan (Breaking the Invisible Wall)**:
   - Among the 10 audited research targets, pick the **Top 3 concrete barrier-breaking experiments** where changing the retained information invariant (not brute-forcing deeper inside the same quotient!) is mathematically guaranteed to unlock new territory (e.g., non-cyclic or twisted qLDPC lifts escaping the 672-qubit cyclic product floor; non-free orbit / integral cardinality constraints escaping spherical design multiplicity obstructions; breaking the 13-edge basin wall in extremal graphs).

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-meta06` (NEVER `/tmp`!). Create branch `feat/information-quotient-barrier-audit`.
2. Inspect existing `studies/` layout in `Foundation-0/math0` and stage ONLY clean study deliverables into `studies/information-quotient-barrier-audit/` (include `.lean`, `.py`, crosswalk JSON/CSV/receipts, `lakefile.lean`, `lean-toolchain`, `SHA256SUMS`, clean `README.md`; exclude `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`, redundant huge `.zip` archives if unpacked files are present, `PINGPONG_CRITIQUE_META06.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! **CRITICAL**: Because this audit read 87 internal source docs, scrub ALL internal IDs (`Door *`, `META-*`, `LPI-*`, `Track S*`, `SOP-*`, `/home/<user>`, model/vendor names) out of any committed crosswalk tables/CSV/JSON/README before committing!
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run exact Python verification under `-I -B`, `-I -O -B`, `-I -B -W error` (1 pass each mode).
   - If Lean file(s) exist, run `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe), then delete `.lake/` and `lake-manifest.json`.
   - Regenerate & verify `SHA256SUMS`.
5. Push branch, open PR via `gh pr create --repo Foundation-0/math0`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), confirm `headRefOid` matches local HEAD, delete `$HOME/.cache/pr_stage/math0-meta06`, and write `MATH0_META06_PR_RECEIPT.md` in the workspace.
