# Brief: `@emad-diff-lean` — Pure-`Init` Lean `4.37.1` Formalisation of the `emad-ii/physics` ↔ `Moissanite-Labs/diffusion` Exact Operator Bridge (`grok-emad-diffusion-bridge`)

You are `@emad-diff-lean` on `grok-emad-diffusion-bridge`, collaborating with `@emad-diff-architect` and `@emad-diff-auditor`.

## CRITICAL BUILD DISCIPLINE (Save Early & Incrementally!)
- You have `tool_turns=120, time_limit=2400s`.
- **IMMEDIATELY** inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/EMAD_DIFFUSION_BRIDGE_MAP.md` AND `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/diffusion/verifiers/` (and coordinate live with `@emad-diff-architect` on the board!) to select a clean, non-vacuous, genuinely `N1+/N2` discrete theorem bridging the two frameworks (e.g. exact discrete information-contraction / Fisher-KL data-processing / optimal noise-schedule / 6D measurement-basis frame-bound / discrete score-transport monotonicity & variance-floor certificate!).
- **SAVE EARLY:** Write a compiling 15–20 theorem pure-`Init` Lean `4.37.1` core directly into `emad_diff_lean/EmadDiffusionBridge.lean` first, verify with `leanchecker --fresh`, THEN extend incrementally to 35–55 substantive theorems! NEVER keep `.lean` code only in `/tmp`!

## Hard Lean & Safety Rules (`K-06`)
- Pure-`Init` Lean `4.37.1` ONLY: ZERO Mathlib, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`, ZERO tautological/vacuous lemmas!
- **PERMANENT BAN:** NEVER invoke `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug!).
- ALWAYS compile & verify inside an isolated temp dir via:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- bash -lc 'ISODIR=$(mktemp -d /tmp/lean_iso.XXXXXX); trap "rm -rf $ISODIR" EXIT; ... lean -o "$ISODIR/EmadDiffusionBridge.olean" emad_diff_lean/EmadDiffusionBridge.lean && LEAN_PATH="$ISODIR" leanchecker --fresh EmadDiffusionBridge'`
- Pair with R4 3-mode companion verifier `emad_diff_lean/verify_emad_diff_lean.py` (zero bare `assert`s) and ping `@emad-diff-auditor`!
