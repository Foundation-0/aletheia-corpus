You are integrating two clean-room Aletheia research tools (LPI-145 Cogentic + LPI-146 Lean/code navigation) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/` without bloating `AGENTS.md` (DO NOT touch `AGENTS.md` or `SKILL.md`!).

STRICT LICENSE & HYGIENE RULES:
- ZERO code copied from `1337isnot1337/cops` (`license: null`, quarantined!). Our clean-room prototype at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/cops_contrib/lean_outline_prototype.py` is 100% original — inspect and promote/harden it cleanly.
- Enforce R4 parity on ALL Python scripts you create:
  * ZERO bare `assert` statements (use explicit `if not cond: raise RuntimeError(...)`).
  * Pass all three invocations cleanly: `python3 -I -B <script> --self-test`, `python3 -I -O -B <script> --self-test`, `python3 -I -B -W error <script> --self-test`.
  * ZERO `[REDACTED_SECRET:unix_home_path]` hardcoded paths inside scripts (use `Path.home()` or CLI args).

Deliverables:
1. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/lean_outline.py`** (clean-room Lean 4 symbol outline, declaration reader, bounded slice reader, and compact `lake build` error/warning summarizer):
   - Promote/harden `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/cops_contrib/lean_outline_prototype.py` (keep clean CLI subcommands: `outline`, `read`, `slice`, `lake-summary`, `--self-test`, `--json`).
   - Test on real files: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/PQ07TightMoves.lean` and `Erdos936FromAbc.lean`.
   - Verify 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
2. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/dead_end_ledger.py`** (Cogentic-inspired lightweight JSONL dead-end & verified-fragment ledger):
   - Default store: `cartography/dead_end_ledger.jsonl` (relative to repo/expedition root or `--db`).
   - Subcommands: `add` (id, kind=`dead_end|verified_fragment`, domain, bare_operator, direction, obstruction_or_statement, witness_ref, verdict), `query` (keyword/domain/kind filter, compact <=20L output), `check` (dedup/collision warning before launching an attempt), `stats`, `--self-test` (runs in tempdir, leaves real ledger untouched!).
   - Seed `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/dead_end_ledger.jsonl` with 4 verified entries from our current wave:
     (1) `DE-001` (`dead_end`, number_theory): Naive single-exponential ABC via `WittVanishing` parameter tweaks alone — obstructed by `m=2^l` multiplicative Witt depth + linear slope decay `j/r ~ 1/l`; Astra sharpened to `⌊23n/2⌋+84` (`Astra.Rational`).
     (2) `DE-002` (`dead_end`, number_theory): Erdős #977 non-factorial variants (`main`, `schinzel`, `stewart`, `lai`) via ABC — obstructed because `rad(2^n-1)` can be `~2^n` (radical-sufficient).
     (3) `DE-003` (`dead_end`, ml_interp): Direction-2 CPU 3-seed `Qwen2.5-0.5B` GSM8K LoRA rank-allocation transfer from `Inkling-2-Mini` Diff-Blueprint — `NULL_NO_DIFFERENCE` vs Uniform (`0.6437` vs `0.6431`, `p=0.7877`), while Inverted degrades (`-0.0016`, `p=0.02995`), `Moissanite-Labs/transverse-interp#33`.
     (4) `VF-001` (`verified_fragment`, algebra_tensors): Constructive `[propext, Quot.sound]` `StrassenPositivstellensatz.TensorProfile.finite_power_tight_moves` (`PQ07TightMoves.lean`) + `New.Seed.Tensor.{tight_catalytic_iff, catalytic_square_obstruction}` (`SeedCatalytic.lean`).
   - Verify 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. **`Cranot/roam-code` (Apache-2.0) local feasibility check** (read-only — do NOT install globally or touch system Python!): check `which uv uvx pipx roam` and verify if `uvx` / isolated venv can install `roam-code` cleanly, and record exact 1-command activation snippet.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/TOOLS_INTEGRATION_SUMMARY.md` (STRICTLY `<=28` lines) with exact test commands, 3x R4 parity results, SHA-256 checksums, and `roam-code` activation status.
