# Brief: Blinded Multi-Architecture External Audit (`SOP-11` / `SOP-11b`) — Wave A (`wc-opti@3f64fa78` & `wc-spec@502ee6d4`)

## Mission
Run a strict **blinded multi-architecture external audit (`SOP-11`)** of the Wave A `[PRE-AUDIT / TEAM-OPEN]` pushes to `Foundation-0/wc-opti@3f64fa7840f952bc76e24c0481797badb3af58b8` and `Foundation-0/wc-spec@502ee6d485a217c4780b7b500727233e732af4dd` (see `$HOME/Projects/expedition/scratch/WAVE_A_PRIV_SHIP_RECEIPT.md`), upgrading verified deliverables from `[PRE-AUDIT / TEAM-OPEN]` to `[BLINDED PASS]` or reporting exact `P0`/`P1`/`P2` remediation items.

## Hard Guardrails (`SOP-11` + `H4` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **HARD `H4` NO-CLAUDE RULE:** ZERO Claude (`claude`, Anthropic, hosted, or aggregators) — this wave contains RL/post-training (`J_q-CISPO`, `DetReduce-TSD`), quantization (`E₈+H64`, `NVFP4`), and inference kernels (`DetReduce-Core`)!
- **External CLI Routing (flat-rate `$0`, avoid depleted `commandcode`/`opencode-go`, `fail-closed rc=2` `scripts/ext_worker_run.py`):**
  - Use **2+ independent non-Gemini architectures** from:
    1. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..1200s`)
    2. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
    3. `hermes` CLI (`tencent/hy4` / `deepseek-v4.1-flash-1017`) or `grok` CLI (`grok-4.7`) if needed as tie-breaker / 3rd reviewer.
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_a_audit/` containing the exact newly pushed Wave A files from `wc-opti` and `wc-spec` (strip git history & internal metadata; `chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!** (Record auditor provenance ONLY in the final report `verification/reports/AUDIT_WAVE_A_DEC04.md`.)
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, keep `@council-router` context `<300K` (`rg -n` + `<=120L` slices).**

## What the Blinded Auditors Must Check
1. **Formal Lean 4.36.0 Integrity (`QuasimetricHolonomy.lean`, `UniversalJerkConservation.lean`, `Sop12ZeroDrop.lean`, `Law2bTransformRescue.lean`):**
   - Zero `sorry`/`admit`/`axiom`/`native_decide`/`Lean.*`/`unsafe`/`opaque`/vacuous hypotheses/tautological defs; live `#print axioms` literally `[]` (or standard `Init` only where explicitly stated, zero Choice) and `leanchecker --fresh RC=0`.
2. **Exact-Operator & Numerical Integrity (`DetReduce-Core` Fix A, `DetReduce-TSD`, `S5 0.388×` Grand Convergence, `Harmonic Gauge E₈+H64`, `HALO J_q-CISPO + JerkBrake + Plant Ca²⁺`):**
   - Check for data leakage, tautological tests, bare `assert`s (`-O` stripping), `NaN`/`Inf`/`-0.0` hazards, symlink/TOCTOU hazards, hidden floating-point non-determinism, overstated scope claims (`Law 4`), or `license:null` contamination.
3. **Verdict & Hygiene Gate:**
   - Write full blinded multi-architecture report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_DEC04.md` with exact verdicts (`PASS` / `CONDITIONAL_PASS` / `FAIL`), per-auditor findings (`P0`/`P1`/`P2`), SHA-256 of audited commits & files, and clean snapshot cleanup receipt (`$HOME/.cache/aletheia-snaps/wave_a_audit/` removed).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_DEC04.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths).
   - **DO NOT push or modify git repos** (read-only audit; if `P0`/`P1` found, list exact file+line fixes for follow-up).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and exact verdict (`PASS` vs `P0/P1` list), then call `swarm_wait`.
