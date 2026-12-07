# Mission: `council-gauge-r1` — Blinded External R1 Audit of `EXP-TRANSFORMER-GAUGE-GROUP` (`studies/transformer_gauge_group/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`vibe` (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash, `$0` credits, 0 Claude)** — fallback `opencode-go` (`glm-5.3`) if `vibe` hits a turn/size cap — using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/transformer_gauge_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, & `leanchecker --fresh RC=0` confirming **`126/126` Pure-`Init` Lean 4.36.0 theorems** (`packages=[]`, `3[]+15[p]+108[p,Q]`, `0` `Classical.choice`/sorry/`grind`/`ofReduceBool`).
   - `3x -I -B` bit-identical (`oracle.py` AST-pure 0 float/Div/Pow/numpy, `bench_gauge.py`, `test_gauge.py`, `18/18` R5, `--check` live PASS).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`77/77` `100%` kill rate + check `--guards` if applicable).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/transformer_gauge_group --safety-scan --lean-audit --include-host-hygiene` (exit 0, `13/13` SHAs).
2. **External CLI (`mistral-large-4-0`) Adversarial Critique:**
   - Aggressively hunt for: Lean theorem vacuity or smuggling across the `126` theorems (`GQA GL(d_h)`, RoPE `(C^*)^{d_h/2}` + Sylvester + QK-Norm/`SO(2)`, SwiGLU/SiLU/Pre-LN, `D^*` strict dominance); exact-$\mathbb{Q}$ oracle purity (`42.97x` vs `R_2`); fairness of the `synthetic_proxy` benchmark (`+6.94..+9.09 dB`, `+12.54 dB` logit SNR — verify ZERO runtime op count, exact `2.84e-14` pre-quant functional equivalence, fair `R_2`/`Diag` calibration, honest `synthetic_proxy` labeling, and honest `3/5` QK-Norm NVFP4 tie); R5 falsification controls (0 self-throws); prior-art honesty (`N0`/`N1` vs `QuaRot`/`SpinQuant`/`FlatQuant`/`SmoothQuant`).
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_TRANSFORMER_GAUGE_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
