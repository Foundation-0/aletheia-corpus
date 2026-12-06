# Blinded 2-Arch H4 Audit: `EXP-BRAID-SW-PLATO-V1` (Strikes U-1 Safety-Wire Cone Obstruction × PC-WSC Dual-Gram & U-2 Leak-Corrected Plato's Key × Had163/G_dual)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT H4 (0 CLAUDE):** This study evaluates LLM quantization, `Had163`, `PC-WSC` Dual-Gram, and `SmolLM2-360M`. ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage snapshot in `$HOME/.cache/aletheia-snaps/sw_plato_audit/`, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Target (`$HOME/Projects/expedition/studies/braid-sw-plato/`)
- Receipt: `$HOME/Projects/expedition/scratch/BRAID_SW_PLATO_RECEIPT.md` (`sha256:5f12c25a38af2ebd37a153b66e6e94cc704e997d4169ea1b5ae32672ee313370`).
- Audit adversarially for:
  1. **Zero Eval Peeking & True A-Priori Certs (`U-1`):** Confirm all `24/24` exact-$\mathbb{Q}$ `cal`-only cone certificates use ZERO `X_eval` data, match `SafetyWireConeCert.lean` (`155/155 []`), and genuinely bound the 8-dir perturbation cone vs matched-null `B4_rand` and `B1` Safety-Wire bypass.
  2. **Honest Leak-Audit & Matched Nulls (`U-2`):** Confirm strict train/cal/test isolation in the leak-free Plato's Key split (`R^2=+0.3891`, `cos_c=+0.6599` vs shuffled `-0.3775/+0.0044`, `26x` leak inflation quantification), `Had163` Procrustes invariance (`5.55e-17`) & kurtosis `-94.31%` / top-3 `-82.31%` reduction, and `C3_had163_3b` / `C4_gdual_2b` claims vs RTN & random rotation.
  3. **Exact-$\mathbb{Q}$ AST & JSON Strictness:** Check AST auditor (no `json.loads` float/NaN or `str.format` escapes!), strict JSON parsing (`allow_nan=False`, `payload_sha256`, zero silent `.get()` fallbacks), and R5 negative controls (`0` bare `assert`s).
  4. **Pure-`Init` Lean `4.36.0` (`SafetyWireConeCert.lean`, `155/155 []`):** Verify non-vacuity of BOTH the Sparse-Mask Cone-Bypass Obstruction and the Dual-Gram Spectral Cone Certificate, `0` Mathlib, `packages = []`, CLEAN_ROOM hygiene (no `lic:null` code copied).

## Host Independent Verification Checks
- Re-run `lake build` (`0w`), live `VerifyAxioms.lean` (`155/155 []`), and `$HOME/.local/bin/leanchecker --fresh` (`2/2 RC=0`); remove `.lake/` post-check (`0 .lake/`).
- Re-run `3x` `python3 -I -B` bit-exactness on exact-$\mathbb{Q}$ oracle, synthetic runner, `--check` verifier, and unit/R5 tests (`0` bare `assert`s; no need to re-run `SmolLM2-360M` unless a discrepancy is found; if re-running live model, wrap in `host_resource_guard.py --exec --min-mem-gib 4`).
- Verify `sha256sum -c SHA256SUMS` (`14/14 OK`), `PYCACHE=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS` on study, report, critiques, and `AUDIT_LOG.md` tail.

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_BRAID_SW_PLATO_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SW_PLATO_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `BLINDED_PASS (0|0)` or `FIX_REQUIRED`, Lean thm count, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
