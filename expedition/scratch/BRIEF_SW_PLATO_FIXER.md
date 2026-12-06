# Surgical Fix: `EXP-BRAID-SW-PLATO-V1 -> V1.1` (`P0-1` + `P1-1..P1-3`)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_BRAID_SW_PLATO_DEC06.md` (`sha256:ea74979b6da17c176576e31b2e5d98477ffdd1b980d648fdc1c8a4c7f83f7cbe`) and `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SW_PLATO_CRITIQUES.md` (`sha256:44f151c86901894b33a9a638c9fced82a47995cf87a9d5fa8f3c2dd53a18c70b`).
- **HOST GUARD (`K-06`):** Wrap ANY `SmolLM2-360M` PyTorch run via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300 -- env CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...`.
- **PRESERVE CLEAN LEAN:** `SafetyWireConeCert.lean` (`cf86c49d`, `155/155 []`) is already clean — preserve or extend cleanly while maintaining `100%` literal `[]` axioms and `leanchecker --fresh RC=0`.

## Exact Fixes Required (`$HOME/Projects/expedition/studies/braid-sw-plato/`)
1. **Close `P0-1` (Honest Preregistration Discipline — Zero Metric Swapping!):**
   - DO NOT modify the locked V1 preregistration (`PREREG_BRAID_SW_PLATO.md` / `prereg_braid_sw_plato.json` stay bit-for-bit untouched!).
   - In the verifier, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md`, report **`H-U2_V1_RAW_COS`** honestly under the locked V1 threshold (`+0.1440 < +0.15 -> FALSIFIED_BORDERLINE_ON_RAW_COS`), explaining the anisotropy/mean-offset effect cleanly!
   - Append a formal timestamped **Preregistration Amendment `V1.1`** (`PREREG_AMENDMENT_V1_1.md` + SHA-256 logged in `AUDIT_LOG.md`) evaluating `cos_centered` (`+0.6555`, `R^2 +0.7666` vs shuffled `-0.3775 / +0.0044`) as **`H-U2_V1_1_CENTERED_AND_R2 = SURVIVES_AFTER_AMENDMENT`** — reporting BOTH V1 (strict locked) and V1.1 (amended) verdicts side by side with zero hidden metric swaps!
2. **Close `P1-1` (True Drift-Binding Cone Certificate & Unbiased CV):**
   - Fix `runner` (`:1002-1032, 1131-1145`) and `verify` (`:608-646`) per `AUDIT_BRAID_SW_PLATO_DEC06.md`:
     - Bind the `cal`-only spectral cone certificate directly to **actual worst-case 8-dir cone drift** (`actual_cone_drift <= apriori_cal_drift_bound` AND `<= deploy_drift_budget`), NOT just `Q_dual`!
     - Ensure `B0` (unprotected) and `B1` (Safety-Wire bypass) **FAIL** the deployment cone-drift certificate (`0/4` or strict fail), while `B3` (`PC-WSC` Dual-Gram) **PASSES** with tight, non-trivial slack (`0` `X_eval` peeking!).
     - Fix the CV projection leak (`dW_tr` projected out of `V_b3_tr`) cleanly so out-of-sample generalization is 100% leak-free.
3. **Close `P1-2` (Harden `audit_pure_q_ast`):**
   - Port the `BLINDED_PASS (0|0)` strict exact-$\mathbb{Q}$ AST allowlist from `$HOME/Projects/expedition/studies/pc-wsc-seq/pcwsc_seq_verify.py` (`d61c7861`) / `$HOME/Projects/expedition/studies/pc-wsc-v1/pcwsc_verify.py` (`04b86657`), blocking ALL 7 flagged float/NaN/alias/import/JSON/format bypasses + add R5 negative-control mutants in `test_braid_sw_plato.py`.
4. **Close `P1-3` (Harden Lean Static Scanner + Live Default):**
   - Implement a proper nested-comment & string/char-literal-aware Lean lexer (`cleaned_src`) rejecting `sorry`, `sorryAx`, `axiom`, `native_decide`, `omega` (if banned), etc., without quote/comment bypasses (`--live-lean` default; `--static-lean` never claims `PASS`), plus add all 6 Lean static bypass R5 mutants in `test_braid_sw_plato.py`.
5. **Low-risk P2 cleanup:** Clean up surgical P2s from `AUDIT_BRAID_SW_PLATO_DEC06.md` without introducing regressions.

## Verification Gates
- `lake build 0w`, live `VerifyAxioms.lean` (`100% []`), `2/2` `$HOME/.local/bin/leanchecker --fresh RC=0`, `0 .lake/`.
- `3x` `python3 -I -B` bit-exactness on exact-$\mathbb{Q}$ oracle, synthetic runner, `--check` verifier, and full unit/R5 test suite (`0` bare `assert`s).
- Regenerate `SHA256SUMS` (`sha256sum -c` OK), `PYCACHE=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS`.
- Update `$HOME/Projects/expedition/scratch/BRAID_SW_PLATO_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, honest V1 + V1.1 verdicts, receipt path + SHA-256) AND `swarm_wait` in the same response.
