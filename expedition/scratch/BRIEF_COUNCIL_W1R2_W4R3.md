# Worker Brief: `council-w1r2-w4r3` (Blinded 2-Arch H4 Sign-Off: `W1` R2 `119/119 []` + `W4` R3)

**Mission:** Run a focused, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture sign-off (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) verifying full closure of `SPRINT-P1-1` (`W1`) and `W4R2-P1-1` (`W4`) from `#6997` -> `#7035` (`$HOME/Projects/expedition/scratch/W1_W4_P1_CLOSURE_RECEIPT.md`):
1. **`W1` R2 (`studies/astra-ws-sprint/w1_ws_compiler/`):** Verify `13` newly proved unconditional Pure-`Init` theorems (`csrFromRules_wellFormed`, `csrUpdate_wellFormed`, `csrRow_update_eq`, `csrLookup_update_eq`, etc.) in `WSCompilerCert.lean` (`119/119 []`, isolated `lake build RC=0 0w`, live `VerifyAxioms`, `$HOME/.local/bin/leanchecker --fresh RC=0`) + synced `ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md`.
2. **`W4` R3 (`studies/astra-ws-wave2/w4_cwc_siliquant/`):** Verify `W4R2-P1-1` closed cleanly (`min d_E^2=8`, `{8,10,12,14,16,24}`, matching `CWCSiliQuantCert.lean` & `STAGE1_VERDICT.json`) and zero regressions.

**Read Profile First (Bounded `<=120L`):** `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
**Guardrails:** 0 Claude (`H4`), 0 vendor/model/tier/CLI names in external prompts, 1 RO snapshot at `$HOME/.cache/aletheia-snaps/w1r2_w4r3_audit/` deleted post-verdict (`SNAP_GONE=1`), 0 unbounded `grep -R`, `3x -I` bit-exact, `audit-check PASS`, `PYCACHE=0`, `0 .lake/`.
**Outputs:** `$HOME/Projects/expedition/verification/reports/AUDIT_W1R2_W4R3_DEC06.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_W1R2_W4R3_CRITIQUES.md`, append `AUDIT_LOG.md`.
**Final Turn (`SOP-17`):** ONE `<=8L / <=1,500 B` `[done]` post with `W1` R2 & `W4` R3 verdicts (`P0|P1|P2`), Lean (`119/119 []` + `162/162 []`), `3x -I`, `audit-check`, `SNAP_GONE=1`, report SHA-256, then `swarm_wait`.
