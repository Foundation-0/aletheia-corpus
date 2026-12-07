# Worker Brief: `council-pcwsc-final` (Blinded 2-Arch H4 Final Sign-Off: `EXP-PC-WSC-V1.1` R3 + `EXP-PC-WSC-SEQ` R4)

**Mission:** Run a focused, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture final sign-off (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) confirming full, regression-free closure of the final surgical P1s across BOTH `PC-WSC` studies:
1. **`studies/pc-wsc-v1/` (`EXP-PC-WSC-V1 / V1.1` R3, `#7048` -> `#7055`):**
   - `P1-1`: `diagnostic_rho_star_recommendation` vs `executed_dense_mode=full_quant_feistel`, actuated `5`-pt `rho*` sweep (`3/5` `prune_plus_hi` `29/16<=9/4 bpw` + `2/5` `full_quant_feistel`, `5/5` win `X_test`), `R5-M25` mismatch mutant.
   - `P1-2`: `PREREG_AMENDMENT_V1_1.md:27-31`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` provenance tags distinguishing R1 (`N_CAL=192`) vs R2 (`N_CAL=512`).
   - Verify `275/275 []` Lean SHAs unchanged (`d3f27688`, `adc1d28a`, `4/4` `leanchecker --fresh RC=0`), C11 `-O2` + ASan/UBSan `RC=0`, `3x -I` bit-exact (`9/9x3 UT`, `25/25x3 R5`).
2. **`studies/pc-wsc-seq/` (`EXP-PC-WSC-SEQ` R4, `#7045` -> `#7053`):**
   - `P1-1`: `audit_pure_q_ast` `Q_RESTRICTED_MODULE_ROOTS` + `Q_ORACLE_PURE_Q_EXPORTS`, nested `ast.Attribute` bans, `*args`/`**kwargs` `AST_CALL_UNPACK` ban, `subprocess.run`/`json.loads` locks, `Path.stat` ban, `test_r5_m21` (`38` bypass mutants), receipt:68 fix.
   - Verify `266/266 []` Lean SHAs unchanged (`27e84e0cf0b9`, `01ae56256e5a`, `3/3` `leanchecker --fresh RC=0`), `3x -I` bit-exact (`28/28x3 = 84/84` UT+R5).

**Read Profile First (Bounded `<=120L`):** `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
**Guardrails:** 0 Claude (`H4`), 0 vendor/model/tier/CLI names in external prompts, 1 RO snapshot at `$HOME/.cache/aletheia-snaps/pcwsc_final_audit/` deleted post-verdict (`SNAP_GONE=1`), 0 unbounded `grep -R`, `audit-check PASS` (both studies, report, critiques, log tail; `PYCACHE=0`, `0 .lake/`, `ELF=0`).
**Outputs:** `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_FINAL_DEC06.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_FINAL_CRITIQUES.md`, append `AUDIT_LOG.md`.
**Final Turn (`SOP-17`):** ONE `<=8L / <=1,500 B` `[done]` post with separate R3 (`pc-wsc-v1`) & R4 (`pc-wsc-seq`) verdicts (`P0|P1|P2` per reviewer), Lean (`541/541 []` parity), C11, `3x -I`, `audit-check`, `SNAP_GONE=1`, report SHA-256, and paths, then `swarm_wait`.
