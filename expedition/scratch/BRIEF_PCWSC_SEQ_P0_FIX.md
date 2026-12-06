# Worker Brief: `pcwsc-seq-p0-fix` (Close `P0-1` A-Priori Cert & All 5 P1s in `studies/pc-wsc-seq/`)

**Mission:** Fix EVERY confirmed `P0` and `P1` from `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_SEQ_DEC05.md` (`#7021`) inside `$HOME/Projects/expedition/studies/pc-wsc-seq/` with zero circularity and full `leanchecker --fresh RC=0` verification!

**Read First (Bounded `<=120L` slices):**
- `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_SEQ_DEC05.md` (exact P0/P1 specs)
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/verifier.md`

## Required Closures (ALL Mandatory)
1. **CLOSE `P0-1` (ZERO Eval Back-Fitting in Certificate!):**
   - Currently `KG-CERT` / `smollm2_seq_depth_cert` back-fit `eps_l` from the evaluation `rms_drift_curve` (`max(d - 1.05*prev, 0) + 0.0005`), allowing catastrophic arms (`S1` 841,559 PPL and `S3_overfit` 8,449 PPL!) to pass!
   - **TRUE A-PRIORI FIX:**
     - Compute per-layer `eps_l` and `Lambda_l` STRICTLY **a priori** from the compiled layer weights and **calibration-set (`cal`)** activations/spectral norms ONLY (ZERO access to `eval` / held-out hidden states!).
     - Specifically: `eps_l` = exact a-priori layer quantization + edit residual bound on `cal` (`|| (W_compiled^(l) - W_base^(l)) X_cal^(l) ||_RMS` or exact operator norm `||W_compiled^(l) - W_base^(l)||_2 * ||X_cal^(l)||_RMS`), and `Lambda_l` = a-priori layer Lipschitz constant derived from layer weight spectral norms / RMSNorm gains on `cal`!
     - Re-run `pcwsc_seq_real.py` (wrapped cleanly with `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`!) to measure BOTH:
       - Whether the **held-out eval drift curve** stays under the a-priori Lean bound `B_cert` (and report HONESTLY if `S3` or any layer exceeds `B_cert` on OOD due to `OVERFIT_OBSTRUCTION` — THAT IS REAL SCIENCE, never fudge `B_cert`!), AND
       - Add an explicit **R5 negative certificate control** proving that catastrophic arms (`S1`, `S3_overfit`) **DO NOT pass** a fixed tight budget / a-priori certificate gate (`B_cert(S1) >> budget` or `eval_drift(S1) > budget`), eliminating the tautology completely!
     - Re-emit `artifacts/smollm2_seq_depth_cert.lean` strictly from the a-priori telemetry and verify via isolated `lake build` + live `#print axioms` (`literal []`) + `$HOME/.local/bin/leanchecker --fresh RC=0`!

2. **CLOSE ALL 5 P1s:**
   - **P1-1:** Strict finite JSON parser (`parse_constant` raising on `NaN`/`Infinity`/`-Infinity`, `_parse_float_finite` rejecting overflow `1e999` / underflow / `-0.0` via `math.copysign`, `object_pairs_hook` rejecting duplicate keys, `allow_nan=False`).
   - **P1-2:** Include `pcwsc_seq_cert_emitter.py` in full AST/hygiene verification & remove `shutil` import (use safe stdlib or strict isolated path checks).
   - **P1-3:** Ban `ast.Pow` negative/non-int exponent float bypass (`2**-1`) in exact-$\mathbb{Q}$ oracle AST checker (plus full `ast.walk`, `AST_DUP_DEF`, `q_allowed_attr_calls` = `math.{gcd,isqrt,lcm,comb,factorial}` only!).
   - **P1-4:** Implement nested-comment & string-aware Lean lexer (`cleaned_src`) so `s!"{sorry}"` and `partial` cannot bypass the Lean scanner!
   - **P1-5:** Replace count-only `>= 100` static Lean check with exact required theorem-name + signature checklist AND default live `#print axioms` + `leanchecker --fresh` mode (`--static-lean` never claims `PASS`).

## Verification & Hygiene Gates
- **NEVER run unbounded `grep -R`**.
- Re-verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, bit-exact JSON, `--check` PASS, full UT + R5 mutants incl. new P0-1/P1-1..5 regression mutants!).
- Re-verify isolated `lake build` (`0` warnings) + live `#print axioms` (`literal []`) + `$HOME/.local/bin/leanchecker --fresh RC=0` on BOTH `PCWSCSeqDepthCert.lean` and re-emitted `SmolLM2SeqDepthCert.lean` (`0 .lake/` left behind!).
- Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/studies/pc-wsc-seq" --safety-scan --include-host-hygiene` (`PASS`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`).
- Sync `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `$HOME/Projects/expedition/scratch/PCWSC_SEQ_DEPTH_RECEIPT.md` verbatim.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, exact P0-1 a-priori cert results (`S2` vs `S3` vs `S1`/`S3_overfit` pass/fail + honest slack!), closure of all 5 P1s, Lean `leanchecker --fresh RC=0` count, `3x -I` + `audit-check`, updated SHA-256s, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
