# Brief: Blinded 2-Arch H4 Audit — `astra-lean-sprint` (`703/703 []` Pure-`Init` Lean `4.36.0`) (`council-astra-lean`)

## Mission
Run an independent **2-architecture blinded external-CLI audit** (`SOP-11`, strict **H4 0-Claude**, `$0.00` GPU spend, `<400 MiB` RAM) of `$HOME/Projects/expedition/studies/astra_lean_sprint_dec05/` (`ProbFormerShift.lean` `259/259 []`, `OpenMathLifts.lean` `277/277 []`, `WeightSpaceHolonomy.lean` `167/167 []`, `VerifyAxioms.lean`, `check_sprint_strict.py`, `LOCKED_SIGNATURES.json`, receipt `ASTRA_LEAN_SPRINT_RECEIPT.md` `2393fe25`) to certify **`BLINDED_PASS (0 P0 | 0 P1)`** for `SOP-14` promotion into `Foundation-0/aletheia-frontier-specs`!

## Protocol (SOP-11, SOP-20, Strict H4 0-Claude)
1. **Clean Read-Only Snapshot (`$HOME/.cache/aletheia-snaps/astra_lean_audit/`):**
   - Copy ONLY source/manifest/script files (`.lean`, `.py`, `.json`, `lakefile.toml`, `lean-toolchain`, `SHA256SUMS` — ZERO `.lake/`, ZERO `.pyc`, ZERO host paths!) and `chmod -R a-w`.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external reviewer prompts!
2. **2-Architecture Independent External-CLI Panel via `scripts/ext_worker_run.py`:**
   - Reviewer 1: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Reviewer 2: **`hermes`** (`deepseek-v4.1-flash-1017`, skip `opencode-go` due to monthly 429)
   - Ask each reviewer to adversarially audit ONLY real P0/P1/P2 defects across:
     - **Statement fidelity & anti-vacuity (`78` locked theorems):** Check whether `ProbFormerShift.lean` (`Eq.(33)` logit-scale & value-shift obstruction + centered/factorized invariance), `OpenMathLifts.lean` (FSTW `1606.05050`, Friesen `1208.2920` `forall m>=1`, Zabolotskii `A061313` `SL_2(Z)`, Sloan `TR05-023`), and `WeightSpaceHolonomy.lean` (depth-`L` affine intertwiners, orthogonal LoRA compiler, quantized commutation `TE=E'S` + Frobenius bound, 4-bit `[-8,7]` holonomy) have ANY vacuous hypotheses, degenerate edge cases, unstated side conditions, or misstated mathematical definitions.
     - **Axiom & Kernel Soundness:** Verify `VerifyAxioms.lean` + `check_sprint_strict.py` enforce literal `[]` axioms across ALL `703/703` theorems (no omitted theorems, no `local macro`, no `native_decide`, no `sorryAx`, no `Classical.choice`, no custom axioms, no `unsafe`/`implemented_by`).
     - **Clean-Room & License Integrity:** Verify 0 copied third-party code or host path leaks.
3. **Independent Local Verification:**
   - Build & run live `lake build` (`0` warnings) + **`leanchecker --fresh`** on all `4/4` modules (`ProbFormerShift`, `OpenMathLifts`, `WeightSpaceHolonomy`, `VerifyAxioms`).
   - Run `3x python3 -I -B check_sprint_strict.py` (plus `-I -O -B` and `-I -B -W error`, `0` bare `assert`s, `0 B` stderr, `SHA256SUMS` `9/9 OK`).
   - Run `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. **Teardown & Report:**
   - Delete `$HOME/.cache/aletheia-snaps/astra_lean_audit/` cleanly (`SNAP_GONE=1`, `PYCACHE=0`, leave `.lake/` absent if originally absent).
   - Write report: `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_LEAN_SPRINT_DEC05.md`
   - Write raw critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_ASTRA_LEAN_CRITIQUES.md`
   - Tail-append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `BLINDED_PASS` or `HOLD`, P0/P1/P2 counts, reviewer statuses, `703/703 []` + `4/4` `leanchecker --fresh RC=0` + `3x -I` confirm, report path + `sha256`, `SNAP_GONE=1`) + `swarm_wait(since=<head>, mentions_only=True)`.
