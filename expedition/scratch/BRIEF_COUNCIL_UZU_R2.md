# Brief: Blinded 2-Arch H4 R2 Re-Audit — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`council-uzu-r2`)

## Mission
Run a fast, independent **2-architecture blinded external-CLI R2 verification audit** (`SOP-11`, strict **H4 0-Claude**, `$0.00` GPU spend, `<350 MiB` RAM) of `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` following `uzu-braid-r2-fix` (`UZU_BRAID_R2_FIX_RECEIPT.md`, `0ae30b21`), verifying closure of all `3/3` P1s from `AUDIT_UZU_FEISTEL_BRAID_DEC05.md` (`54e00621`) and checking for any regressions!

## Protocol (SOP-11, SOP-20, Strict H4 0-Claude)
1. **Clean Read-Only Snapshot (`$HOME/.cache/aletheia-snaps/uzu_braid_r2_audit/`):**
   - Copy ONLY source/verdict/report files (ZERO `.lake`, ZERO `.pyc`, ZERO ELF binaries, ZERO host paths!) and `chmod -R a-w`.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external reviewer prompts!
2. **2-Architecture Independent External-CLI Panel via `scripts/ext_worker_run.py`:**
   - Reviewer 1: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Reviewer 2: **`hermes`** (`deepseek-v4.1-flash-1017`, skip `opencode-go` due to monthly 429)
   - Ask each reviewer to adversarially audit the R2 snapshot for any remaining P0/P1 defects across:
     - `D1_no_diag` zero-extra-bit parity (`effective_bpw 2.6875/3.65625/4.625 == B == D0`), `D1_diag` explicit metadata accounting, `X_cal`/`X_test` separation, Gaussian null disclosure
     - `--render-report` + `--check` exact `STAGE1_REPORT.md` <-> `STAGE1_VERDICT.json` <-> results parity and `SOP-22b` sparsity statements
     - Fail-closed `47/47` `VerifyAxioms` theorem coverage + `#print axioms` firewall + `BF16BitPack.lean` soundness
     - C11 `-pedantic-errors` ASan/UBSan safety & R5 adversarial controls.
3. **Independent Local Verification:**
   - Re-run `lake build` (`0`w) + `leanchecker --fresh BF16BitPack RC=0` + `VerifyAxioms RC=0` + coverage gate (remove `.lake/` after if clean or leave exact repo hygiene per study).
   - Re-run `3x python3 -I -B`, `-I -O -B`, `-I -B -W error`, `--check`, C11 ASan/UBSan + `-O2` in `/tmp` (delete temp ELF!), `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. **Teardown & Report:**
   - Delete `$HOME/.cache/aletheia-snaps/uzu_braid_r2_audit/` (`SNAP_GONE=1`, `PYCACHE=0`).
   - Write report: `$HOME/Projects/expedition/verification/reports/AUDIT_UZU_FEISTEL_BRAID_R2_DEC05.md`
   - Write raw critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_UZU_BRAID_R2_CRITIQUES.md`
   - Tail-append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `BLINDED_PASS` or `HOLD`, P0/P1/P2 counts, reviewer statuses, host gate confirm, report path + `sha256`, `SNAP_GONE=1`) + `swarm_wait(since=<head>, mentions_only=True)`.
