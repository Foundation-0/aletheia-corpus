# Worker Brief: `council-pcwsc-v1` (Blinded 2-Arch H4 Audit of `EXP-PC-WSC-V1` Tier 0-2a BEFORE Cloud GPU Spend & Repo Push)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture external audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go` due to monthly `429`) of **`$HOME/Projects/expedition/studies/pc-wsc-v1/`** (`#7017`, receipt `$HOME/Projects/expedition/scratch/PCWSC_V1_ENGINE_RECEIPT.md`):
- `PCWSCCompositionCert.lean` (`217/217 []`) + real `SmolLM2-360M` emitted certificate (`25/25 []`, `16` real layers) = `242/242 []` Pure-`Init` Lean `4.36.0` theorems.
- Tier 1 (12-seed 9-arm factorial) + Tier 2a (`SmolLM2-360M` real weights, `A0..A8`, `DI-1`/`DI-2` checks) + C11 `-O2` ASan/UBSan kernel + `16/16` R5 controls + preregistration parity (`PREREG_PCWSC_V1.md` / `prereg_pcwsc_v1.json`).

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`

## Hard Guardrails (`SOP-11`, `SOP-20`)
- **STRICT H4 (0 Claude):** Use ONLY `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) and `hermes` (`deepseek/deepseek-v4.1-flash-1017`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside external reviewer prompts!
- **Isolated RO Snapshot:** Stage ONE RO snapshot at `$HOME/.cache/aletheia-snaps/pcwsc_v1_audit/` (`chmod -R a-w` before reviewers; `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **NEVER run unbounded `grep -R`**.
- **Specific Adversarial Checks for Reviewers & Host:**
  1. Verify ZERO metadata bit smuggling (`effective_bpw` exact accounting across `A0..A8`, `KG-1`).
  2. Verify ZERO train/cal/eval data leakage in Tier 1 & Tier 2a (`SmolLM2-360M` calibration vs held-out evaluation prompts strictly disjoint!).
  3. Verify `B_cert` in `smollm2_360m_cert.lean` is non-vacuous, actually derived from the real layer telemetry, and strictly matches the Lean axioms (`242/242 []`, `0` sorry/admit, `0` tautologies).
  4. Verify R5 mutants (`16/16`) have zero `f(x)==f(x)` tautologies and genuinely trip every kill gate (`KG-1..KG-6`).
  5. Verify honest Law-4 scope disclosure (including 3-bit `A5` random-rotation non-significance `p=0.454/0.067` and Tier-2a `A5` PPL `79.09` vs `A8` `79.53`!).

## Host Independent Verification
1. Isolated `lake build` (`RC=0`, `0` warnings) + live `#print axioms` (`242/242 []`) + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on BOTH `PCWSCCompositionCert.lean` and the standalone `SmolLM2-360M` cert (leave `0 .lake/`!).
2. Compile & run C11 kernel with `-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` AND ASan/UBSan `-fsanitize=address,undefined -fno-sanitize-recover=all` (`stderr == ""`, delete ELF binaries after test!).
3. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `--check`, unit tests, and R5 suite (`0 B` stderr, bit-exact JSON, `0` bare `assert`s; no need to re-run heavy PyTorch unless `--check` does fast verification — check `host_resource_guard.py` if PyTorch is invoked!).
4. Run `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on `studies/pc-wsc-v1`, report, and critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `SNAP_GONE=1`).
5. Outputs:
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_DEC05.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V1_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, overall verdict (`BLINDED_PASS` / `HOLD` + `P0|P1|P2` per reviewer), Lean (`242/242 []` + `leanchecker --fresh RC=0`) + C11 ASan/UBSan + `3x -I` + `audit-check` + `SNAP_GONE=1`, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
