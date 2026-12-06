# Worker Brief: `council-pcwsc-v1-r2` (Blinded 2-Arch H4 R2 Re-Audit of `EXP-PC-WSC-V1 / V1.1` Dual-Gram `A8_dual`: `P0-1` + `12/12` P1 Closure)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture R2 re-audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) of **`$HOME/Projects/expedition/studies/pc-wsc-v1/`** (`#7041`, receipt `$HOME/Projects/expedition/scratch/PCWSC_V1_ENGINE_RECEIPT.md`), verifying full closure of `P0-1` and all `12/12` P1s from `AUDIT_PCWSC_V1_DEC05.md` (`#7023`):
- Honest V1 verdict (`H1_V1_FALSIFIED_ON_TARGET_GAIN`, V1 lock `62445098` untouched) + V1.1 Amendment (`A8_dual`, Dual-Gram `G_benign + lambda_tgt * G_target`, `0` extra bits).
- `275/275 []` Pure-`Init` Lean `4.36.0` (`233` lib + `42` emitted `SmolLM2-360M` cert, `4/4` `leanchecker --fresh RC=0`, byte parity) + `80/80` (`100%`) true a-priori `cal`-only certs (`0` `X_eval` peeking, slack `<= 2.69x`).
- All `12` P1s closed: `A7=G=I` Identity-EF, `A5` `64b/layer` counted, `2x2 DI-1`, `A6` trade-off, locks `62445098/1a965027`, `N_cal=512=8K` + live `rho*`, `SmolLM2-360M RSS=2396.1 MiB < 2.5 GiB`, `24/24` R5, `80/80` cert + slack checks enforced, honest `STAGE1_PARTIAL_FRAGILE` / `H3 PARTIAL_VS_A7_MEAN_MSE_BOUNDARY` / `KG-4=False`.

**Read Profile First (Bounded `<=120L`):** `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
**Guardrails:** 0 Claude (`H4`), 0 vendor/model/tier/CLI names in external prompts, 1 RO snapshot at `$HOME/.cache/aletheia-snaps/pcwsc_v1_r2_audit/` deleted post-verdict (`SNAP_GONE=1`), 0 unbounded `grep -R`.
**Host Independent Checks:**
1. Isolated `lake build` (`0w`) + live `#print axioms` (`275/275 []`) + `$HOME/.local/bin/leanchecker --fresh RC=0` on BOTH `PCWSCCompositionCert.lean` and emitted `SmolLM2-360M` cert (`0 .lake/` left behind!).
2. C11 `-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` + ASan/UBSan (`RC=0`, `0 B` err, `ELF=0`).
3. `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on verifier `--check`, oracle, UT (`9/9`), and `24/24` R5 -> `0 B` err, bit-exact JSON, `0` bare `assert`s.
4. `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on study, report, critiques (`PASS`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `SNAP_GONE=1`).
**Outputs:** `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V1_R2_DEC06.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V1_R2_CRITIQUES.md`, append `AUDIT_LOG.md`.
**Final Turn (`SOP-17`):** ONE `<=8L / <=1,500 B` `[done]` post with R2 verdict (`P0|P1|P2` per reviewer), Lean (`275/275 []`), C11, `3x -I`, `audit-check`, `SNAP_GONE=1`, report SHA-256, and paths, then `swarm_wait`.
