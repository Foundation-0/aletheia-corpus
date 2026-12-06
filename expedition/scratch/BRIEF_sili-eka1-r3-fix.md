# Brief: sili-eka1-r3-fix

Role: Surgical R3 fix engineer closing the single remaining P1 + 5 P2s from `AUDIT_SILI_EKA1_R2_DEC05.md` on `Moissanite-Labs/sili-vertical` local branch `feat/eka1-a3-mla @ c680bacc` (`$0.00`, local commit ONLY — DO NOT push yet!).

## Context
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_EKA1_R2_DEC05.md` (`sha256:de4bab96...`) for exact line numbers & reproduction details.

## Exact Fixes Required
1. **P1-1 (CRITICAL):** Fix `write_slqw5_eka1` (`eka1_adapter.py:2391-2399`) so it checks the actual router role names (`"LATENT_MOE_ROUTER_*"`, matching `:1240,:1256`) rather than dead `"router_bias"`/`"router_weight"` strings, preserving exact F32 dtype (never mislabeling F32 as BF16), firing the bias guard honestly, and replacing the vacuous `nc_24` test with a real non-vacuous negative control + positive F32 preservation assertion!
2. **P2-1..5:** Close all 5 P2 items cleanly:
   - `P2-1`: 4D MXFP4 `*_blocks` `upstream_dtype` handling
   - `P2-2`: `write_slqw5_archive_py` `codec_histogram` exactness
   - `P2-3`: `Slqw5ArchiveLoader` `v5_ext` check
   - `P2-4`: `rope_scaling` validation
   - `P2-5`: standalone `sku_id`/`arch=None` guard
3. **Full Verification (`0` regressions):**
   - Lean `4.36.0`: `lake build -j2` (`0`w), `18/18 []`, `leanchecker --fresh RC=0`, then clean `.lake` (`DOT_LAKE=0`).
   - C11/CUDA `sm_86`: `make test-cpu` (`ASan+UBSan PASS`, `0 B` stderr), `make lib (-O3 -Werror)`, `sass-audit` `26/26 <=48 regs / LDL=0 / STL=0`, clean compiled binaries (`ELF=0`).
   - Python `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr): full `eka1` + `sili_vertical` + E2E packer suite, proving `nc_24` genuinely catches bad router dtype/bias!
   - `aletheia audit-check --safety-scan --include-host-hygiene` PASS on all touched files (`0` leaks/paths/internal IDs/bare asserts, `dirty=0`, `PYCACHE=0`, `WEIGHTS=0`, `ELF=0`, `DOT_LAKE=0`).
4. Commit cleanly on `feat/eka1-a3-mla` (`main @ 6cc10d20` untouched!) and save receipt to `$HOME/Projects/expedition/scratch/SILI_EKA1_R3_CLOSURE_RECEIPT.md`.

## Constraints
- Local commit ONLY — DO NOT `git push` or touch `main`.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with new commit SHA, test/Lean/SASS verdicts, receipt path + SHA-256) + `swarm_wait`.
