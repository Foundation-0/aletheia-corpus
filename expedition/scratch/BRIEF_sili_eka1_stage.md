# Brief: Stage Audited `soketlabs/EKA-1` (`A3-MLA + LatentMoE`) Adapter into Local Branch `feat/eka1-a3-mla` of `Moissanite-Labs/sili-vertical` (`$0`, Local Only)

## Objective
Integrate our already **Blinded-R2-Certified (`PASS`, `0 P0 | 0 P1`)** isolated `soketlabs/EKA-1` (`Apache-2.0`, 26.3B) adapter from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/eka1_adapter/` (`AUDIT_EKA1_ADAPTER_R2_DEC05.md @ acf8ce87`, `5e037f58`) onto a **local feature branch `feat/eka1-a3-mla`** off `main @ 6cc10d20` in `Moissanite-Labs/sili-vertical` (DO NOT push to GitHub yet — stage & verify locally for blinded audit first!).

## Exact Integration Scope
1. Locate local `sili-vertical` clone (confirm `main` is at `6cc10d20` and `dirty=0`, create fresh branch `git checkout -b feat/eka1-a3-mla`).
2. Perform the atomic `sili_vertical.h` enum/bitmask bump (`9 -> 10` families, `0x1F -> 0x3F` / `family_id=10`, matching `AUDIT_EKA1_ADAPTER_R2_DEC05.md`), wire the `EKA-1` `A3-MLA + LatentMoE` adapter (`9,910/9,910` tensors, `global_head_dim=320`, `attn_mask=0x25/37`, `rotary_interleaved`, `v5_ext`, BF16 router receipt, NVFP4 64K-ctx `+124.7 MiB` vs BF16 KV `-47.8 MiB` sharpness wall), and update the Lean `4.36.0` spec (`sili-vertical` Lean proofs) if the family count / bitmask appears in Lean theorems so **EVERY Lean theorem stays `100% []` and `leanchecker --fresh RC=0`**!
3. Run ALL `sili-vertical` verification gates (`$0`, `ELF=0`, `PYCACHE=0`, `WEIGHTS=0`, `DOT_LAKE=0`):
   - Lean `4.36.0`: `3x lake build RC=0` (`0`w), `100% []` zero axioms, `leanchecker --fresh RC=0`.
   - C11: `-O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-sanitize-recover=all` `PASS` (`0` stderr; delete compiled binaries -> `ELF=0`!).
   - PTX/CUDA `sm_86` check (if `nvcc` available and part of repo tests: `<=48` regs, `LDL/STL=0`, delete binaries -> `ELF=0`!).
   - Python: `5x -I -B` + `-O` + `-W error` bit-exact deterministic (`17/17`+ R5 controls PASS!).
   - `apros` (`$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md`) update to `README.md` (`0` internal IDs `Track *`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx` or host paths!).
   - `audit-check --scripts --lean-audit --safety-scan --include-host-hygiene PASS`.
4. Commit cleanly on local branch `feat/eka1-a3-mla` (DO NOT push or touch `main`!), write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SILI_EKA1_STAGE_RECEIPT.md`.
5. In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (branch SHA, Lean `[]` count + `leanchecker RC=0`, C11 `ASan+UBSan`, `5x -I` SHA, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
