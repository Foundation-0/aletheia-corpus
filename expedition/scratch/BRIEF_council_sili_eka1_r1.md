# Brief: Blinded Tier-P1 Audit — `Moissanite-Labs/sili-vertical` `feat/eka1-a3-mla @ 98e3db8c` (`EKA-1` Integration Pre-Public-Push Gate)

## Objective
Run an independent, adversarial **Blinded Tier-P1 Multi-Arch Council** on `Moissanite-Labs/sili-vertical` local branch `feat/eka1-a3-mla @ 98e3db8c1d856e369c3d09d044de9f54bf8c86fa` (`scratch/SILI_EKA1_STAGE_RECEIPT.md @ cf8987eb`) BEFORE merging/pushing to live public `Moissanite-Labs/sili-vertical` (`isPrivate: false`; `SOP-11`, `SOP-14`, `SOP-24`, `H4` 0-Claude, `$0`, `0` pushes!).

## Adversarial Audit Scope (Zero Mercy!)
1. **Atomic `v5` ABI & `EKA-1` Wiring:** Verify `sili_vertical.h` `9->10` (`family_id=10`), `0x1F->0x3F` (`MLA 0x25`, `global_head_dim=320`), backwards compatibility across ALL `9` existing families, `9,910/9,910` real upstream & `9,504/9,504` packer parity, and zero regressions on `test_sili_vertical.py`!
2. **Lean `4.36.0` Purity (`18/18 []`):** Verify `Thm 18` (`EKA-1` routing & 64K sharpness wall) is non-vacuous and faithful to the C11/Python implementation, `3x` clean `lake build RC=0` (`0`w), `18/18` literal `[]` axioms, `leanchecker --fresh RC=0`, `0` Mathlib / `0` external deps.
3. **C11 + CUDA `sm_86` Kernel Safety:** Run `make test-cpu` (`ASan+UBSan`, `0 B` stderr), `make lib` (`-O3 -Werror`), and `sass-audit` (`26` kernels `<=48` regs, `0` spill/stack, `LDL=0/STL=0`) in a clean temp copy (leave repo strictly `dirty=0`, `ELF=0`, `DOT_LAKE=0`!).
4. **Public-Repo Hygiene (`SOP-14` / `SOP-24`):** Verify `apros` `README.md`, `0` internal IDs (`Track *`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), `0` host paths (`[REDACTED_SECRET:unix_home_path]`), `0` secrets, `WEIGHTS=0`, `PYCACHE=0`, `audit-check --scripts --lean-audit --safety-scan --include-host-hygiene PASS`.

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/sili_eka1_r1_audit/` of the `feat/eka1-a3-mla` diff + modified files + `SILI_EKA1_STAGE_RECEIPT.md` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Deliverables
- Adjudicate every reviewer finding directly against host code & live tests (targets strictly RO, `0` pushes!).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_SILI_EKA1_INTEGRATION_R1_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_SILI_EKA1_R1_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`CLEAR_FOR_PUBLIC_PUSH` or `HOLD_FOR_FIX`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
