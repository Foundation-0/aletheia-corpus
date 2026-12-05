# Brief: Blinded Tier-P1 R1 Audit — `ahrazzle/soko` `Packed24` + Flow-Cut Lean `4.36.0` & C11 Transfer (`#6792`)

## Objective
Run an independent, adversarial **Blinded Tier-P1 Multi-Arch Council (R1)** on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/` (`Packed24:8c3232fa`, `FlowCut:4aa0c097`, `Verify:b70aea59`, `verify_packed24_ternary.py:fffe6f93`, `packed24_lut.c:268cedb6`, `scratch/SOKO_PACKED24_TRANSFER_RECEIPT.md:4bc85758`) BEFORE promoting any proofs to `Foundation-0/aletheia-frontier-specs`, `ahrazzle/soko`, or `Moissanite-Labs/sili-vertical` (`SOP-11`, `H4` 0-Claude, `$0`).

## Adversarial Audit Scope (Zero Mercy!)
1. **Pure-`Init` Lean `4.36.0` Proof Integrity (`153/153` theorems / `18` headline `T_A1..11`, `T_B1..7`):**
   - Check EVERY theorem statement for vacuity, hidden tautologies, concrete-only `decide` disguises vs genuinely parametric statements, missing hypotheses, or smuggled definitions (`Packed24` `pack5`/`unpack5`, `-20%` `4:5` byte bound, sentinel `243..255` disjointness, 243-LUT GEMV soundness, flow-cut weak/strong duality, `BedrockConserved`, Picard–Queyranne `sink_minimal` cut, Lawler gadget).
   - Verify `lakefile.toml` has `0` external packages, `0` `import Lean*`, `0` `Grind.BVDecide`, `0` `sorry`/`admit`/`unsafe`/`opaque`/`elab`/`syntax`/`run_cmd`/`set_option`.
   - Run **live** `lake build` (`RC=0`, `0` warnings), **live** `#print axioms` (`VerifyAxioms.lean` -> literal `[]` on EVERY theorem!), and **live `leanchecker --fresh` (`RC=0`)** + `aletheia` `--lean-audit`!
2. **Exact-$\mathbb{Q}$ Python Verifier (`verify_packed24_ternary.py`):**
   - Check `0` float/Div/Pow/assert, `15/15` GEMV & flow-cut seeds (non-degenerate, non-tautological!), `8/8` R5 negative controls fire on real domain-valid corruptions (0 self-throws, 0 early masks!), `5x -I -B` + `-O`/`-W error` bit-exact `233ebd1b`.
3. **C11 Scalar + AVX2 `vpshufb` Kernel (`packed24_lut.c`):**
   - Check for UB, signed-int overflow, out-of-bounds reads/writes on unaligned tails (`N % 5 != 0` or `N % 32 != 0`), sentinel handling (`>=243`), fair 2-bit baseline comparison (is the 2-bit AVX2 baseline genuinely vectorized or crippled?), and compile + run in a temp dir with `-O3 -Wall -Wextra -Werror` AND **`-fsanitize=address,undefined -fno-sanitize-recover=all`** (`0` stderr), then **DELETE all compiled binaries** so `ELF=0`!

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
- Stage clean read-only snapshot in `$HOME/.cache/aletheia-snaps/soko_pack_r1_audit/` (ZERO model/vendor/CLI names in reviewer prompts!).
- **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
- **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Delete + `rmdir` snapshot before exit (`SNAP_GONE=1`).

## Host Verification Gates (`$0`, `ELF=0`, `PYCACHE=0`, targets RO)
- Confirm exact SHAs (`Packed24:8c3232fa`, `FlowCut:4aa0c097`, `Verify:b70aea59`, `verify_packed24_ternary.py:fffe6f93`, `packed24_lut.c:268cedb6`).
- Run live Lean `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`, `5x -I -B`/`-O`/`-W error` Python, temp-dir C11 `ASan+UBSan` (delete binary!), and single-path `audit-check --safety-scan` on all targets & report.

## Deliverables
- Adjudicate every reviewer finding directly against host code/execution.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_SOKO_PACKED24_R1_DEC05.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_SOKO_PACKED24_R1_CRITIQUES.md`, append verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_STAGE1`, exact `P0|P1|P2`, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
