# Mission: Append `SOP-12` Retro Amendment + `29/29` & `30/30` Blinded-PASS Audit Receipts to Ledgers (`$0` Cloud, Append-Only)

Perform a fast, surgical, append-only ledger sync (`SOP-7` + `SOP-12`) across `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:

## Exact Append-Only Edits (NEVER delete or modify existing lines; verify prefix SHA-256 unchanged!)
1. **Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SOP12_RETRO_AMENDMENT.md`** (bounded slices `<=120L`).
2. **Append to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:**
   - Append the preregistered `EXP-RETRO-POLYMERIZED-CONVERGENCE` + polymerized Wave-2 cards from `SOP12_RETRO_AMENDMENT.md` (with exact SHA-256 of `RETRO_POLYMERIZED_CONVERGENCE.md` and explicit `XT-01..12` / `LR-01..10` references).
3. **Append to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`:**
   - Append the timestamped `SOP-12` Preregistration Amendment + SHA-256 from `SOP12_RETRO_AMENDMENT.md`,
   - Append concise verified entries for:
     - **`29/29` PASS — `EXP-HIST0RIA-AB-FUSION`** (`AUDIT_HIST0RIA_AB_R1.md` `e76df344` FAIL `0|3|4` `hermes/tencent/hy4` → closed `7/7` → `AUDIT_HIST0RIA_AB_R2.md` `f551134b` **`PASS` `0|0|1` `qwen/qwen4-max`**, `131/131` literal `[]` Lean `4.36.0` thms, `FullEnvAudit 675/675`, `209/209` mutate),
     - **`30/30` PASS — `EXP-COOPER-CONJ112-LEAN`** (`AUDIT_COOPER_CONJ112_R1.md` `26045874` **`PASS` `0|0|9` `hermes/tencent/hy4`**, `274/274` Pure-`Init` Lean `4.36.0` thms, `FullEnvAudit 2040/2040`, `148/148` mutate, Sturm `2/120/60/396` + `N=4621` counterexample),
     - **Promotion & Archival Receipts:** `Moissanite-Labs/holoemit#3` (`dc0ec927`, `10/10` CI PASS), `wc-opti@2c32e790`, `wc-spec@ee3dbfdd`, `aletheia diagnose 81.7->95.0`, `aletheia-corpus` Pass `#110` (`22a41ce7`, `13,274` files, `0` secrets).
4. **Verify Hygiene:**
   - Confirm exact prefix bytes before append are 100% preserved in both `EXPERIMENTATION_QUEUE.md` and `AUDIT_LOG.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md --safety-scan` and `--safety-max-file-bytes 33554432` on `AUDIT_LOG.md` (0 secrets!).

## Hard Rules
- **ZERO edits** to any repo or study directories, ZERO git pushes, ZERO GPU/cloud calls.
- Keep context `<100K`.

## Handoff
In your final turn, call `post_message` (`<=6` lines, `<=1,200` bytes, addressing `@coordinator`, tag `[done]`, line-count deltas + SHA-256 of `EXPERIMENTATION_QUEUE.md` & `AUDIT_LOG.md`, prefix-preservation & `audit-check` status) AND `swarm_wait` in the same turn.
