# Brief: `Moissanite-Labs/sili-vertical` `feat/eka1-a3-mla` R2 Closure (`0 P0 | 4 P1 | 7 P2` from `AUDIT_SILI_EKA1_INTEGRATION_R1_DEC05.md`)

## Objective
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_SILI_EKA1_INTEGRATION_R1_DEC05.md` and close **ALL `4 P1 + 7 P2`** cleanly on local branch `feat/eka1-a3-mla` (`98e3db8c`, DO NOT push or touch `main @ 6cc10d20`!, `$0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `WEIGHTS=0`).

## Required Closures
1. **`P1-1` (Packer <-> Verifier E2E MLA Contract Alignment):**
   - Align `v5_hf_packer.run_live_pack` and `eka1_adapter.read_and_verify_slqw5` so a live-packed EKA-1 archive ALWAYS includes valid `compressed_kv_elems_per_tok_per_layer`, `codec_histogram`, `placement`, non-colliding `header_contract`, and real inspected router dtype (no hardcoded `BF16`!), AND add a real end-to-end unit test packing a mock EKA-1 checkpoint via `v5_hf_packer.run_live_pack` and passing `eka1_adapter.read_and_verify_slqw5` + `Slqw5ArchiveLoader`!
2. **`P1-2` (`Slqw5ArchiveLoader:2830` Fail-Closed `mla_ext`):**
   - Require `mla_ext` whenever MLA flag / `family_id == 10` is set — fail closed instead of skipping checks when the `mla_ext` key is omitted! Add negative test.
3. **`P1-3` (`v5_hf_packer.load_json_strict_bytes:194-200` Strict JSON):**
   - Enforce `object_pairs_hook` rejecting duplicate JSON keys, `_parse_float_finite` rejecting `1e999 -> inf` / `NaN`, and strict finite/bool checks! Add negative tests.
4. **`P1-4` (C11 & Python MLA Guard `n_global_attn_layers == 0`):**
   - Reject `n_global_attn_layers == 0` when MLA is enabled in BOTH `slqw_mmap.c:228` and `codecs_ref.py:844` (and sync Lean `Thm 18` if applicable so Lean `18/18 []` matches C11/Python 1-to-1!). Add C11 & Python negative tests.
5. **All `7 P2` polishes** from `AUDIT_SILI_EKA1_INTEGRATION_R1_DEC05.md`.

## Mandatory Verification (`$0`, Local Only — DO NOT Push!)
- Lean `4.36.0`: `3x` clean `lake build RC=0` (`0`w), `18/18`+ literal `[]`, `leanchecker --fresh RC=0`.
- C11 & CUDA `sm_86`: `make test-cpu` (`ASan+UBSan PASS`, `0 B` stderr), `make lib` (`-O3 -Werror`), `sass-audit` (`26/26 <=48` regs, `LDL=0/STL=0`), then `make clean` (`ELF=0`, `DOT_LAKE=0`!).
- Python: `5x -I -B/-O/-W error` bit-exact across ALL tests including the new `run_live_pack -> read_and_verify_slqw5 -> Slqw5ArchiveLoader` E2E test and all new negative controls!
- `audit-check --scripts --lean-audit --safety-scan --include-host-hygiene PASS`, `0` internal IDs/host paths.
- Commit cleanly on local `feat/eka1-a3-mla`, write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SILI_EKA1_R2_CLOSURE_RECEIPT.md`.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (new branch SHA, `4/4 P1 + 7/7 P2` closure summary, E2E + Lean + C11/SASS gates, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
