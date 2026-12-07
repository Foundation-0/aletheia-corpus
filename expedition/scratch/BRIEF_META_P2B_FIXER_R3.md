# 5-Line Surgical Fix (R3): Meta Wave-2 Phase-2b (`P1-4R` + `3` P2s, `$0.00` Live Spend)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R3_DEC06.md` (`sha256:645682f7f79427b7060589e79f256e1da3f3d1f209db5f09b0083d9649455893`) and `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R3_CRITIQUES.md` (`sha256:590d64d47d8e5875631011c189771aabe21ea3c8b0a9e01015ea1f16ed1190c9`).
- **STRICT ZERO LIVE SPEND (`$0.00`), `0` key reads, `NON600=0`, A1 untouched (`89125640`, `c2742cc1`, `14/14`, `17/17`, `25/25` `22b08521`).**

## Exact Fixes Required (`run_meta_wave2_p2b.py` + `test_meta_wave2_p2b.py`)
1. **Close `P1-4R` (`hermes M1`, `REPRO_M1`):**
   - Preserve the verified canary gate across `--phase2b-canary -> --live --max-rows 40 -> --wave-mode auto` (do NOT lose/delete `_canary_5` proof without carrying `phase2b_canary_gate` / canary receipt across `--max-rows` bounded live runs!).
   - Add explicit regression test `test_repro_m1` reproducing `--phase2b-canary -> --live --max-rows 40 -> --wave-mode auto` passing cleanly AND proving that a genuinely failed/unpassed canary STILL fails closed!
2. **Close all 3 P2s (`m1` manifest delete, `m2` label, `m3` `acc <= vjson`):**
   - Cleanly close all 3 minor P2s from `AUDIT_META_WAVE2_P2B_R3_DEC06.md` with unit test checks.
3. **Verification Gates ($0.00 Live Spend):**
   - Full live `$HOME/.local/bin/leanchecker --fresh` test run (`RC=0`, `0 B` err) + `3x` `python3 -I -B` `--skip-leanchecker` bit-exact parity + `3x -I` dry-run bit-exact parity (`26/26`).
   - Confirm `0` overlap vs `14,404` prior rows, A1 untouched, `NON600=0` (`4d 0700`/`29f 0600`), `PYCACHE=0`, and `$HOME/.local/bin/aletheia audit-check` `PASS`.
   - Write concise receipt to `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_FIX_R3_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, receipt path + SHA-256 + parity/test counts) AND `swarm_wait` in the same response.
