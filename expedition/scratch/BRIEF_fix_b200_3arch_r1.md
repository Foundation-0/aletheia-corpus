# Mission: `fix-b200-3arch-r1` — Honestly Close ALL `P1=5 | P2=9` from Blinded R1 Audit (`AUDIT_B200_3ARCH_R1.md`) on `EXP-B200-FRONTIER-2026-3ARCH` (`$0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay ONLY (`$0.00` GPU spend, `0` local GPU, `0` Modal/Nebius launches):** Fix EVERY single P1 & P2 cleanly and honestly against the real saved B200 JSON receipts (`ACTIVE_CONTAINERS=0`, `NEBIUS_INSTANCES=0`).
- **Zero-Hype Honesty (Laws 2 & 4):** Never mask or paper over real empirical nuancing (like `Nemotron-3.5` `+0.02823` BF16 fold drift, `Ministral-3` `r5_shuffled_d_star` `+0.0071 < +0.0320`, BF16 fake-quant scope, or `0x4 SwPowerCap`) — re-derive EVERY single metric programmatically from raw disk receipts!
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_B200_3ARCH_R1.md` Completely!)
1. **`[P1-1]` Fail-Closed Verifier & `100%` Mutation Kill Rate (`23.68% -> 100%`!):**
   - Eliminate ALL fail-open hardcoded `G1/G2/G5/G6=True` in `verify_b200_frontier_2026.py`! Re-derive EVERY gate (`G1..G6`) programmatically from raw saved B200 JSON receipts with strict type/bounds/SHA/report parity checks + comprehensive domain-valid R5 falsification tests against the real verifier so **`aletheia mutate` reaches `100%` kill rate (`0` survivors — default AND `--guards`)!**
2. **`[P1-2]` Honest A0 Scope & Real `Nemotron-3.5` `+0.02823` BF16 Fold Drift:**
   - Clearly label A0 FP64 checks (`toy/roll` operator proofs) separately from live real-model BF16 fold drift, explicitly reporting and verifying the measured **`+0.02823` BF16 fold drift on `Nemotron-3.5`** from disk receipts (and checking whether it is BF16 rounding amplification from large `D` ratios!).
3. **`[P1-3]` Transparent A1/A2 Scope (`U_64` in A1 only, BF16 Fake-Quant, Subset `model_avg_bpw`):**
   - Explicitly separate A1 (`U_64` + `SIH-Col` layerwise) vs A2 (E2E fake-quant without online `U_64`) and compute exact `model_avg_bpw` scope honestly across all tested vs untested layers!
4. **`[P1-4]` Honest `Ministral-3` `r5_shuffled_d_star` (`+0.0071 < +0.0320`) Finding:**
   - Document transparently that `r5_shuffled_d_star` omitted `U_{d_h}` AND outperformed `Full FG` on `Ministral-3` (`+0.0071 < +0.0320`), connecting it directly to `Ministral-3`'s ultra-low `PR=2.46, BBP=347.6` outlier regime (where `R_2` and `SIH-Col` win while unregularized `D^*` regresses — honest `PARTIAL` / architecture-dependent scope on `Ministral-3`!).
5. **`[P1-5]` Exact Disk-Derived Report Telemetry (`NEBIUS_B300_70B_REPORT.md`):**
   - Generate/verify EVERY table row programmatically from disk JSONs: fix `Ministral-3` NVML (`33.523 W / 46 C` instead of `38.1 / 41 C`), disclose `0x4 SwPowerCap` throttle bitmask honestly, and fix `Nemotron L13` (`relu2_moe`) vs `L12` (`Full Attn`) layer attribution!
6. **Close ALL `9 P2` Findings** cleanly (receipt-derived Nebius status, exact `74.68` vs `104.47 GiB` VRAM peak, honest teardown memory `1.5->5.4 GiB`, Mamba/4-exp A0 scope, Nemotron A0 RoPE splice note, `-8 dB`/Nemotron R5 framing, `tot>=10`/`bpw`/ratios, `0.01 dB` exact rounding, tested guards).
7. **Final Verification Gates:**
   - `3x -I -B` bit-identical (`verify_b200_frontier_2026.py --check` & `--test`, `0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`100%` kill rate, `0` survivors!).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <study_dir> --safety-scan --include-host-hygiene` (exit 0, `SHA256SUMS` regenerated & verified, `PYCACHE=0`, `WEIGHTS=0`).
   - Append R1-fix row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + updated verdict + `mutate 100%` + `audit-check 0`) + `swarm_wait(since=<head>)` in the same final turn!
