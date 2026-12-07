# Mission: `fix-brev-r1` — Honestly Close ALL `P0=1 | P1=10 | P2=14` from Blinded R1 Audit (`AUDIT_BREV_BLACKWELL_R1.md`) on `EXP-BREV-BLACKWELL-PTX` (`$0` GPU / `$0` Brev)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **Offline Honest Closure ONLY (`$0.00` Brev spend, `BREV_INSTANCES=0`, `0` local GPU):** Re-derive EVERY single claim, gate, and table strictly from the real saved `62`-file Blackwell `sm_120` receipts on disk (`NCU 8/8`, `NVML 38+21`, `B1-B3` JSONs).
- **ZERO UNRECEIPTED CLAIMS (Law 4):** Delete or explicitly mark as unreceipted ANY root-cause or numeric detail not backed by saved files on disk (`P0-1`: keep only the receipted scalar `0.999969` Triton vs `1.000000` CUDA `BW_16^int` discrepancy — remove unreceipted `bi=23714`/`[8..11]` localization claims!).
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_BREV_BLACKWELL_R1.md` Completely!)
1. **`[P0-1]`** Remove all unreceipted Triton `3.6` bug localization (`bi=23714`, `[8..11]`, missing PTX/SASS claims); report strictly the receipted `0.999969` exact-match discrepancy vs CUDA `1.000000`!
2. **`[P1-1..10]` Close ALL `10 P1`s:**
   - `P1-1/2`: Wire `G1` in verifier to check `gpu_summary`, `brev_ls`, UTC timestamps, AND full `SHA256SUMS` verification (`0` skipped files!).
   - `P1-3`: Explicitly report & verify `ptxas_rc=255` on `5/5` Triton PTX files (`sm_120a` vs `sm_120` target mismatch — only `holoemit.ptx` + CUDA kernels passed standalone `ptxas sm_120`!).
   - `P1-4`: Honestly disclose `B3 arm_b:1141` dead Sinkhorn path (remove misattributed `SIH-Col`/Sinkhorn claims where `bw16` was confounded — label exact tested configuration cleanly!).
   - `P1-5/6`: Fix FP32 cast (`14` vs `22B`) & `had163` vs `walsh16` naming/math accurately!
   - `P1-7/8`: Gate ALL `G7` INT4/cuts/regressions AND `quant_benchmarks` programmatically in the fail-closed verifier (no ungated regressions — mark honest `PARTIAL` where a model/arm regresses!).
   - `P1-9`: Clearly separate `holoemit.ptx` SHA-256 link to `holoemit@e0e843e3a118` (`0` local Lean build inside `studies/brev_blackwell_ptx/`, or verify `holoemit@e0e843e3` link cleanly without claiming bundled Lean receipts!).
   - `P1-10`: Fix `§1.2` unmodified `1024` vs `65k` count parity!
3. **Close ALL `14 P2`s** cleanly (`37-51C`, `perf_counter`, `3.5806/3.5807`, `hw_thr` dynamic check, non-tautological NVML check, `40.7%` B3 pad disclosure, `1024` slice, `d_b/d_f`, `0.0002dB`, `6375 PPL`, `nvdisasm/rate/start_utc`, B2/B3 scope, mutate coverage across L233..441, table/§1.2).
4. **Final Verification Gates:**
   - `3x -I -B` bit-identical (`7/7+` tests, `0` asserts, strict fail-closed `--check`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`100%` kill rate across ALL verifier lines including L233..441, default & `--guards`!).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_blackwell_ptx --safety-scan --include-host-hygiene` (exit 0, `SHA256SUMS` regenerated & verified, `BREV_INSTANCES=0`, `WEIGHTS=0`, `PYCACHE=0`).
   - Update `verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + updated honest verdict + mutate + audit-check 0) + `swarm_wait(since=<head>)` in the same final turn!
