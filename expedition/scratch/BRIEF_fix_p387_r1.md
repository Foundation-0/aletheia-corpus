# Brief: `fix-p387-r1` — Close ALL 5 P1 (+ Key P2) Findings from R1 Audit of `EXP-P387-BW16-HAD16`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools. CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Mission
Close ALL `5` P1 findings (and clean P2s) from `$HOME/Projects/expedition/verification/reports/AUDIT_P387_BW16_HAD16_R1.md` inside `$HOME/Projects/expedition/studies/p387_bw16_had16/` while keeping all `57/57` Pure-`Init` Lean 4.36.0 theorems green (`0` `Classical.choice`/`sorryAx`, `lake build` + `leanchecker --fresh` PASS)!

## Required Closures
1. **Read `$HOME/Projects/expedition/verification/reports/AUDIT_P387_BW16_HAD16_R1.md`** (`<=120L` slices) and address every single `P1-1..P1-5` (plus straightforward `P2`s):
   - **`P1-1`:** Fix `REPORT.md:96` numeric mismatch (`23.338340` vs `23.337559`) and verify 100% numeric exactness across `REPORT.md` <-> `results.json`!
   - **`P1-2`:** Add explicit exact CVP verification tests (checking decoded `BW_16^int` & `2Z^16 + RM(1,4)` nearest lattice point optimality against brute-force / branch-and-bound ground truth on random vectors + lattice-point fixed-point checks + R5 negative controls!).
   - **`P1-3`:** Vendor/pin the exact `Selenite/GeoRefine` public metadata receipt (or clean verifiable source citation + exact `0.0002 bpw` arithmetic attribution) so ZERO external claims rely on unvendored notes!
   - **`P1-4`:** Pin `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `MKL_NUM_THREADS=1` inside `verify_bw16_had16.py` (or pre-import guard + honest RSS gate) so ALL 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) pass cleanly with zero env overrides!
   - **`P1-5`:** Add exhaustive exact-integer minimum-norm (`d_min^2`) and kissing-number (`tau`) verification for `D16`, `E8^2`, and `DualTower` (matching `BW_16^int` & `RM14` & `RM24`), zero hardcoded/un-searched assertions!
2. **Verify:**
   - `lake build` + `#print axioms` + `leanchecker --fresh` (`RC=0`, `0` warn, `0` `Classical.choice`/`sorryAx`).
   - Full `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_bw16_had16.py` with ZERO manual env pins required!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/studies/p387_bw16_had16 --lean-audit --safety-scan --include-host-hygiene --strict-ancestors` (`0` findings).
3. **Receipt & Handoff:** Write `$HOME/Projects/expedition/scratch/FIX_P387_R1_RECEIPT.md` mapping `P1-1..P1-5` -> exact fix + SHA-256s. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`) AND `swarm_wait(since=5895)` in the same turn.
