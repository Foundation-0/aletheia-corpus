# Brief: `fix-ti-scale-r1` — Close ALL 3 P1 (+ Key P2) Findings from R1 Audit of `EXP-TI-SCALE-01` (`scale-14b-31b/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools. CPU-only (`CUDA_VISIBLE_DEVICES=""`, `$0` Modal GPU).

## Mission
Close ALL `3` P1 findings (and clean P2s) from `$HOME/Projects/expedition/verification/reports/AUDIT_EXP_TI_SCALE_01_R1.md` inside `$HOME/Projects/transverse-interp/scale-14b-31b/` on existing local branch **`feat/exp-ti-scale-01`**!
- **STRICT ISOLATION:** Do NOT push to GitHub, do NOT open a PR, do NOT touch `main`, PR `#6`, PR `#7`, or Issue `#2`! Preserve ZERO internal IDs (`EXP-*`, `Track S*`, `KG-*`, `SOP-*`, `CS-*`, `#45xx`) and ZERO host paths in `$HOME/Projects/transverse-interp`!

## Required Closures (Read `AUDIT_EXP_TI_SCALE_01_R1.md` `<=120L` slices)
1. **`P1-1` (`SPEND_CAP_USD` vs `$2.50`):** Reconcile the cap constant in `run_modal_scale.py` (`$2.50` default matching locked preregistration; actual recorded spend `$1.0584` live / `$1.33` cum is preserved verbatim from `results.json`!).
2. **`P1-2` (Zero-arg `verify_scale.py` + `3x -I` Replay R5 Control):** Make zero-arg `python3 -I -B scale-14b-31b/verify_scale.py` default cleanly to `--check --test` (`RC=0`, passing `aletheia audit-check` R4 `1/1`!) AND add explicit `3x -I` deterministic replay R5 control (`verify_scale.py` verifies frozen `results.json` payload integrity + re-derives all kill-gate verdicts + tests negative R5 mutations!).
3. **`P1-3` (Commutator `henrici_nn` vs Schur Departure + `_unscaled` in `REPORT.md`):** Document the exact mathematical operator used (`||A^T A - A A^T||_F^{1/2}` / commutator non-normality vs Schur departure $\Delta_F$, explaining exact scaling/units honestly with ZERO overclaiming) AND include the exact `_unscaled` figures/columns in `REPORT.md` matching `results.json` bit-for-bit!
4. **Clean P2s:** Fix even-layer median reporting (`77087.7` true median vs upper median), NVML/sliding-RoPE notes, AND strengthen `--test` unit/mutation coverage so `aletheia mutate` kill rate rises substantially (`>= 70%+` if fast & deterministic!).
5. **Re-seal & Verify:**
   - Recompute `scale-14b-31b/SHA256SUMS` (`sha256sum -c SHA256SUMS` `OK`) without altering the live GPU measurement payload hash (`results.json` GPU telemetry stays 100% authentic!).
   - Pass `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on zero-arg `verify_scale.py`, `--check --test`, and `--render`.
   - Pass `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/transverse-interp --safety-scan --include-host-hygiene` (`0` findings).
   - Commit cleanly on local branch `feat/exp-ti-scale-01` (`0` push!).
6. **Receipt & Handoff:** Write `$HOME/Projects/expedition/scratch/FIX_TI_SCALE_R1_RECEIPT.md` mapping `P1-1..P1-3` + `P2`s -> commit SHA & SHA-256s. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`) AND `swarm_wait(since=5897)` in the same turn.
