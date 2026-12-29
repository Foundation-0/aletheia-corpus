# Seal QldpcHook Deliverable & Generate OPUS56_QLDPC_HOOK_REPORT.md

The Lean 4.37.1 package at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/` finished writing all `.lean` files, `AxiomAudit.lean`, `search/hook_oracle.py`, and `README.md` just before hitting the wall-clock timeout before final verification and sealing.

## Exact Steps
1. **Lean Build, Axiom Audit & Fresh Kernel Replay (Lean-pool guarded):**
   Run inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable`:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
     --exec --pool lean --wait-seconds 900 --timeout-seconds 420 -- \
     bash -c 'cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable && lake build --wfail && lake env lean AxiomAudit.lean && lake env leanchecker --fresh QldpcHook'
   ```
   Confirm `RC=0` on all three commands, capture the exact `axiom audit OK: ...` line and main-theorem axiom outputs, and verify ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`.
   (If any minor build/warning error occurs, report it honestly — do NOT introduce `sorry` or weaken any statement!)

2. **Exact Python Oracle Verification:**
   Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B search/hook_oracle.py` inside `deliverable/` (confirm `RC=0` and zero `__pycache__/` left behind!). Also check `python3 -I -O -B search/hook_oracle.py` and `python3 -I -B -W error search/hook_oracle.py` (R4 parity!).

3. **Prose & Leak Gate on `deliverable/README.md`:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/README.md`.
   - Check every file in `deliverable/` (excluding `.lake/`) for host paths (`/home/`, username), internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `AUDIT-*`, `GPU_STRIKE*`, `opus56*`), em dashes (`—`), or broken relative links.
   - If `README.md` has any `apros` failure or warning (e.g. paragraph length A8, em dash, or typo), make ONLY surgical prose fixes to `README.md` (preserving 100% mathematical accuracy and voice) until `verify_apros_gate.py --dupes --strict` returns `0 failure(s), 0 warning(s), RC=0`.

4. **Clean Seal & `SHA256SUMS`:**
   - Remove `deliverable/.lake/` and any `__pycache__/` or stray temp files BEFORE generating `SHA256SUMS`!
   - Generate sorted `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS` itself):
     `(cd deliverable && find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs sha256sum > SHA256SUMS && sha256sum -c SHA256SUMS)`
   - Record the file count and `sha256sum deliverable/SHA256SUMS`.

5. **Write Report:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/OPUS56_QLDPC_HOOK_REPORT.md` (`<= 60` lines) with:
   - Exact theorem/module counts from `AxiomAudit.lean` and axioms used (`propext`, `Quot.sound` only).
   - Main results summary (exact theorem names & statements: lifted-product averaging depth `m + n + (mn mod 2)`, `H^1(G, Z_2)` / subgroup character classification, binary symplectic hook-error distance tradeoff, bivariate bicycle depth-7 + Z_4 depth-6).
   - `lake build --wfail`, `AxiomAudit.lean`, `leanchecker --fresh`, `hook_oracle.py` (R4 3x parity), `apros --dupes --strict`, leak scan, and `SHA256SUMS` count & digest.
