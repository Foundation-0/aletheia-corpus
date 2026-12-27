# Continuation: V8-R3 Solid-State Battery Dendrite & CCD Wall — Seal Deliverables

Your previous Round 3 run hit the 1800s wall-clock timeout right after completing and saving:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/r3_deliverable/ssb_r3_solver.py` (42,191 B)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/r3_deliverable/r3_certificates.json` (138,505 B)

**DO NOT rewrite `ssb_r3_solver.py` or recompute `r3_certificates.json` from scratch** unless a concrete verification check reveals a bug! Inspect both files first, reuse them directly, and finish sealing the entire Round 3 deliverable cleanly well within 1500s.

## Original Full Specification
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/PROMPT_OPUS56_V8_R3_TIGHTENING.md` for all 4 R2 obstructions and required outputs.

## Remaining Tasks to Complete & Seal in `r3_deliverable/` (DO NOT touch `deliverable/`!)
1. **Zero-Bare-Assert Verifier & 3-Mode R4 Parity (`verify_r3_certificates.py` + `r3_receipt.json`):**
   - Check `ssb_r3_solver.py` for any bare `assert`s (must be 0; replace with explicit `if not ...: raise RuntimeError(...)`).
   - Write `verify_r3_certificates.py` (0 bare `assert`s!) using exact `fractions.Fraction` interval verification on `r3_certificates.json`, plus **>= 8 tampered negative controls** that MUST all be rejected!
   - Run `verify_r3_certificates.py` under all three interpreter modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming exit 0 and byte-identical `r3_receipt.json`.
2. **Formal Lean 4 Verification (`FiniteThicknessLimit.lean` + `lean_replay.txt`):**
   - Formalize finite-thickness weight-function monotonicity, continuous-interval Lipschitz envelope soundness, and reverse-pulse vs DC convexity/non-convexity Jensen split.
   - Zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`.
   - Verify with `lean` and `$HOME/.local/bin/leanchecker --fresh`, saving exact replay output + `#print axioms` into `lean_replay.txt`.
3. **Honest Law-4 Reports & Reproduction Docs:**
   - `R3_SSB_FINITE_THICKNESS_REPORT.md` (explicit `VERIFIED`, `PARTIAL`, `OBSTRUCTION` breakdown across all 4 R2 obstructions: finite-thickness `h = 50, 100, 200 µm` penalty, continuous-depth certified minimax envelope + sharp upper-bound obstruction if `10 mA/cm²` is unattainable at `h=0.1 mm`, exact dimensionless reverse-pulse vs DC crossover boundary, and stripping `+51.4%/+46.2%` calibration diagnosis).
   - `FINDINGS.md` (`<=30L` executive summary with exact formulas, achievable CCDs, reverse-pulse crossover numbers, and theorem/control counts).
   - `README.md` (clean reproduction instructions; zero `/home/` paths, zero internal IDs like `V8`/`LPI-*`/`SOP-*`, zero em-dashes `\u2014`).
4. **Seal `SHA256SUMS`:**
   - Generate `SHA256SUMS` covering all files in `r3_deliverable/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits 0 cleanly.
