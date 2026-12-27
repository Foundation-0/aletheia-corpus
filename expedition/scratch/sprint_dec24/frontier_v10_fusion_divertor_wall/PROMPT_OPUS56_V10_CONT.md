# Continuation: V10 Tokamak Fusion Divertor Detachment & MARFE Stability Wall

Your previous run hit the 1800s wall-clock timeout right after writing:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/deliverable/divertor_solver.py` (34,845 B)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/deliverable/verify_divertor_certs.py` (19,339 B)

**DO NOT rewrite these from scratch.** Inspect them first, reuse and fix only what is needed, and seal the full deliverable cleanly well within 1500s!

## Original Full Specification
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/PROMPT_OPUS56_V10_FUSION_DIVERTOR.md` for exact scope and physical parameters.

## Remaining Tasks to Complete & Seal in `deliverable/`
1. **Complete & Verify Python Solver + Exact-Rational Certificate Verifier:**
   - Inspect `divertor_solver.py` and `verify_divertor_certs.py`. Ensure **ZERO bare `assert` statements** (use explicit `if not ...: raise RuntimeError(...)`).
   - Run `divertor_solver.py` to generate `divertor_certificates.json` (across ITER-like, SPARC-like, DEMO-like regimes; N vs Ne vs Ar vs dual-species N+Ne/N+Ar seeding; vertical target vs Super-X flux expansion; transient ELM $2\times$–$3\times$ power-step survival; plus explicit tamper/negative controls).
   - Verify **3-mode R4 Python parity**: run `verify_divertor_certs.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (all exit 0, byte-identical output/JSON, all negative controls rejected).
2. **Formal Lean 4 Verification (`DivertorStability.lean`):**
   - Formalize the core exact operator theorems (Lengyel scaling monotonicity, flux-expansion window-widening inequality, dual-species convex radiation-front broadening / fold-stability criterion, transient power-step reattachment threshold, and zero-sorry rational bounds).
   - Zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`.
   - Verify with `lean` and `$HOME/.local/bin/leanchecker --fresh` (capture full command + `#print axioms` output into `lean_replay.txt`).
3. **Full Report, Executive Summary & Reproduction Docs:**
   - `FUSION_DIVERTOR_STABILITY_REPORT.md`: honest Law-4 breakdown (`VERIFIED`, `PARTIAL`, `OBSTRUCTION`), explicit literature parameter sources & model limitations (1D Spitzer-Härm + coronal/non-coronal radiation assumptions vs 2D/3D SOLPS-ITER edge transport), exact benchmark tables, and SOP-27 Why-Peel to certified physical bedrock.
   - `FINDINGS.md` (`<=30L`, verbatim formulas, key ITER/SPARC/DEMO window margins, falsifiers, and verified theorem counts).
   - `README.md` (clean reproduction steps, zero `/home/` paths, zero internal IDs like `V10`/`LPI-*`/`SOP-*`, zero em-dashes `\u2014`).
4. **Seal `SHA256SUMS`:**
   - Generate `SHA256SUMS` for all deliverable files (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits 0 cleanly.
   - Clean up any temporary scratch files outside `deliverable/`.
