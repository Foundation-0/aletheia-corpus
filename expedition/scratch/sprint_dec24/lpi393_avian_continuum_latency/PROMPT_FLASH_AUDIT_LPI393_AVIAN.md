You are performing a fast, bounded (< 360 seconds total; cap EVERY single shell command to <= 45 seconds!) independent cross-family mathematical, formal-verification, and empirical-benchmark audit of the Avian Minimal-Latency Continuum & Compute/Inference deliverable in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/deliverable/`

Write your complete verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/AUDIT_FLASH_VERDICT.md`

### Bounded Independent Checklist (target runtime ~150-240s!)
1. **Checksums:** Run `sha256sum -c SHA256SUMS` inside `deliverable/`. Report exact count passed/failed.
2. **Static Hygiene & Bare-Assert Scan:**
   - Grep all `.py` files in `deliverable/` for bare `assert` (`rg -n '^\s*assert\b'`).
   - Grep all files in `deliverable/` for forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `why-peel`, `Why-Peel`, `WHY_PEEL`, U+2014 em-dashes `—`, and model/vendor/CLI names). Flag any internal scratch/sibling paths.
3. **3-Mode Python Parity:** Run `verify_exact_oracle.py` in all 3 modes (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""`, each <= 45s) and verify exact numerical parity matching `results.json` (and verify `run_benchmarks.py` runs cleanly or inspect its exact logic + Holm-Bonferroni p-values from `results.json` independently!).
4. **Independent Lean 4 Audit (CRITICAL):**
   - Scan `deliverable/lean/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`. Count unique named `theorem`s (confirm 29!).
   - Inside a temp copy `/tmp/audit_lpi393_lean`, run `timeout 60 lake build`, `timeout 60 lake env $HOME/.local/bin/leanchecker --fresh <Module>`, AND `#print axioms` on EVERY named theorem (confirm ZERO `sorryAx` and ZERO custom axioms!), then delete `/tmp/audit_lpi393_lean` immediately so `deliverable/` stays pristine!
   - Spot-check the mathematical theorems & honest obstructions: ISM norm/orthogonality preservation, telegrapher dispersion & `105 vs 4,359` steps crossover, CFL bound, 1D damped-wave Green's function = projective-coordinate `loxo-rel` identity vs 3D/attention obstruction, topological `k`-NN scale invariance vs non-universal connectivity, occlusion breaking linear FMM, and wavefront `1.638x` speedup vs two-slot buffer separation.
5. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file in `deliverable/`. Report exact pass/fail and line numbers of any failures.
6. **Final Verdict:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/AUDIT_FLASH_VERDICT.md` cleanly well before the 600s deadline with top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), check table, mathematical spot-audit notes, and exact itemized pre-ship fixes (if any).
