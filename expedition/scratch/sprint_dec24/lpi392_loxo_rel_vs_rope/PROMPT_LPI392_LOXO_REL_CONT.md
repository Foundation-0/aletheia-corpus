You are finishing and sealing the nearly-complete **LPI-392 (`loxo-rel > RoPE`)** deliverable in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable/`

A prior run already built and verified the heavy artifacts on disk:
- `deliverable/lean/LoxoRelVsRope.lean` (24 KB), `lakefile.lean`, `lean-toolchain`
- `deliverable/run_benchmark.py`, `deliverable/verify_exact_oracle.py`, `deliverable/results.json` (635 KB — all 3 benchmark runs & oracle runs already produced byte-identical output!)
- `deliverable/LOXO_REL_VS_ROPE_REPORT.md` (22 KB)
- Also read `PRIOR_ART_LOXO_REL.md` in your cwd (which documented the single public repo `aleksejlazarevic-source/spinor-llg-bench` implementing $S^3$ Hopf-bundle complementary amplitudes $a_+(\Delta)=\sqrt{2\sigma(-2\gamma\Delta)}$, $a_-(\Delta)=\sqrt{2\sigma(+2\gamma\Delta)}$ with $a_+^2+a_-^2=2$ and $U(1)$-covariant polar complex attention!).

### Finish & Seal Checklist (DO NOT re-run long training if `results.json` is already complete and verified — reuse it cleanly!)
1. Inspect `deliverable/` (`LOXO_REL_VS_ROPE_REPORT.md`, `lean/LoxoRelVsRope.lean`, `run_benchmark.py`, `verify_exact_oracle.py`, `results.json`) to see what is already verified and what final items remain.
2. Confirm whether `LOXO_REL_VS_ROPE_REPORT.md` already covers and cites the `PRIOR_ART_LOXO_REL.md` finding (`aleksejlazarevic-source/spinor-llg-bench` / $S^3$ Hopf spinor $a_+^2+a_-^2=2$ complementary split + $U(1)$ polar complex attention); if not yet cited/analyzed mathematically (including why $a_+^2+a_-^2=2$ avoids pure exponential long-range decay while breaking linear $O(1)$ associative state factorization!), add a crisp, mathematically exact section citing it honestly (`Law 4`)!
3. Run fast verification on `deliverable/`:
   - Verify `deliverable/lean/` builds cleanly with `lake build`, passes `$HOME/.local/bin/leanchecker --fresh`, AND verify `#print axioms` on EVERY named theorem (confirm ZERO `sorryAx`, ZERO custom axioms, ZERO `native_decide`, save output to `deliverable/lean_replay.txt`, then delete `deliverable/lean/.lake` so zero build cache sits in `deliverable/`!).
   - Verify 0 bare `assert`s in `.py` files and exact 3-mode Python parity (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""`) on `verify_exact_oracle.py`!
   - Write `deliverable/FINDINGS.md` (`<= 30` lines executive summary with exact claims, verbatim equations, benchmark numbers, Holm p-values, obstructions, Law-4 tag, file paths) and `deliverable/README.md` (clean reproduction guide).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `LOXO_REL_VS_ROPE_REPORT.md` — fix ANY failure (0 em-dashes U+2014, 0 `/home/` paths, 0 internal IDs like `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, 0 model/vendor/CLI names, 0 `why-peel` codenames in filenames/headers!).
   - Generate and verify `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS` itself and excluding `.lake/`), confirming `sha256sum -c SHA256SUMS` exits 0!

NEVER run `pkill` or `killall` (they can kill sibling workers!). Cap threads (`OMP_NUM_THREADS=4`).
