Conduct a rigorous, independent, blinded cross-family verification audit of the graph-inference architecture and third-component study deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/deliverable`

Write your structured verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/AUDIT_FLASH_VERDICT.md`

## Non-Negotiable Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/deliverable`.
- Run all builds, scripts, and checks inside an isolated SSD copy: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi396` (NEVER use `/tmp`).
- NEVER run `pkill` or `killall`. NEVER run `leanchecker --help` (it replays Mathlib and exhausts RAM).
- Cap threads: `export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`.
- Python binary note: if system `python3` lacks `numpy`, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (still with `-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`). Record exact Python & NumPy versions used.

## Mandatory Checks (All 7 Required)
1. **Pre-audit Checksums:** In `deliverable/`, verify `sha256sum -c SHA256SUMS` (`17/17 OK`). Copy `deliverable/` cleanly to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi396/pkg`.
2. **Static Hygiene Scan (across all 18 files in `pkg/`: 17 manifest + `SHA256SUMS`):**
   - Python `ast` parse of ALL `*.py` files confirming **0 bare `assert` statements**.
   - Scan all files (including `pareto.html` and `results.json`) for forbidden strings: `/home/`, personal usernames, internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dashes (U+2014), or model/vendor/CLI names. Inspect any hit carefully to separate genuine leaks from ordinary words.
   - Confirm no stray `.lake/`, `__pycache__/`, or `.pyc` files inside `deliverable/`.
3. **3-Mode Python Parity & Oracle Integrity (inside `pkg/`):**
   - Run `inspect_inputs.py` and compare byte-for-byte with `input_checks.txt`.
   - Run `verify_exact_oracle.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): confirm exit 0, empty stderr, byte-identical stdout across all 3 modes, AND byte-identical match to shipped `oracle_replay.txt`!
   - Inspect `verify_exact_oracle.py` and `run_experiments.py` to confirm real independent checks (frozen weight SHA-256 verification across all 8 seeds, real gradient/rational checks, real paired sign tests and Holm adjustment, no hardcoded pass outputs, no skipped checks).
4. **Lean 4 Formal Verification (inside `pkg/lean/`):**
   - Scan `GraphInferenceFoundations.lean` for forbidden constructs: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`. Confirm imports (`Init` only vs Mathlib) and count exact `theorem` (and `lemma`, if any) declarations (`61` expected).
   - Run `lake build` (0 errors, 0 warnings), `lake env leanchecker --fresh` ONCE (exit 0), and `lake env lean CheckAxioms.lean` (exit 0).
   - Write and run your OWN independent `#print axioms` audit script checking EVERY SINGLE declared theorem in `GraphInferenceFoundations.lean`: confirm declared count == checked count (`61/61`) and ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Spot-Audit (standalone script outside `pkg/`, importing NOTHING from `pkg/`):**
   - Parse `results.json` and `pareto.csv` directly from scratch:
     - Verify 8 paired seeds, 768 total cases per structured task (96 per seed x 8 seeds), 23 matched arms, 345 budget points, and recompute EVERY cell of the headline table in `FINDINGS.md`:
       - Greedy merges: `375 / 450 / 375 / 393 / 385`
       - Bytes: `395 / 392 / 388 / 392 / 399`
       - Cayley & transport: `768 / 768 / 768 / 768 / 390`
       - Edge flow & min cost: `768 / 768 / 768 / 768 / 384`
       - Relational memory: `768 / 444 / 768 / 768 / 386`
       - Cycle attachment: `380 / 768 / 372 / 392 / 371`
       - Frozen combined bridge: `768 / 768 / 768 / 768 / 375`
       - Frozen bridge through hidden state only: `395 / 436 / 390 / 403 / 378`
       - Program alone, unmatched: `768 / 768 / 768 / 768 / 356`
     - Verify frozen base weights SHA-256 equality across all 8 seeds (`1,544` frozen weights, `1,561` matched arm params, `17` bridge coefficients), spacing boundary moves (`677/768`) vs renaming (`0/768`), noisy mixing delta (`-24` vs Bytes) and `+1,969` logical work units per query.
     - Independently recompute all `4,140` two-sided sign tests and Holm-Bonferroni adjustments from per-seed scores, confirming every Holm-adjusted p-value equals `1` (and 8 unanimous signs -> raw `1/128`).
     - Independently verify the two Lean algebraic counterexamples from scratch: a concrete stochastic matrix increasing fixed-path energy, and a concrete nonidentity loop fixing a nonzero vector.
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/GRAPH_INFERENCE_ARCHITECTURE_REPORT.md --dupes --strict` and report exact failures and warnings per file. Also verify `pareto.html` embeds `pareto.csv` cleanly with zero external network links/CDNs.
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi396`.
   - Re-verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi396_graph_compute_inference/deliverable && sha256sum -c SHA256SUMS)` (`17/17 OK`).

## Output Format for `AUDIT_FLASH_VERDICT.md`
- Top-line verdict: `PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`.
- Complete 7-row check table with exact counts, exit codes, theorem counts, and axiom breakdown.
- Independent zero-shared-code spot-audit summary.
- Exact itemized pre-ship fixes (or "None").
