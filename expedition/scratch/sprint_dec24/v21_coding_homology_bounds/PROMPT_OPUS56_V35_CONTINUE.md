# Continuation: Finalize the 609-Theorem `Init`-Only Lean 4.37.1 Coding Theory, CSS Homology, Tillich–Zémor Hypergraph Product & Matroid Representability Study

You already wrote 31 Lean 4.37.1 files (`609` theorems!) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable/lean/` and compiled `29` of `31` `.olean` modules before the 40-minute wall-clock timeout expired while finishing `Pascal.lean` / the remaining 1-2 files and packaging!

Complete the study cleanly from the exact on-disk state without discarding your finished work.

## Directories
- Base: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds`
- Original full specification: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/PROMPT_OPUS_V21_CODING_QLDPC_HOMOLOGY.md`
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable`

## Exact Remaining Steps (In Order)
1. **Finish the Last 1–2 Lean Modules & Root Library:**
   - Inspect which 1–2 `.lean` files under `deliverable/lean/` do not yet have compiled `.olean` files, finish any unfinished proof cleanly (`Init`-only Lean 4.37.1, ZERO `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`extern`/`native_decide`), create the root module `CodingHomology.lean` importing all submodules, and add an axiom-audit module (`AxiomAudit.lean` or `lean/check.sh`) auditing EVERY public theorem.
   - Verify `lake build --wfail` exits 0 with ZERO warnings.
   - Verify `lake env "$HOME/.local/bin/leanchecker" --fresh -v CodingHomology` exits 0.
   - Verify `#print axioms` on EVERY public theorem reports ZERO forbidden axioms (only standard Lean axioms or `[]`), and record exact total public theorem count and axiom-free count into `deliverable/lean/lean_axioms_receipt.txt` (scrubbed of any `/home/` paths!).
   - Make sure `deliverable/lean/.gitignore` ignores `.lake/` and `*.olean`.
2. **Pure-Python Exact Verifier, Certificate Corpus & `>= 1,000` Mutation Lean==Python Parity Suite (`deliverable/python/`):**
   - Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `json`, `hashlib`, etc. — **ZERO floats**, **ZERO bare `assert`s** AST-verified, **ZERO `shell=True`/`pickle`/`eval`/`exec`**).
   - Verify all 6 pillars independently with zero shared code AND run `>= 1,000` deterministic seeded random mutation trials comparing the Python exact checker against the compiled Lean checker (`Checker.lean` / `Reader.lean`) for 100% Lean==Python verdict parity!
   - Run in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) confirming exit 0, byte-identical output into `deliverable/python/mode_checks.json`, and `0` `__pycache__`/`.pyc` created!
3. **Mandatory `apros` Docs (`README.md`, `FINDINGS.md`, `REPORT.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!
   - Write crisp, honest, Raz-voice `README.md`, `FINDINGS.md`, and `REPORT.md` inside `deliverable/` covering all 6 proved pillars, honest `N0`/`N1` scope disclosures, exact theorem/axiom/parity counts, ZERO internal IDs (`V21`, `V20`, `OPUS56*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO model/vendor/CLI names.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on ALL THREE docs until EVERY ONE reports **`0 failure(s), 0 warning(s)`**!
4. **Clean-Copy Final Verification & `SHA256SUMS` Seal:**
   - **CRITICAL:** Delete `deliverable/lean/.lake/` AND any `__pycache__`/`.pyc` completely!
   - Verify a clean build + `leanchecker --fresh` + 3-mode Python replay works from a throwaway copy in `/tmp/v21_clean_$$`, then delete `/tmp/v21_clean_$$`!
   - Seal `deliverable/SHA256SUMS` covering EVERY file in `deliverable/` except `SHA256SUMS` itself (sorted relative paths), verify `(cd deliverable && sha256sum -c --status SHA256SUMS)` exits 0, and verify `0` `.lake/`, `0` `__pycache__/`, `0` `/home/` paths, `0` internal IDs in `deliverable/`.
5. **Write Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/OPUS_V21_RECEIPT.md` (`<= 60` lines) summarizing total modules, exact public theorem count, axiom-free count, `lake build --wfail`, `leanchecker --fresh`, `#print axioms`, `>= 1,000` Lean==Python mutant parity count, 3-mode Python determinism hash, `apros 0/0` across all 3 docs, `SHA256SUMS` count, and honest scope limits.
   - **Do NOT commit, push, or open a PR.** An independent blinded auditor will inspect `deliverable/` first.
- **CPU-only:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, never touch the GPU, never run `pkill -f`, `killall`, or `leanchecker --help`.
