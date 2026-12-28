An earlier pure-mathematics Lean 4.37.1 study finished all 7 Lean modules (`WittCarryDualSieve/*.lean`, `PrintAxioms.lean`), all 3 Python verification/sieve scripts (`dual_sieve.py`, `exotic.py`, `verify.py`), and the 2-million-dual sieve receipt (`data/sieve_receipt.txt`) cleanly, then hit its wall-clock timeout right before completing the final verification receipts, markdown docs (`README.md`, `FINDINGS.md`), `SHA256SUMS`, and summary report (`OPUS56_V34_REPORT.md`).

Your job is to verify, finalize, and package `deliverable/` cleanly (CPU-only, ZERO GPU usage, ZERO git pushes or PRs).

DIRECTORY:
- Base: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry`
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable`
- Original task spec (for context ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/PROMPT_OPUS56_V34_DUAL_QUADRATIC_WITT_CARRY.md`

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md` and `FINDINGS.md`.
- Do NOT rewrite mathematical proofs that already compile cleanly; only fix a trivial build/packaging issue if one exists (and document it).
- ZERO internal tracking IDs (`OPUS56*`, `V34`, `V32`, `V31`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO model/vendor/CLI/agent names anywhere inside `deliverable/`!

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and inspect all files inside `deliverable/` (`lean/WittCarryDualSieve/*.lean`, `lean/PrintAxioms.lean`, `src/*.py`, `data/sieve_receipt.txt`, and `work/*.txt` for exact verified numbers & exotic kernel analysis).
2. Run a clean Lean verification in a temp copy `/tmp/v34_verify_$$` (do NOT leave `.lake/` in `deliverable/`!):
   - Confirm `lean-toolchain` is `leanprover/lean4:v4.37.1` and `lakefile.toml` has ZERO external dependencies (`Init`-only).
   - Run `lake build --wfail` -> must exit 0 with 0 warnings.
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryDualSieve` -> must exit 0.
   - Run `PrintAxioms.lean` (via `lake env lean PrintAxioms.lean`) and verify EVERY public theorem across all 7 modules has ZERO forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `extern`, `implemented_by`, `native_decide`), saving the clean axiom receipt to `deliverable/data/lean_axioms_receipt.txt` (scrubbed of any `/home/` paths!). Count exact total public theorems and axiom-free theorems.
3. Run static & 3-mode Python checks on `deliverable/src/*.py`:
   - AST-scan all `.py` files for `0` bare `assert`s, safe imports, no `shell=True`/unsafe calls.
   - Run `deliverable/src/verify.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and confirm exit 0 and byte-identical output; save clean JSON/text receipt if `verify.py` outputs one (or `deliverable/data/verify_receipt.txt` scrubbed of `/home/` paths).
4. Add a minimal `deliverable/lean/.gitignore` (containing `.lake/` and `*.olean`) if absent, and **DELETE `deliverable/lean/.lake/` and any `__pycache__/` / `.pyc` completely** before sealing `SHA256SUMS`!
5. Write `deliverable/README.md` and `deliverable/FINDINGS.md` in crisp, honest `apros` voice (Raz's voice, zero em dashes, zero internal IDs, zero `/home/` paths, zero model/vendor names):
   - Document EVERY proved Lean theorem honestly (order-2 universal collapse `matrix_witt_carry_trivial` & `matrix_reach_iff_border` for all primes `p` and all `n1 x n2`; order-3 universal collapse `carry_trivial_two` & `carry_trivial_three` for all primes `p` and all `n1 x n2 x n3`; Dual Singular-Locus Quadratic-Form Sieve `quadratic_soundness`, `quadratic_additive`, `quadratic_basis_criterion`; Multiset Reduction & Pairing lemmas).
   - Document exact sieve coverage from `data/sieve_receipt.txt` (`>2.06M` dual tensors across `2x2x2..5x5x5`, `2x2x2x2..3x3x3x3`, `p=2,3,5`, `0` hits) and the exotic kernel discovery from `exotic.py` (`K > R2` witness `L=0000000001101011` in `2x2x2x2` `p=2`, `|S|=9, dimK=2, dimR2=0`, still `0` hits!), plus honest scope limits (what remains open: general `Δ >= 4` order-3 & order-4 universal collapse!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on BOTH `deliverable/README.md` and `deliverable/FINDINGS.md` until BOTH report `0 failure(s), 0 warning(s)`!
6. Seal `deliverable/SHA256SUMS` covering EVERY file in `deliverable/` except `SHA256SUMS` itself (using relative paths sorted deterministically), verify `(cd deliverable && sha256sum -c --status SHA256SUMS)` exits 0, confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `/home/` paths, or internal IDs in `deliverable/`, and delete `/tmp/v34_verify_$$`.
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/OPUS56_V34_REPORT.md` (`<= 55` lines) summarizing exact theorem count, axiom-free count, `lake build --wfail`, `leanchecker --fresh`, 3-mode `verify.py`, exotic-kernel findings, `apros 0/0`, `SHA256SUMS` count, and honest open frontier (`Δ >= 4` / arbitrary-order universal collapse).
