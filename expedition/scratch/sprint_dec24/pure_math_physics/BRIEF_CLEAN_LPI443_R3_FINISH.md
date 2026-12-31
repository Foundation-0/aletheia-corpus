# Finish & Seal Clean-Room Bundle: Hodge–Grothendieck Frontier Round 3

The previous pass already built ~95% of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi443_hg_frontier_clean/` and passed all 19 artifact-mutant tests (`../_work_r3clean/artifact_mutants.out`: `DONE non-killed: 0`, `EXIT=0`). **DO NOT rewrite existing files from scratch!** Resume from the current disk state and complete the final verification, read-only check safety, hygiene scrub, and sealing.

## Exact Steps to Complete
1. **Inspect `run_r4.py` and `.r4_sandbox`:**
   - Ensure `run_r4.py --check` NEVER writes inside the study directory (replace any `.r4_sandbox` inside `lpi443_hg_frontier_clean/` with `tempfile.TemporaryDirectory(prefix="hg_r4_check_")` using `TMPDIR`). Delete `.r4_sandbox/` from `lpi443_hg_frontier_clean/`.
   - Ensure `run_r4.py` and ALL files in `lpi443_hg_frontier_clean/` contain **ZERO** literal vendor/model/harness/internal-ID strings — even inside hygiene-gate wordlists! (If `run_r4.py` checks for forbidden identifiers, use generic regexes like `r"\bLPI-\d+"`, `r"\bEXP-Q\d+"`, `r"\bSOP-\d+"`, `r"\bOPUS-\d+"`, `r"\bASTRA-\d+"` or short non-sensitive structural patterns, NEVER literal vendor/model names or `[REDACTED_SECRET:unix_home_path]` paths!)
2. **Verify Zero Leaks & `apros` Gate across ALL files in `lpi443_hg_frontier_clean/`:**
   - Check EVERY file in `lpi443_hg_frontier_clean/` for: zero `/home/` paths, zero internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `OPUS-`, `ASTRA-`, `AUDIT-`, `Track S`, `CS-`), zero model/vendor/harness names, zero em/en dashes (`—`, `–`) in prose, zero `@`-mentions, zero `__pycache__` / `.pyc`, zero bare `assert`s.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict MANUSCRIPT.md STUDY_REPORT.md` inside `lpi443_hg_frontier_clean/` and fix any hard failures (`0/0` required!).
3. **Seal & Independently Replay (Including Read-Only Directory Test!):**
   - Run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2` inside `lpi443_hg_frontier_clean/` (generating/refreshing `hg_frontier_certificates.json`, `R4_RECEIPT.json`, and `SHA256SUMS.txt` covering ALL files in the directory).
   - Run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` inside `lpi443_hg_frontier_clean/`.
   - Run `sha256sum -c SHA256SUMS.txt`.
   - Test a real **read-only copy** in `/dev/shm/test_ro_lpi443_r3`: copy `lpi443_hg_frontier_clean` there, `chmod -R a-w /dev/shm/test_ro_lpi443_r3`, run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` from inside `/dev/shm/test_ro_lpi443_r3`, confirm exit `0`, then `chmod -R u+w /dev/shm/test_ro_lpi443_r3 && rm -rf /dev/shm/test_ro_lpi443_r3`.
   - Confirm `find lpi443_hg_frontier_clean -name '__pycache__' -o -name '*.pyc'` is empty, and NEVER touch `vibe_swarm_hodge_grothendieck_frontier/`. Remove `../_work_r3clean` once sealed.
4. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/LPI443_R3_CLEAN_RECEIPT.md` (outside `lpi443_hg_frontier_clean/`) containing:
   - Exact file list + SHA-256 table (`SHA256SUMS.txt` digest + file count)
   - Exact check counts (`verify_hg_frontier.py`, `independent_checks.py`, `mutate_hg_frontier.py` total/killed + fresh-write refusal count)
   - Exact 3-mode R4 parity result, RO-copy `--check` result, `apros --dupes --strict` result (`0/0`), and hygiene/blinded-leak scan result (`0` leaks, `0` pycache).
