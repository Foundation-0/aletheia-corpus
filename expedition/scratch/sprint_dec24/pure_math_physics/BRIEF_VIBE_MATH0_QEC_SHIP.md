# Ship Audited Quantum Error-Detecting Codes Upper Bounds (`3x N2 / 11x N0`) to Foundation-0/math0

You are packaging and opening a clean, `WEIGHTS=0`, self-verifying PR to `Foundation-0/math0` under subdirectory `studies/quantum-error-detection-bounds/` on branch `feat/quantum-error-detection-bounds`.

## Source Directories (READ-ONLY — NEVER modify originals!)
1. Primary candidate artifacts:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra37_quantum_codes_sdp/`
2. Blinded independent audit artifacts (verdict `PASS_WITH_FIXES`, ALL 3 fixes `B1-B3` MUST be applied!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/quantum_codes_blinded_audit_r1/`
   - Read `BLINDED_AUDIT_VERDICT.md` and `candidate_hardening.patch` (`124` lines) carefully!
   - Key audited scripts to include (scrubbed of all host paths & internal IDs and pointed cleanly to local `./` relative paths!):
     - `independent_quantum_codes_recheck.py` (zero-shared-code exact-rational recheck, `14/14` PASS, `212` PSD blocks, 0 floats, 0 `/`, 0 asserts!)
     - `check_boundaries.py` (`62` boundary tests)
     - `stress_operator_proof.py` (explicit `n=3, 5` `2^n x 2^n` matrix stress test, `2,640` checks, `0` failures — note its optional ~10 min runtime in `README.md`, and run a quick sanity or `--quick` mode if supported, or verify AST + import cleanly!)

## Mandatory Skills to Read BEFORE Writing Any Public Prose (`README.md`, `REPORT.md`, `PRIOR_ART.md`, PR body)
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

## Staging & Audit-Fix Requirements
1. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/pr_stage/math0_qec/` (NEVER `/tmp`), branch `feat/quantum-error-detection-bounds` from `origin/main`.
2. Copy into `studies/quantum-error-detection-bounds/`:
   - All `14` exact-rational certificates (`certificates/*.json` or exact layout in `astra37_quantum_codes_sdp/`).
   - All clean stdlib Python scripts from `astra37_quantum_codes_sdp/`: `verify_quantum_codes.py`, `mutate_quantum_codes.py`, `audit_comparisons.py`, `crosscheck_balance.py`, `generate_quantum_codes.py` / `reproduce.py` (exclude any `*.log`, `BRIEF_*.md`, `__pycache__`, or temp files!).
   - Audited independent scripts from `quantum_codes_blinded_audit_r1/`: `independent_quantum_codes_recheck.py`, `check_boundaries.py`, and `stress_operator_proof.py` — update any hardcoded snapshot path (`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/...`) to relative `Path(__file__).resolve().parent` (local study directory!) and verify `0` host paths & `0` internal IDs!
3. **APPLY ALL THREE AUDIT FIXES (`B1`, `B2`, `B3`) FROM `candidate_hardening.patch`:**
   - **B2 (`verify_quantum_codes.py` JSON-intake hardening):** Apply the exact patch wrapping malformed JSON / UTF-8 / BOM / trailing garbage / deep nesting / huge int exceptions (`UnicodeDecodeError`, `JSONDecodeError`, `RecursionError`, `ValueError`) into `Invalid` so `check_boundaries.py` passes with `0` uncontrolled crashes!
   - **B3 (Honest Priority & Novelty Accounting — CRITICAL!):**
     - **Final verified tally: `3 N2 / 0 N1 / 11 N0`** (NOT `9 N2`!).
     - Cite ALL verified prior art explicitly and honestly in `README.md`, `REPORT.md`, `PRIOR_ART.md`, and the PR body:
       - **C. Xiang, aiXiv 2612.03867 v2 (27 Dec 2026), Table 2:** general bounds `109, 450, 1837, 7461, 30184, 121815, 490771, 1974718, 7938031`.
       - **Physics Commons issue 4203 (20 Dec 2026, unrefereed):** claims general `K_max(9,2)_2 <= 108` (`detect09` -> `N0`, equal, independent proof).
       - **Z. Nie, "Dimension bounds for odd-length binary quantum codes of distance two", v2.0 (commit `d1613a88`, 27 Dec 2026, unrefereed):** claims general bounds `108, 444, 1815, 7379, 29879, 120669` at `n = 9, 11, 13, 15, 17, 19`, with no finite bound at `n >= 21` (`detect09..detect19` -> `N0`, independent exact-rational certificates of equal/weaker bounds).
       - **Physics Commons issue 12435 (29 Dec 2026):** pure/low-bias `K <= 107` at `n = 9` (does not alter general scope).
       - **Three provisional `N2` general-code upper bounds (valid for ALL impure, inhomogeneous, nonadditive `((n,K,2))_2` codes):**
         - `n = 21`: **`K_max(21, 2)_2 <= 490,511`** (`-260` vs Xiang `490,771`)
         - `n = 23`: **`K_max(23, 2)_2 <= 1,973,833`** (`-885` vs Xiang `1,974,718`)
         - `n = 25`: **`K_max(25, 2)_2 <= 7,934,974`** (`-3,057` vs Xiang `7,938,031`)
       - State honestly that all `9` general bounds (`108, 449, 1835, 7453, 30159, 121737, 490511, 1973833, 7934974`) plus `5` controls (`code05 <= 6`, `code10 <= 24`, `AME(4,2)`, `AME(8,3)`, `AME(12,4)`) are mathematically proven via the biased-complement positive operator $R = (1-r^2)I - T + rV = (1-r^2)(I - Q_+ - Q_-) \succeq 0$ + low-weight projector moment reduction, with `2,640/2,640` explicit `n=3, 5` matrix checks (`0` failures), `14/14` exact-rational certificates (`212` PSD blocks), and that the `n = 21, 23, 25` `N2` tags are provisional (as Nie's method might extend to larger `n`, though no such bound is stated).
   - **B1 (Regenerated Transcripts & Parity Logs):** Regenerate fresh `verification.txt`, `independent_recheck.txt`, `mutation_audit.txt`, `boundary_audit.txt`, `comparisons.txt`, `balance.txt`, and `parity.txt` from the final patched files!
4. **Verification (`3x R4` & AST Hygiene, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):**
   - Verify AST purity across BOTH `verify_quantum_codes.py` and `independent_quantum_codes_recheck.py`: `0` float literals, `0` `/` true-div operators, `0` bare `assert`s, stdlib-only imports! Also verify `0` bare `assert`s across ALL `.py` files in the study directory!
   - Run **3x R4** (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) on:
     - `verify_quantum_codes.py` (`14/14` PASS)
     - `independent_quantum_codes_recheck.py` (`14/14` PASS, `212` blocks)
     - `mutate_quantum_codes.py` (`100%` killed, `0` survivors)
     - `check_boundaries.py` (`62/62` PASS, `0` uncontrolled exceptions)
     - `audit_comparisons.py` and `crosscheck_balance.py`
5. **`apros 0/0` Gate & Zero-Leak Scan:**
   - Write crisp, honest, Raz-voiced `README.md`, `REPORT.md`, and `PRIOR_ART.md` (adapting `ASTRA37_QUANTUM_CODES_REPORT.md` + `PRIOR_ART_QUANTUM_CODES.md` with B3 fixes and zero em/en dashes, zero internal IDs, zero host paths).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, `PRIOR_ART.md`, and the staged PR body file — require **0 failures AND 0 warnings**!
   - Run strict zero-leak scan across ALL staged files (`0` `/home/`, `/Users/`, username; `0` internal IDs `ASTRA|OPUS|CLAUDE|CODEX|GEMINI|VIBE|MISTRAL|SWARM|EXP-Q|LPI-|SOP-|CS-|AUDIT-|kaizen|aletheia|sprint_dec|pure_math_physics|quantum_codes_blinded|CANDIDATE-QEC`; `0` em/en dashes; `0` `@`-mentions in `.md`; `WEIGHTS=0`; `0` `__pycache__`).
   - End the PR body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
6. **Seal, Push, Open PR, Fresh-Clone Verify, Clean Up, & Write Receipt:**
   - Seal `SHA256SUMS` (`LC_ALL=C` sorted, relative paths, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` (`100% OK`).
   - Commit, push `feat/quantum-error-detection-bounds`, and open PR via `gh pr create --repo Foundation-0/math0 ...`.
   - Re-fetch the LIVE PR body (`gh pr view <num> --repo Foundation-0/math0 --json body -q .body`) and run `verify_apros_gate.py --dupes --strict` + zero-leak scan on the live body!
   - Run ONE fast fresh clone (`git clone --depth 1 --branch feat/quantum-error-detection-bounds ...`) into `$HOME/.cache/pr_stage/math0_qec_verify/`, run `sha256sum -c SHA256SUMS` + `3x R4` on `verify_quantum_codes.py`, `independent_quantum_codes_recheck.py`, `mutate_quantum_codes.py`, and `check_boundaries.py`, verify exact byte-identical digests, then **DELETE BOTH staging directories** (`rm -rf "$HOME/.cache/pr_stage/math0_qec" "$HOME/.cache/pr_stage/math0_qec_verify"`).
   - Write final concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_QEC_SHIP_RECEIPT.md`
     with exact PR URL, commit SHA, file count, total size, `3x R4` stdout digests, `14/14` & `212`-block & `62/62` & mutation kill counts, `3x N2 / 11x N0` tally confirmation, `apros 0/0`, `0` leaks, fresh-clone confirmation, and staging cleanup confirmation.
