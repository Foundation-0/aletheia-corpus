# LPI-117 RESUME & COMPLETION: Finish Savant 4M-Context Corpus Recursion Run (DO NOT RE-INGEST FROM SCRATCH!)

Your previous 4M-context recursion pass (`task-58844`, `opencode/subq-savant-1.4-free`) already completed the full 4M-context corpus sweep, wrote `probe_caustic.py`, `probe_caustic2.py`, `probe_caustic3.py`, `probe_caustic_shape2.py`, and `verify_4m_recursion_unlocks.py` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/`, and timed out (`rc=124`) right while finalizing the verifier run, report, ranking JSON, and receipt!

## Immediate Resume Plan (Budget-Smart — Finish Cleanly in < 20 min!)
1. **RECOVER YOUR PRIOR 4M DISCOVERIES IN 10 SECONDS (DO NOT re-scan the whole corpus!):**
   - Inspect all existing files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/` (`probe_caustic*.py`, `verify_4m_recursion_unlocks.py`).
   - Run a small one-shot Python helper (`python3 -I -B`) to extract all your assistant `text` blocks and ingested file/path statistics from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_opencode_4m_corpus_recursion.log` (JSONL) into `/tmp/savant_prior_notes.txt` (delete `/tmp/savant_prior_notes.txt` when done) so you immediately recover every formula, caustic theorem, cross-track connection, and brushed-past candidate you already found!
   - Only read additional corpus files if needed to verify an exact equation, file path, or number for your proofs or Top-10 list.
2. **COMPLETE & 3-MODE VERIFY YOUR OWN SHOTS:**
   - Complete/polish `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/verify_4m_recursion_unlocks.py` so it independently exact-verifies (`int`, `fractions.Fraction`, or SymPy via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) every theorem, identity, caustic/geometry/number-theory/combinatorics unlock, or counterexample YOU cracked!
   - Enforce `0` bare `assert`s (use explicit `if not (...): raise RuntimeError(...)`), `0` `/home/<user>` path leaks inside outputs/scripts, deterministic canonical JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/CORPUS_RECURSION_4M_CERT.json`.
   - Verify byte-identical 3-mode parity:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/verify_4m_recursion_unlocks.py`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/verify_4m_recursion_unlocks.py`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/verify_4m_recursion_unlocks.py`
     (or using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if SymPy is imported).
   - Remove temporary exploratory scripts (`probe_caustic*.py`) ONLY if redundant or keep them clean with `0` bare `assert`s and `0` path leaks so `aletheia audit-check` passes cleanly on the entire `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/` directory!
3. **WRITE ALL REQUIRED DELIVERABLES (EXACT SCHEMA FROM `PROMPT_OPENCODE_4M_CORPUS_RECURSION.md`):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md` (NOT named `SOP27_WHY_PEEL_*`, do NOT call `--mark-peeled`!):
     - **Savant's Own Verified Shots** (`N1` local / `PROVED` / `FALSIFIED` with exact formulas, proofs, and `CORPUS_RECURSION_4M_CERT.json` SHA-256).
     - **Part 1: Top 10 "Major Theorems We Touched and Brushed Past"** (ranked by Significance x Proximity across failure modes A–E, each with verbatim equations/numbers, relative file paths/PRs, bare operator Stage A->B, why we brushed past it, Major Theorem Candidate + honest `N1`/`N2` estimate, and 10-minute exact-Z/Q kill gate).
     - **Part 2: Cross-Corpus Grand Convergence Map** (top 3–5 genuine structural operator families + explicit negative controls + untested 2-way/3-way braids; zero Law-5 vocabulary smuggling!).
     - **Part 3: Prioritized Action Menu for PI Greenlight (DO NOT EXECUTE!)** — Top 6–8 Frontier Strikes table with Strike ID, Target Major Theorem, Unfair Corpus Edge, Recommended Model (`gpt-6.3-astra` `xhigh`/`ultra`, `claude-opus-5-5` `high`/`xhigh`, `qwen4-max`, or `Anthropic API Batch Pilot 4`), First Kill-Gate Experiment, and Breakthrough Tier (`B2`/`B3`/`B4`) + Risk.
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/FRONTIER_TARGETS_RANKED.json` (clean machine-readable JSON matching Part 3 + Savant's verified shots).
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (add `LPI-117` if not already present) and append a concise SHA-256 audit row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m` and `$HOME/.local/bin/aletheia audit-check --safety-scan --safety-max-file-bytes 33554432 [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m` and ensure PASS (`0` findings, `0` pycache, `0` bare asserts, `0` `/home/<user>` path leaks).
4. **WRITE THE EXECUTIVE RECEIPT (`<= 30` LINES) TO `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m_receipt.txt`:**
   - Total files / bytes / tracks ingested across pass 1 + resume
   - **Savant's Own Verified Shots (`N1` / `PROVED` / `FALSIFIED`):** exact theorems/formulas + `VERIFY_3X_I=PASS`, `CERT_SHA256=...`, `AUDIT_CHECK=PASS`
   - Top 5 "Major Theorems Brushed Past" (1 crisp line each)
   - Top 5 Ranked Frontier Strikes awaiting PI greenlight (1 crisp line each: target + recommended model + kill gate)
   - `REPORT=corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md`
   - `JSON=corpus_recursion_4m/FRONTIER_TARGETS_RANKED.json`
   - `DEEPER_WAVE_LAUNCHED=NO EXTERNAL_PRS=0 LAKE_BUILDS=0 PATH_LEAKS=0 BARE_ASSERTS=0 NO_PEEL_MARKED=YES`

## STRICT HOLD GUARDRAILS
- **DO NOT launch any deeper frontier wave, external CLIs, API calls, `lake build`, git pushes, or PRs (`DEEPER_WAVE_LAUNCHED=NO`, `EXTERNAL_PRS=0`, `LAKE_BUILDS=0`).** Wait for PI greenlight!
