# Task: Verify, Polish, and Stage `studies/m-adic-minkowski-peaks-and-padic-period-law` PR

A frontier proof run already built the Lean 4.36.0 files and exact Python verifier inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_minkowski_peaks/studies/m-adic-minkowski-peaks-and-padic-period-law`

Branch in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_minkowski_peaks`:
`feat/m-adic-minkowski-peaks-and-padic-period-law`

## Exact Steps (Execute Carefully, Do NOT Push or Create PR on GitHub)
1. Inspect `MinkowskiPeaks.lean`, `PadicPeriodLaw.lean`, `CheckAxioms.lean`, `verify_lean.sh`, and `verify.py`.
2. Verify zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` in all `.lean` files.
3. Run `./verify_lean.sh` (or `lake build`, `lake env lean CheckAxioms.lean`, and `$HOME/.local/bin/leanchecker -v` + `--fresh` on each module). If any minor build/check issue remains, repair it cleanly without weakening any theorem statement.
4. Check `verify.py` for zero bare `assert` statements and zero floating-point arithmetic, and run 3-mode R4 parity:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify.py > /tmp/mp_o1.txt`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify.py > /tmp/mp_o2.txt`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify.py > /tmp/mp_o3.txt`
   Confirm all 3 exit 0 and are byte-identical (`sha256sum`), then delete `/tmp/mp_o*.txt`.
5. Write a clear, scholarly, natural-voice `README.md` inside `studies/m-adic-minkowski-peaks-and-padic-period-law/` covering:
   - Exact theorem statements and mathematical significance (infinite $m$-adic Minkowski tiling peak family, $n=27$ ternary peak, FLT odd-prime $p$-adic period law, exact counts and Lean module map),
   - Verification commands and exact results (`lake build`, `leanchecker`, axiom check, 3-mode R4 Python oracle counts & SHA-256),
   - Honest scope & novelty accounting (`N0`/`N1` framing, referencing Qureshi–Costa / Campello et al. $\ell_\infty$ codes, Anashin ergodic $p$-adic polynomials, and Fermat's Little Theorem where applicable).
   - **STRICT HYGIENE RULES for `README.md`, code, and commit message:**
     - ZERO `[REDACTED_SECRET:unix_home_path]` or local filesystem paths.
     - ZERO internal IDs (`LPI-`, `SOP-`, `CS-`, `EXP-`, `KG-`, `Track S`, `AUDIT-`, `pp1..5`, `opus_4`, `cloud`).
     - ZERO model, vendor, or CLI names (no Claude, Opus, Gemini, Codex, Astra, DeepSeek, Mistral, Vibe, OpenCode, Hermes, Aletheia, etc.).
     - ZERO `Co-Authored-By` trailers.
     - Natural technical prose (avoid AI clichés like "delve", "groundbreaking", "testament to", "comprehensive suite").
6. Ensure `.lake/` and any `__pycache__/` or `.olean` files are NOT staged (add `.gitignore` inside the study if needed or remove `.lake/` after verifying; confirm `git status` shows ONLY clean source/doc files).
7. Run a final grep hygiene scan over all staged files in `studies/m-adic-minkowski-peaks-and-padic-period-law/` for `/home/`, `LPI-`, `SOP-`, `CS-`, `EXP-`, `Claude`, `Opus`, `DeepSeek`, `Gemini`, `Astra`, `Mistral`, `Aletheia`, `Co-Authored-By`, `sorry`, `native_decide`. Confirm 0 hits.
8. Stage and commit cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_minkowski_peaks`:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" git commit -m "..."`
   Do NOT run `git push` or `gh pr create` — the coordinator will push and open the PR.
9. Write a concise receipt (<=25 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi179_strikes/opus_4_minkowski_peaks/STAGE_RECEIPT.md`
   including: commit SHA, exact theorem count, `leanchecker` verdict, `verify.py` 3-mode R4 SHA-256 + check count, hygiene scan = 0, and suggested PR title + short summary.
