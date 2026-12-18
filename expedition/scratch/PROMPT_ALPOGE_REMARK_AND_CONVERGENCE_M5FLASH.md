You are executing Wave 1B of LPI-144 (lsernau/abc-lean + Alpoge et al. deep mathematical & convergence analysis).
Do NOT touch or modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` (another worker owns it right now).

Your working inputs (already on disk):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/alpoge_site/remark.pdf` (245 KB)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/alpoge_site/statements_only.tar.gz` (69 KB, 41 .lean files)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/alpoge_site/edits.html`
4. Our prior expedition corpus and math0 / Erdos work:
   - Search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (via `rg -l` / targeted reads) for any prior notes on `alpoge`, `grh-lean`, `erdos`, `Witt`, `Faltings`, `Vojta`, `Shimura`, `BDivisor`, `Hermitian`, `incentre`, `Weierstrass`, `Fuss-Catalan`.
   - Also check `[REDACTED_SECRET:unix_home_path]/Projects/math0/` (if present) or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/` for our open Erdos problem list and active math0 theorems.

Tasks (strict Law 3/4/5 discipline: exact formulas, zero hand-waving, tag everything N0 until verified):
1. **Dissect `remark.pdf`**: Extract the full text (using `pdftotext` or `python3` with `pypdf`/`fitz`/`pdfminer`, whichever is installed in system python or `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`). Identify:
   - Exact theorem statements, definitions, and proof skeleton (every numbered equation / key lemma / Mellin-Laplace / zero-statistic / Landau step).
   - Where the "surprise" / non-standard lever lives (what classical barrier it bypasses and why it generalizes from GRH to ABC/Vojta/Mordell/Zilber-Pink).
   - Potential subtle spots, hidden hypotheses, or sharpest audit targets (Law 2 steelman + Law 3 adversarial check).
2. **Catalogue ALL 41 statements in `statements_only.tar.gz`** (extract to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/alpoge_site/statements_extracted/`):
   - Exact theorem names, whether each uses pure Mathlib types vs custom definitions, and any explicit constants (especially for ABC, Szpiro, Erdős–Szemerédi, Pillai, Fermat–Catalan, Skolem, RH/GRH).
   - Summarize what the 12 edits in `edits.html` actually changed (proof-only mechanical checker fixes vs anything subtle).
3. **Prior-Work & Open-Problem Convergence Matrix**:
   - Check what we ALREADY excavated earlier on `alpoge-lean-deobfuscated` / `openai/math Dec 14` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` so we don't repeat work and DO catch what changed in `lsernau/abc-lean`.
   - Map exact bare-operator convergences (Law 5 Stage A -> B, zero vocabulary smuggling) to:
     * `Foundation-0/math0` (p-adic / Witt / Morita Gamma_p / Weierstrass p^2 / supercongruences / open Erdős problems)
     * Open Erdős problems on erdosproblems.com / `google-deepmind/formal-conjectures` that are direct corollaries of explicit ABC / Vojta / Pillai / Siegel / Mordell / Erdős–Szemerédi / GRH (e.g., Erdős #364 consecutive powerful numbers, Granville squarefree polynomial values, Silverman non-Wieferich primes, Erdős–Moser, Brocard, etc.) — check which ones are NOT already in the 41 statements!
     * `Foundation-0/{incentre-lattices, continuum, fractals, bayt-al-hikma}` and `Moissanite-Labs` (only genuine exact-operator transfers, never forced).
4. **Rank Top 8 Concrete Frontier Unlock Strikes** for Mistral-5 Flash (primary) and GPT-6.3-Astra (secondary), ordered by EV/feasibility and falsifiable kill-gates.

Deliverables:
- Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ALPOGE_REMARK_AND_CONVERGENCES.md`.
- Write a compact <=36-line executive summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/REMARK_FINDINGS.md` with exact numbers, verbatim key equations, top 5 audit risks, and top 5 concrete unlock strikes.
