# Strike C1 Finishing Pass — Independent Exact-Z & Lean 4 Audit of Hexagon `2612.04215v1`

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c1_hexagon_l28/`
**Existing artifacts already on disk (DO NOT re-download):**
- `hexagon_extracted.txt` (19 KB — extracted text of `hexagon_2612.04215v1.pdf`)
- `oeis_A063778.txt`, `oeis_A063778_entry.txt`, `oeis_A177025.txt` (OEIS tables)
- `verify_hexagon_fermat.py` (28 KB — partial/completed Python script from prior worker; audit it carefully, fix any bug or slowness, and run it in all 3 R4 modes!)
- Original spec: `PROMPT_STRIKE_C1_HEXAGON_L28.md` (read it for exact claims & kill gates).

## Deliverables (REQUIRED — budget ~6-8 minutes total, write files EARLY!)
1. **Exact-Z Python Verification (`verify_hexagon_fermat.py`):**
   - Audit & execute (or write a fast clean exact-Z verifier if the existing script stalls on `run_full_mode1.log` — notice `run_full_mode1.log` was 0 bytes, so check why before running unbounded loops!).
   - Verify independently with zero floats and zero bare `assert`s:
     - Claim 1: $A(2^m) = \tau(m) - 1$ for $m \le 64$ (and exact proof mechanism $2^d-1 \mid 2^{m-d}-1 \iff d \mid m$ / exact polygonal formula).
     - Claim 2: $A(2^m + 1)$ exact formula vs paper's exact statement & hypotheses (check for edge-case/hypothesis bugs!).
     - Claim 3: Theorem 3.1 CRT multi-clock synchronizer ($k=3, D=168$, positive density $\ge 1/(8D^2)$ — verify the exact CRT residue class and check whether all congruences hold without hidden GCD clashes!).
     - Claim 4: **Headline computational claim** $L(28) = 14{,}189{,}300{,}403{,}201$:
       - First compute exact polygonal multiplicity $A(14{,}189{,}300{,}403{,}201)$ directly from exact integer factorization / divisor search (does it ACTUALLY equal $28$?!).
       - Second, test minimality (reconstruct the paper's gcd-compatibility graph / candidate search, check against OEIS `A063778` / `A177025`, and test if any smaller integer has $A(n)=28$ or if the search misses a family!).
   - Run in all 3 R4 modes via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` (all exit 0, byte-identical receipt).
2. **Standalone Lean 4 Formalization (`HexagonFermat.lean`):**
   - Formalize and machine-check the exact arithmetic core of Claims 1 & 2 (and concrete certificates for $k=3, D=168$ and the exact polygonal witnesses for $L(28)$ if verified, OR a formal counterexample if falsified!).
   - Check in a lightweight standalone Lake project (or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_c1_hexagon_l28/lean_check` using `lean` / `lake` with `0 sorry`, `0 custom axioms`, `leanchecker --fresh` if Lake builds fast, else standalone `lean` check — DO NOT spend >90s compiling Mathlib from scratch; use pure Lean 4 `Init` or an existing prebuilt `.lake` cache!).
3. **Dual-Layer Final Reports (`LPI-306`):**
   - `STRIKE_C1_REPORT.md`:
     - Section 1: **Plain-English Human Overview** (jargon-free first principles — what the paper claims, what holds, what fails or surprises, and whether $L(28)$ is verified or falsified).
     - Section 2: **Exact Agent / Research Audit** (exact theorems, formulas, OEIS comparisons, R4 3-mode receipt hashes, Lean 4 verification receipt, Law 4 novelty/scope tag `N0`/`N1`/`N2`, and Law 5 cross-pillar relevance if any).
     - If ANY claim fails, has a missing hypothesis, or surprises, include an explicit **SOP-27 T1–T4 Why-Peel** section right inside `STRIKE_C1_REPORT.md`!
   - `SUMMARY.md` (**strictly <= 28 lines**): concise verdict per claim (1–4), R4 receipt status, Lean status, and headline finding.

## Guardrails
- No floats, no bare `assert`s, no `/home/<user>` leaks in Lean/public artifacts, no unverified claims.
- Keep execution bounded (<7 min total) so `STRIKE_C1_REPORT.md` and `SUMMARY.md` are guaranteed written cleanly before timeout.
