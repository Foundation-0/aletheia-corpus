# Surgical Final Repair (Wave C) — Slow-Factorial Neighbourhood Complexity & Fixed-Radius Graph Powers

You are performing a surgical final repair on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus66_szz_graph_powers/` to close ALL 7 concrete items in `REAUDIT_OPUS66B_VERDICT.md` (located in the same working directory).

## Mandatory Step 0
Read `REAUDIT_OPUS66B_VERDICT.md` in full first, then read `MANUSCRIPT.md`, `verify_szz_powers.py`, `mutate_szz_powers.py`, `run_r4.py`, and `OPUS66_SZZ_POWERS_REPORT.md`.

## Exact 7 Items to Close (100% Required)
1. **D1 / B3 — Exact Endpoint Attainability in Proposition 9 (`MANUSCRIPT.md` + verifier check):**
   - Incorporate the refined branch-count proof (`a` retained branch vertices, $b\ell \le N - a$, deleted edges have at most $a^b$ endpoint maps, $|(\mathcal S_\ell)_N| \le 4^N (N+1)^{N-1} \max_{1\le a\le N} a^{(N-a)/\ell}$) and prove carefully, with zero handwaving, that the supremum over $1 \le a \le N$ gives $|(\mathcal S_\ell)_N| = O((N!)^{1+1/\ell})$ — OR rigorously verify the exact bound on $a^{(N-a)/\ell}$ vs $(N!)^{1/\ell}$!
   - CRITICAL MATHEMATICAL CHECK (do NOT gloss over!): Check whether $4^N (N+1)^{N-1} \max_{1 \le a \le N} a^{(N-a)/\ell}$ is ACTUALLY $O((N!)^{1+1/\ell})$!
     - Wait: evaluate $a = N / \log N$ or $a = N$: by calculus, maximizing $f(a) = \frac{N-a}{\ell} \ln a$ gives $\frac{N-a}{a} = \ln a$, so $a \approx \frac{N}{\ln N}$, giving $\frac{N-a}{\ell}\ln a \approx \frac{N}{\ell}(\ln N - \ln\ln N) - \frac{N}{\ell} + o(N)$, which is smaller than $\frac{1}{\ell} \ln(N!) \approx \frac{N}{\ell}(\ln N - 1)$ by $-\frac{N}{\ell} \ln\ln N$!
     - That $-\frac{N}{\ell}\ln\ln N$ beats ANY $C^N$ factor (since $C^N = e^{N \ln C} \ll e^{\frac{N}{\ell}\ln\ln N}$ for all large $N$)!
     - Write out that exact elementary inequality explicitly (e.g., splitting $a \le N / K$ vs $a > N / K$ for an explicit constant $K = (4 e^2)^{\ell}$ or exact elementary bound without Stirling handwaving, using $N! \ge (N/e)^N$ and $(N+1)^{N-1} \le e \cdot N^{N-1}$ so $4^N (N+1)^{N-1} \le e (4e)^N N!/N$):
       - For $a \le N/M$: $a^{(N-a)/\ell} \le (N/M)^{N/\ell} = M^{-N/\ell} N^{N/\ell} \le (e / M^{1/\ell})^N (N!)^{1/\ell}$.
       - For $a > N/M$: $N - a < N(1 - 1/M)$ so $a^{(N-a)/\ell} \le N^{N(1-1/M)/\ell} = N^{-N/(M\ell)} N^{N/\ell} \le (e N^{-1/(M\ell)})^N (N!)^{1/\ell}$.
       - Choose $M = (4 e^3)^\ell$ (constant depending only on $\ell$): then for $a \le N/M$, $(4e)^N (e / M^{1/\ell})^N = e^{-N} \le 1$, and for $a > N/M$, $(4e)^N (e N^{-1/(M\ell)})^N = (4e^2 N^{-1/(M\ell)})^N \to 0$ once $N \ge (4e^2)^{M\ell}$!
     - VERIFY every single exponent and inequality by hand AND with exact rational/integer checks in `verify_szz_powers.py`! That completely, elementarily, and unconditionally proves $|(\mathcal S_\ell)_N| = O((N!)^{1+1/\ell})$ with ZERO gap and ZERO Stirling errors!
2. **B2 / D2 — Strict Subprocess Exit & JSON Schema Validation (`mutate_szz_powers.py` + `run_r4.py`):**
   - Fix EVERY defect in Section 5 of `REAUDIT_OPUS66B_VERDICT.md`:
     - Handle invalid UTF-8 cleanly (`errors="strict"` caught as structured failure, never `UnicodeDecodeError`).
     - Validate parsed JSON is strictly a `dict` (never `null`, never `list`, never raising `AttributeError`).
     - In `run_r4.py`: require explicit `status == "PASS"` AND `rc == 0` AND empty `stderr` AND exact required keys/types/counts matching expected schema.
     - In `mutate_szz_powers.py`: require mutant kill to have CONSISTENT failure reporting (`rc != 0` AND structured JSON with `status == "FAIL"` AND expected failing check name present, OR explicit expected non-zero crash category — NEVER accept `rc == 0` with JSON `FAIL` or `rc == 1` with missing `status` as `KILLED`!).
     - Independently pin expected mutation-kind counts (`semantic`, `pinned_count`, `manifest`) AND verify exact count matches inside `mutate_szz_powers.py` and `run_r4.py`.
   - Write self-tests (or a dedicated check in `verify_szz_powers.py` / `mutate_szz_powers.py`) exercising ALL 11 synthetic subprocess cases from Section 5 of `REAUDIT_OPUS66B_VERDICT.md` (including invalid UTF-8, `null` JSON, JSON array, missing `status`, exit-0 with JSON `FAIL`, exit-1 with missing `status`) so EVERY SINGLE ONE fails/rejects cleanly with zero uncaught exceptions!
3. **W3 / D4 / D6 — Fix Non-Dyadic Exponent, Closure Degree-One Coverage, and Fixed-Radius Structural Checks (`verify_szz_powers.py`):**
   - Read Section 6 of `REAUDIT_OPUS66B_VERDICT.md` line by line and fix EVERY single defect:
     - **D4 (`dyadic_sum`):** Fix the non-dyadic $C_1$ exponent test so it checks the exact stated inequality $(1 + \log_2 y)^{3/2} y^{-1/32} \le 2^8$ (and matching exact integer/rational powers) with zero exponent bug!
     - **D6 (`closure`):** Replace or expand the closure degree-one test so it genuinely tests degree-one necessity (and accurately states what it proves without overclaiming).
     - **`fixed_r_threshold`:** Replace tautological checks with genuine minimal-realization and rigidity/automorphism checks as flagged in Section 6 of `REAUDIT_OPUS66B_VERDICT.md` AND add an exact check of the new Proposition 9 branch-split inequality ($a \le N/M$ and $a > N/M$ plus exact small-$N$ verification).
     - **`case_two`:** Ensure the description accurately reflects the exact coverage without overstating the $\gamma, C_1, C_2$ chain (or directly verify the full $\gamma, C_1, C_2$ arithmetic chain in exact rationals!).
4. **W1 — Editorial Fix in `MANUSCRIPT.md`:**
   - Move the feasibility guard immediately BEFORE equation (1) (before introducing $X$), as requested in Section 3 (`W1`).
5. **D3 — Accurate Mutation Inventory & Neutral Report Filename (`D5`):**
   - Rename `OPUS66_SZZ_POWERS_REPORT.md` -> `SUMMARY.md` (remove `OPUS66_SZZ_POWERS_REPORT.md` from `run_r4.py`, `SHA256SUMS.txt`, and `R4_RECEIPT.json`; you may remove the old `OPUS66_SZZ_POWERS_REPORT.md` or replace it with `SUMMARY.md` and keep `SUMMARY.md` 100% free of ANY model/vendor/CLI/internal-ID identifiers!).
   - Make sure the mutation inventory table in `SUMMARY.md` matches the exact true counts (`semantic` + `pinned_count` + `manifest` = total) with 0 discrepancy!
   - Also check `mutate_szz_powers.py` against fresh semantic mutations (especially mutations to Proposition 9 / Proposition 10 / `dyadic_sum` / `fixed_r_threshold` / subprocess validation) so ALL semantic mutations are killed!
6. **Zero-Float / Zero-Bare-Assert / Zero-Leak Hygiene Across ALL Package Files:**
   - Strictly `0` float literals, `0` `float()`, `0` complex, `0` bare `assert`, `0` arithmetic `/` (only `pathlib` joins if needed), `0` `/home/`, `0` `OPUS`/`opus`/`ASTRA`/`astra`/`claude`/`codex`/`gemini`/`mistral`/`vibe`/`qwen`/`aletheia`/`LPI-`/`EXP-`/`SOP-`/`KG-`/`AUDIT-` in ANY file listed in `SHA256SUMS.txt` (`MANUSCRIPT.md`, `SUMMARY.md`, `verify_szz_powers.py`, `mutate_szz_powers.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).
7. **Full Replay & Read-Only Verification:**
   - Regenerate `R4_RECEIPT.json` and `SHA256SUMS.txt` via `python3 -I -B run_r4.py --write`.
   - Verify ALL four replay commands cleanly:
     - `python3 -I -B verify_szz_powers.py`
     - `python3 -I -B mutate_szz_powers.py`
     - `python3 -I -B run_r4.py --check`
     - `sha256sum -c SHA256SUMS.txt`
   - Verify ALL 6 invalid/mixed CLI flag probes exit `2` cleanly.
   - Verify ALL 11 synthetic subprocess edge cases from Section 5 are rejected cleanly.
   - Copy ONLY the manifest files + `sources/` into a temporary `chmod -R a-w` directory under `/tmp/szz_ro_test_c/`, run all 4 replay commands inside it (`RC=0`), then `chmod -R u+w` and delete `/tmp/szz_ro_test_c/`.
   - Ensure `0` `__pycache__` or `*.pyc` anywhere in the working directory.

## Output Deliverable
Write a concise `<=80`-line repair report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus66_szz_graph_powers/OPUS66C_REPAIR_REPORT.md`
covering: closure status of `B2`, `B3`, `D1..D6`, `W1`, `W3`, exact verifier check/case counts, exact mutation inventory (`semantic + pinned_count + manifest`), RO copy test result, leak scan (`0`), and SHA-256 of every manifest file.
