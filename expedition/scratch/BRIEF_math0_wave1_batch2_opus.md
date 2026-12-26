ALETHEIA-SCOPE: pure-math

# Task: Package & Push Wave 1 Batch 2 Erdős Partial Solves (`#686`, `#461`, `#835`, `#151`, `#243`, `#1056`) to `Foundation-0/math0` + Update Clean Tracker `#173`

## Objective
Package all six Wave 1 Erdős investigations that completed both their initial model pass AND their deep follow-up pass into a clean, self-contained PR on **`Foundation-0/math0`**, and update the clean two-section Erdős tracker issue **`Foundation-0/math0#173`**.

The 6 problem directories (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/`):
1. **`#686`:** `full_solve_686/` + `full_solve_686_astra/` (`full_solve_686_astra_receipt.txt`) — non-squares via Pell, $k=2$ squares decided, and for $N=4$: every prime-power gap $m-n$ excluded for every length $k$, NO representation for ANY even length $k \le 200$, and any $k \le 200$ solution requires $2n+k+1 > 2^{1024}$ (`288/288` controls).
2. **`#461`:** `full_solve_461/` + `full_solve_461_astra/` (`full_solve_461_astra_receipt.txt`) — exact $F(t)$ values, uniform positive density of smooth parts $\ge t^{1-\varepsilon}$, two conditional linear bounds $f(n,t)\gg t$ under affine/multi-center prime alignment, CRT obstruction isolated (`64/64` controls, `3/3` R4, finite sieve Lean theorem).
3. **`#835`:** `full_solve_835/` + `full_solve_835_astra/` (`full_solve_835_astra_receipt.txt`) — $k=16$ symmetry group order $\le 21$, $\ge 2k-2$ independent binary linear measurements needed for $k \ge 8$, all-field determinant-ratio obstruction with $k-1$ shared rows, fixed-anchor integrality across all primes, compatible 17-colouring of 43,384 blocks at $k=16$.
4. **`#151`:** `full_solve_151/` + `full_solve_151_astra/` (`full_solve_151_astra_receipt.txt`) — every counterexample requires $\ge 9$ triangle-edge deletions, proved for all $K_4$-free graphs with $\le 8$ incident triangle edges/vertex and all sufficiently large strongly regular graphs, verified on all 336,610 1–2 edge perturbations of the $n=41$ witness, circulants $\le 68$, dihedral/$C_m\times C_2$ Cayley $\le 90$, binary Cayley $\le 128$ (`52/52` controls, `3/3` R4).
5. **`#243`:** `full_solve_243/` + `full_solve_243_astra/` (`full_solve_243_astra_receipt.txt`) — forced tail dynamics, Lean Lemma 3 blocking sustained $+1$ rises, $d \le 3000$ exhaustive check, and NEW unbounded-rise theorem: eventual Sylvester recurrence holds whenever $w_n = O((\log(2+C_n))^A)$ ($A < 5/2$) with $w_{n+1} - w_n \le B$, extending W. Cook's bounded-rise Theorem A (`72/72` controls, `3/3` R4).
6. **`#1056`:** `full_solve_1056/` + `full_solve_1056_astra/` (`full_solve_1056_astra_receipt.txt`) — infinite construction of adjacent central unit-product blocks of length $d \equiv 6 \pmod{12}$, two-block resultant obstruction strengthening prior three-block barrier, almost-all-primes multiplicity bound $M(p) \le p^{3/5+\varepsilon}$, and nine equal positive-index factorials modulo $5171$.

*(Note: `#642` was found already resolved by Shubham Milind Phal & Gemini in `github.com/shubhamphal/erdos-642`; do NOT package `#642` as our result.)*

## Mandatory Hygiene, Writing & Repo Rules
1. **MANDATORY `apros` (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before writing `README.md`, PR description, or `#173` updates.
2. **CHECK EXISTING `Foundation-0/math0` LAYOUT & BATCH 1 PR FIRST:** Match the exact directory convention used by `Foundation-0/math0` (and `feat/erdos-open-progress-batch1` if open/merged) so Batch 2 merges cleanly alongside Batch 1 with zero file conflicts!
3. **STRICT HYGIENE:**
   - **Author:** `Ahraz Arifuddin <shahid@askaconsult.com>`. Never force-push.
   - **ZERO** internal IDs (`SOP-*`, `LPI-*`, `EXP-*`, `Track S*`, `CS-*`, `AUDIT-*`, `KG-*`, `Wave 1/2`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`), **ZERO** model/CLI/vendor names (`claude`, `codex`, `astra`, `gemini`, `devin`, `qwen`, `openai`, `anthropic`), **ZERO** `Co-Authored-By`, **ZERO** `__pycache__`, **ZERO** `.lake/` caches or >5 MB binary blobs!
   - Verify every included fast certificate verifier passes `3/3` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` floats in exact cores, `0` bare `assert`s.
   - Only include `.lean` files with `0 sorry` and standard axioms only.
4. **Update Clean Two-Section Tracker Issue `Foundation-0/math0#173`:**
   - Read current `Foundation-0/math0#173` body first; preserve ALL existing entries and append these 6 new progress entries cleanly under **Section 2: Meaningful Progress on Open Problems** (keeping strictly the 2-section format, zero repo-ops noise!).

## Final Deliverable
1. Open PR on `Foundation-0/math0` from branch `feat/erdos-open-progress-batch2` (cut cleanly from latest `origin/main`).
2. Update `Foundation-0/math0#173` cleanly.
3. Write a compact receipt (<= 30 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_wave1_batch2_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `PROBLEMS_PACKAGED`, `LEAN_FILES_INCLUDED`, `R4_VERIFIED_SCRIPTS`, `ISSUE_173_UPDATED=YES`, `HYGIENE_LEAKS=0`, `PYCACHE=0`, `CLEANUP_OK=YES`.
