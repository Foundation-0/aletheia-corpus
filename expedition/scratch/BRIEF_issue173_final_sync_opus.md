ALETHEIA-SCOPE: pure-math

# Task: Final Clean Two-Section Update of `Foundation-0/math0#173` + Live PR Status Audit

**IMPORTANT:** Work as a SINGLE agent — do **NOT** spawn background subagents!

## Objective
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (`SOP-24`).
2. Fetch the live states of:
   - `teorth/optimizationproblems` PRs `#1140`, `#1141`, `#1142`, `#1143`, `#1144`, `#1145`, `#1146` (`gh pr view` or `gh api`).
   - `Foundation-0/math0` PRs `#174` through `#185` (`gh pr list -R Foundation-0/math0 --state all --limit 20`).
   - Current body of `Foundation-0/math0#173` (`gh issue view 173 -R Foundation-0/math0 --json body`).
3. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_records_311_1082_receipt.txt`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_wave2_batch1_receipt.txt`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_wave2_batch2_receipt.txt`.
4. Edit **`Foundation-0/math0#173`** (`gh issue edit 173 -R Foundation-0/math0 --body-file ...`) preserving the exact clean two-section format (Section 1: **New Solves & Record Improvements**; Section 2: **Meaningful Progress on Open Problems** — ZERO repo-management / PR-ops noise!):
   - **Section 1 updates:**
     - Add **Erdős #311** (`Foundation-0/math0#185`): $\liminf_{N\to\infty}(-\log\delta(N))/N < 0.81272134509199892$ (655-record product, beating Dec 2026 `isitsolved 2612.01445` v2 $(\sqrt{25849}-73)/108 \approx 0.8127429817$ by `~2.164e-5`), plus exact six-form architectural dual barrier `0.8127213450919989`, converse $-\log\delta(N) \ge (1-o(1))N/b(N)$, lower density $\ge 3/5$ at $\delta > e^{-0.9n}$, and 72 Lean 4 theorems (`0 sorry`).
     - Add **Erdős #1082** (`Foundation-0/math0#185`): **unconditional** $D(P) > \frac{79}{234} n \approx 0.337607 n$ for every $n \ge 4$ points with no three collinear (self-contained successive-deletion proof with no unrefereed preprint dependency), plus exact `36/107` scalar ceiling, `106/315` affine bound, concentric-circle and hyperbola $\lfloor n/2\rfloor$ bounds, 960 diameter-lens exclusions, and Lean 4 `Init`-only certificates (`0 sorry`).
     - Update live `teorth/optimizationproblems` PR links/statuses accurately (`1a` -> `#1142`, `1b` -> `#1141`, `95a` -> `#1140`, `90a` -> `#1143`, `100a` -> `#1145`, `98a` -> `#1146`; for `49a`, link `Foundation-0/math0#174` and note upstream consolidation pending `#1144` if `#1144` is still open/merged without claiming an upstream `49a` PR that wasn't opened).
   - **Section 2 updates:**
     - Add clean rows for the 10 new open-problem studies (linking directly to **`#183`**: `#1142` $2^{150}$ exclusion + Lean $2^{77}$ + cutoff 509, `#850` unconditional $x > 10^6$ unrestricted $y$ + $\ge 6$ primes + $\sum 1/k_i < 1$, `#276` explicit all-composite Fibonacci sequence needing $> 3\times 10^{551}$ primes, `#647` search through $10^{30}$ + growing-sieve obstruction, `#1073` unconditional $A(x)\ll x/\log x$ + semiprime equivalence + 17 Lean modules; and **`#184`**: `#628` Schrijver/Kneser + Cayley graphs + $(4,4)$ needs $\alpha\ge 5, n\ge 23$, `#155` cyclic-exclusion + global + average theorems + 13-mark obstruction, `#1210` verified through $10^7$ + exact LP gap at $1328$ + $M\le 2\log\log n+O(1)$, `#25` local-compatibility convergence + Lean `0 sorry`, `#1160` honest independent audit & quantitative hardening of Heugh v5 `doi:10.5281/zenodo.24912759`).
     - Do **NOT** duplicate `#317` (already covered by `#165`).
   - **Strict Hygiene:** ZERO internal IDs (`SOP-*`, `LPI-*`, `Wave 1/2`, `V2`, `EXP-*`), ZERO host paths, ZERO vendor/model/CLI names (`claude`, `codex`, `astra`, `gemini`, `devin`, `opus`, `fusion`).
5. Write a compact <=25-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/issue173_final_sync_receipt.txt` summarizing:
   - Live status of `teorth#1140..#1146` (specifically noting whether `#1144` is OPEN or MERGED!),
   - Live status of `Foundation-0/math0#174..#185`,
   - Total Section 1 and Section 2 row counts on `#173`, `HYGIENE_LEAKS=0`.
