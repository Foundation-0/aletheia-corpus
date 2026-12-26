# Teorth Record Strike T2 — C95a (Ring-Loading Exact Prefix-Suffix Minimax, ZERO Open PRs!)

You are executing a pure-mathematics record strike targeting **constant `95a`** in `teorth/optimizationproblems` (`main` pinned at `965c866653906f1a4bf5373ff30e21528bca0b3c`), guided by `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/TEORTH_OPT_PORTAL_CONVERGENCE.md` (Section 2, Strike #4).

## Live Frontier to Beat (Check Fresh via `gh` First!)
- `teorth/optimizationproblems` `constants/95a.md` on `main`: lower bound **`9/8` (`1.125`)**, unstarred upper bound **`19999/16000` (`1.2499375`)**, provisional upper **`249/200` (`1.245`)**. **ZERO open PRs touch `95a`!**
- First check `gh pr list --repo teorth/optimizationproblems --state open --search "95a"` and read `constants/95a.md` completely so you match the EXACT mathematical definition of `C95a` (ring-loading / prefix-suffix discrepancy / exact normalization and any constraints on `u_i, v_i` or `m`).

## Mathematical Strategy (Exact-Operator Transfer from `Foundation-0/quotient-lp-bounds#17/#18`)
1. Read `constants/95a.md` and check `Foundation-0/quotient-lp-bounds` PR `#17` (exact SSW uncrossing, prefix-suffix identity, one/two-demand extrema) and `#18` (discrete cyclic-chain walls), plus `Foundation-0/math0#159` exact Farkas certificates, to see what exact identities we already hold!
2. Attack **BOTH sides** of `C95a` (whichever yields a strict, exact-$\mathbb{Q}$ certified record — or BOTH!):
   - **Lower-bound attack (`> 9/8 = 1.125`):** Find an exact rational instance $(u_1, v_1), \dots, (u_m, v_m)$ with $u_i, v_i \ge 0$, $u_i + v_i \le 1$ (matching the exact `95a.md` formulation — verify every hypothesis!) such that $\min_{z_i \in \{-u_i, v_i\}} \max_{0 \le k \le m} |2P_k - P_m| > 9/8$ (or the exact ring-loading ratio exceeds `9/8`, e.g. `>= 73/64`, or any strict rational `> 9/8`!).
     - Use alternating exact worst-sign DP / branch-and-bound + LP/MILP / piecewise-linear rational perturbation / exact Farkas cuts across $m = 12..24$ (and larger structured symmetric/periodic families if helpful), verifying candidates by exhaustive $2^m$ evaluation (or exact DP certificate for larger $m$) with TWO 0-shared-code exact-integer evaluators!
     - **Important Law-2/4 check:** Note Schrijver–Seymour–Winkler (1998) / Mak (2026) / Däubel — check whether `9/8` is actually an obstruction for small $m$ or small denominators, or if a slightly larger $m$ / non-dyadic rational denominator breaks `9/8`!
   - **Upper-bound attack (`< 249/200 = 1.245` or `< 19999/16000`):** Simultaneously inspect the exact proof of `249/200` / `19999/16000` cited in `constants/95a.md`! Using `quotient-lp-bounds#17` SSW uncrossing + prefix-suffix identity + exact LP/Farkas dual over bounded-block / fractional rounding regimes, check if we can prove an exact unconditional upper bound strictly below `249/200` (e.g., `<= 6/5` or `< 249/200`) with a complete self-contained proof + exact rational certificate!
3. **Exact Certification & Kill Gates (Laws 3 & 4):**
   - For a lower witness: ZERO sign assignment with all cuts $\le 9/8$, every $u_i, v_i \ge 0$ and $u_i + v_i \le 1$, exact rational denominator verification by 2 independent 0-shared-code exact-integer evaluators (`int`/`Fraction`, `0` core floats, `0` bare `assert`s).
   - For an upper bound: airtight universal proof for ALL $m$ and ALL real instances (never finite-instance extrapolation!), with every finite case reduction certified in exact $\mathbb{Q}$.
   - Run `>= 15` adversarial mutations and `3/3` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Deliverables & Strict `SOP-23` / `teorth` Human-Review Policy
- **DO NOT open any PR on `teorth/optimizationproblems` directly!**
- **If `RECORD_BEATEN=YES` (lower `> 9/8` OR upper `< 249/200`):**
  1. Open a PR on `Foundation-0/math0` in strictly disjoint directory **`teorth_c95a/`** (branch `feat/teorth-c95a-record`, author `Ahraz Arifuddin <shahid@askaconsult.com>`, `apros` prose, `0` internal IDs/host paths/model names/Co-Authored-By).
  2. Push a clean fork branch `ahrazzle/optimizationproblems:95a-bound-improvement` based on latest `teorth/optimizationproblems:main`.
  3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_95a_pr/{diff.patch,body.md,VERIFICATION.md}` (`body.md` in crisp `apros` voice with concise AI disclosure per `CONTRIBUTING.md`, ZERO `"The asterisk stays..."` line, ZERO internal IDs/host paths/model names).
- **If `RECORD_BEATEN=NO`:**
  - If you prove a genuine `N1` exact structural theorem (e.g., exact impossibility of $> 9/8$ up to a sharp $m$/denominator wall or exact characterization of tight `9/8` extrema), open a PR on `Foundation-0/math0` in `teorth_c95a/`; otherwise save full exact diagnostics to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_95a_pr/VERIFICATION.md`.

## Required Receipts (Write BOTH Identically, `<=20` Lines!)
Write identical key=value receipts to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c95a_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c95a_ext_receipt.txt`
Keys: `STATUS`, `RECORD_BEATEN` (`YES`/`NO`), `SIDE_IMPROVED` (`LOWER`/`UPPER`/`BOTH`/`NONE`), `OLD_MAIN_BOUND`, `NEW_BOUND`, `GAIN`, `MATH0_PR_URL`, `TEORTH_FORK_BRANCH`, `TEORTH_FORK_SHA`, `DIFF_PATH`, `BODY_PATH`, `VERIFICATION_PATH`, `INDEPENDENT_ORACLE`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `PYCACHE`, `CLEANUP_OK`.
Clean up all temporary clones in `/tmp` via `shutil.rmtree` before exit.
