# Independent Blinded Read-Only Re-Audit: Small-Class Graph Powers & Hereditary Class Closure

## Role & Scope
You are an independent, strictly read-only mathematical and software-verification auditor.
Your task is to audit the read-only study package located in your working directory (all files are locked read-only; do NOT attempt to edit any file inside the snapshot, do NOT write `__pycache__`, and always invoke Python with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`).

The study presents two main mathematical claims + an exact integer verification suite:
1. A sharp endpoint upper bound $|(\mathcal{S}_\ell)_N| = O((N!)^{1+1/\ell})$ for the slow-factorial small graph-power class $\mathcal{S}_\ell$ (Proposition 9, using an elementary branch-count $a$-split at $a = N/M$, $M = 108^\ell$), together with closure/non-redundancy checks and small-$N$ exact enumeration.
2. A threshold lower bound $\delta \ge 1/(r-1)$ (Proposition 10) for deletion-minimal realizations / nonterminal bounds, accompanied by exact checks over all graphs on $\le 5$ vertices (`fixed_r_threshold`).

Note: Read large files in chunks of `<= 500` lines so nothing is truncated!

## Mandatory Verification Checklist
Execute ALL checks independently from scratch inside this read-only directory:

1. **Mathematical Proof Audit (`MANUSCRIPT.md` — read in `<= 500`-line slices!):**
   - Audit EVERY step of Proposition 9 (the refined branch-count $a$-split at $a = N/M$, $M = 108^\ell$):
     * Verify the encoding `(forest, A, L, m: L -> A)` and the exact inequality $|(\mathcal{S}_\ell)_N| \le 4^N (N+1)^{N-1} \max_a a^{\lfloor (N-a)/\ell \rfloor}$.
     * Verify BOTH regimes ($a \le N/M$ and $a > N/M$) using only the stated elementary bounds $(1+1/n)^n \le 3$, $N^N \le 3^N N!$, $(N+1)^{N-1} \le 3 N^{N-1}$ — confirm there is NO hidden exponential factor, NO Stirling gap, NO off-by-one exponent error, and that $M = 108^\ell$ truly absorbs $4^N \cdot 3^N \cdot 3 \cdot \dots$ cleanly for all $N \ge N_0(\ell)$!
   - Audit Proposition 10 ($\delta \ge 1/(r-1)$), the feasibility guard before equation (1), Case 2, and every other theorem/proposition/lemma in `MANUSCRIPT.md`.
   - Check that `MANUSCRIPT.md` and `SUMMARY.md` state scope honestly (no overclaiming that finite exact checks prove asymptotic tails).

2. **Exact Verification & Reproducibility Replay:**
   - Run `sha256sum -c SHA256SUMS.txt` (verify 100% match).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_szz_powers.py` (verify `rc=0`, check pinned counts `20` checks / `513,841` cases).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B mutate_szz_powers.py` (verify `rc=0`, `74/74` killed = `53` semantic + `20` pinned_count + `1` manifest, `0` survived, `0` misattributed, `0` inconsistent).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` (verify `rc=0`, 3x R4 parity across `-I -B`, `-I -O -B`, `-I -B -W error`, receipt and SHA match).
   - Test invalid CLI arguments (`--bogus`, `-h --bogus`) on all 3 scripts (must exit 2 cleanly).

3. **Adversarial & Zero-Shared-Code Audit:**
   - Audit `verify_szz_powers.py` (`branch_split`, `dyadic_sum`, `closure`, `fixed_r_threshold`, `case_two`, `subprocess_rules`) for ANY remaining tautologies, missing edge cases, wrong exponents, floating-point leaks, or bare `assert`s.
   - Audit `mutate_szz_powers.py` and `run_r4.py` subprocess judging logic: verify that exit-0-with-FAIL, exit-1-with-missing-status, malformed JSON, non-empty stderr, or invalid UTF-8 CANNOT produce a false PASS or false KILLED.
   - Run **at least 3 independent zero-shared-code adversarial checks** (via `/tmp` scripts or `python3 -I -B` one-liners, leaving zero artifacts in the snapshot!) testing:
     (a) independent exact integer verification of the Proposition 9 $a$-split algebra & threshold $N_0(\ell)$ for $\ell = 1, 2, 3, 4$,
     (b) independent check of the non-dyadic inequality $(k+2)^{48} \le 2^{256+k}$ and its proof role,
     (c) at least 3 fresh novel adversarial mutations injected into an in-memory copy of `verify_szz_powers.py` (proving the suite genuinely catches subtle bugs).
   - Verify public release hygiene: zero personal home paths, zero internal IDs, zero `__pycache__`, zero raw third-party source copyright issues in the manifest files.

## Output Requirement
Write your complete structured audit report to the EXACT path:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/szz_powers_reaudit_c_verdict.md`

Begin the file with a clear verdict line:
- `VERDICT: PASS` (zero P0/P1 blockers, publication-ready), OR
- `VERDICT: PASS_WITH_FIXES` (zero mathematical soundness blockers; only minor surgical P2 polish listed), OR
- `VERDICT: FAIL` (any P0/P1 mathematical, soundness, or reproducibility blocker, with exact minimal counterexample or line-level evidence).

Include severity counts (`P0`, `P1`, `P2`), exact replay outputs, exact results of your 3 independent adversarial checks, and exact file:line citations for every observation.
