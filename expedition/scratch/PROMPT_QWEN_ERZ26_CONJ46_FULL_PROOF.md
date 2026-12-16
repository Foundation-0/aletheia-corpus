Task: Attack an unconditional, complete algebraic proof (all n >= 2, all k >= 0) of Open Conjecture 4.6 of [ERZ26] (log-concavity of the big-descent polynomial B_n(t) = sum_k b_{n,k} t^k), building directly on our verified exact closed forms and ratio-chain diagnostics.

## Existing Verified Inputs (read in <=450-line slices!)
1. `$HOME/Projects/expedition/scratch/erz26_binomial_proof_receipt.txt`
2. `$HOME/Projects/expedition/scratch/erz26_binomial_proof/ERZ26_BINOMIAL_CERT.json`
3. `$HOME/Projects/expedition/scratch/erz26_ratio_chain/probe_ratio_chain.py` (NOTE: line 572 had a 1-line offset bug `peval(pk, n)` instead of `peval(pk, n - n0)` — inspect lines 550-753 first!)

## Known Exact Formulas (already certified 32/32 PASS, 3x parity)
For all n >= 2, k >= 0 (with convention C(a,b) = 0 if b < 0 or a < b):
- b_{n,k} = sum_{j=0}^{floor((k+1)/2)} C(k + 2 - j, j) * C(n - k - 2 + j, k) = e_{n,k} + d_{n,k}
- e_{n,k} = sum_{j=0}^{floor(k/2)} C(k - j, j) * C(n - k - 1 + j, k)
- d_{n,k} = sum_{j=0}^{floor((k+1)/2)} C(k + 1 - j, j) * C(n - k - 2 + j, k)
- deg(B_n) = floor(2(n-1)/3).
- Earlier obstruction cert showed: pure denominator 1/D(x,t) is NOT log-concave; naive discrete Prekopa / symmetric pairing / fixed-sum slices fail; AND in `probe_ratio_chain.py`, C1=C2=C3=True and mE_ok=mD_ok=True held through n <= 120!

## Step-by-Step Scientific Attack Plan (Exact Z/Q ONLY — ZERO floats!)
1. **Repair & Run `probe_ratio_chain.py`:** Fix the `peval(pk, n - n0)` bug in `$HOME/Projects/expedition/scratch/erz26_ratio_chain/probe_ratio_chain.py` (making sure ZERO bare `assert`s), run 3x parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), and read its exact verdict on C1, C2, C3, C4, mE, mD, and fixed-k envelopes.
2. **Search for a Closed Inductive Invariant on `(e_{n,k}, d_{n,k}, b_{n,k})` (or 3-step recurrence in `n`) that PROVES `b_{n,k}^2 >= b_{n,k-1} b_{n,k+1}` for ALL `n >= 2`, ALL `k >= 1`:**
   - First check the EXACT linear recurrence(s) in `n` satisfied by `e_{n,k}`, `d_{n,k}`, and `b_{n,k}` (both coupled 2-state / 3-state first-order recurrences in `n`, and the direct scalar recurrence in `n` from `(1-x)D(x,t)`).
   - Crucial insight: `b_{n,k} = b_{n-1,k} + b_{n-1,k-1} + ...` or `(e, d)` coupled recursion! Write down the EXACT recurrence with nonnegative integer coefficients (if one exists on a nonnegative state decomposition `(u_{n,k}, v_{n,k}, w_{n,k})` of big-descent binary words / compositions!).
   - Test **THREE concrete proof mechanisms** systematically in `$HOME/Projects/expedition/scratch/erz26_conj46_proof/attack_conj46.py`:
     - **Mechanism A (Coupled Positive Recurrence / Ratio-Ordering / Interlacing Preservation):**
       Does a nonnegative combinatorial decomposition of big-descent words (by final 1-2 bits, or last run length: ends in `0`, ends in `10`, ends in `11`, or the `(e, d)` / `(u, v, w)` 3-state Markov automaton!) have a 2x2 or 3x3 transition matrix `T(t)` whose columns satisfy `TP_2` / ratio-interlacing (`u_{n,k}/u_{n,k+1} >= v_{n,k}/v_{n,k+1} >= w_{n,k}/w_{n,k+1}` AND cross-log-concavity `u_{n,k} v_{n,k} >= u_{n,k-1} v_{n,k+1}` etc.) inductively from `n` to `n+1`?
       **Check EVERY inequality explicitly with exact `int`/`Fraction` for `n <= 150` AND prove the induction step symbolically by pure polynomial/SOS/nonnegative-difference algebra!**
     - **Mechanism B (Lindstrom-Gessel-Viennot / Planar Network / Total Positivity of the Matrix `M_{n,k} = b_{n,k}` or `B_n` via Riordan / Weighted Motzkin / Dyck Paths):**
       Check if the infinite matrix `(b_{n,k})_{n,k}` or `(e_{n,k})` or the Riordan array / transfer matrix admits a planar acyclic network with nonnegative edge weights (so ALL 2x2 minors — in particular `b_{n,k}^2 - b_{n,k-1} b_{n,k+1}` or `b_{n,k} b_{n+1,k-1} - b_{n,k-1} b_{n+1,k}` — are manifestly nonnegative!). Test ALL 2x2 minors of `(b_{n,k})` and `(e_{n,k})` and `(d_{n,k})` for `n <= 60` first — if any 2x2 minor is negative, record the exact minimal witness!
     - **Mechanism C (Direct Algebraic / Double-Sum Injection or Cauchy-Binet on `b_{n,k} = sum_j C(k+2-j, j) C(n-k-2+j, k)`):**
       Inspect the exact sign pattern of the double-sum expansion of `Delta(n,k) = b_{n,k}^2 - b_{n,k-1} b_{n,k+1}` in variables `(i, j)` or in the shifted binomial basis `C(n - k - 2 + r, 2k)` / `C(n - c, m)`. Does `Delta(n,k)` have ALL NONNEGATIVE coefficients when expanded in the Newton basis `C(n - n_0(k), m)` for every `k`?! Test this explicitly! (Wait — think about that!! If `Delta(n,k) = sum_m c_{k,m} C(n - floor(3k/2) - 1, m)` has `c_{k,m} >= 0` for ALL `k, m`, can we find a closed form for `c_{k,m}`?!)
3. **Zero Wishful Thinking (Law 3 & Law 4):**
   - If you find a COMPLETE, UNCONDITIONAL symbolic proof (every boundary case `k=0, 1, deg-1, deg` and every `n >= 2` closed with zero gaps!), write out the complete line-by-line proof in `$HOME/Projects/expedition/scratch/erz26_conj46_proof/CONJ46_PROOF_OR_OBSTRUCTION.md` AND verify every single algebraic identity and inductive step over exact `int`/`Fraction` for `2 <= n <= 120` in `attack_conj46.py` (`0` bare `assert`s, `3x -I` bit-exact parity).
   - If NO mechanism closes completely yet, report honestly the exact status (`PARTIAL` or `OBSTRUCTION`), every minimal counterexample witness to failed sub-hypotheses, and the sharpest surviving sufficient lemma!
4. Write a compact receipt (`<= 18` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof_receipt.txt`:
   `STATUS=PROVED_UNCONDITIONAL | PARTIAL_SURVIVING | OBSTRUCTION`, `MECHANISM=...`, `N_VERIFIED=...`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `KEY_INVARIANTS=...`, `OBSTRUCTIONS=...`, `PURE_INIT_LEAN_READY=YES|NO`, `VERDICT=PASS`.
