Task: Finish the `[ERZ26]` open Conjecture 4.6 Fibonacci-binomial proof analysis in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/`.

### Current State (Read & Fix Directly!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/probe_binomial_proof.py` (25 KB) is already written!
Running `python3 -I -B probe_binomial_proof.py` hit one quick bug on line 383:
`RuntimeError: CHECK FAILED: all numerator tails vanish`
Reason: the inhomogeneous automaton $A' = A + t C + t^2 F + t, C' = A, F' = C + F$ has a constant forcing term $+t$, so $G_A, G_C, G_F$ have denominator $(1-x) D(x,t)$, whereas the homogeneous sequences $B_n, E_n, D_n$ have denominator $D(x, t)$!

### Finish Steps
1. Inspect lines 350–410 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/probe_binomial_proof.py`, fix the denominator check for $A, C, F$ (multiply by $(1-x) D(x,t)$ rather than $D(x,t)$, while verifying $B, E, D$ directly with $D(x,t)$), and run `probe_binomial_proof.py` cleanly!
2. Inspect EVERY output from the script (exact single-sum closed form for $b_{n,k}, e_{n,k}, d_{n,k}$, Route A discrete Prékopa / shifted-index $2\times 2$ pairing defects, Route B $c_{n,k} = [x^n t^k] 1/D(x,t)$ log-concavity, Route C fixed-sum slices $\sum_{i+j=S} (F(k,i)F(k,j) - F(k-1,i+\Delta)F(k+1,j-\Delta))$ for $\Delta \in \{-2,-1,0,1,2\}$).
3. If ANY route gives ZERO violations across all $n \le 60$ (e.g., exact single-sum closed form + shifted slice / discrete Prékopa / $TP_2$ / paired-index positivity), verify whether it extends to an **EXACT ALL-$n$ ALGEBRAIC PROOF** (clearing factorials to an explicit nonnegative polynomial/rational inequality for ALL $n, k$!) — and if it hits a concrete obstruction, pinpoint the minimal witness AND push one layer deeper (e.g., check $F(n,k,i)$ in $j$, $m=k-j$, $s=2k-j$, AND test whether **combining $b_{n,k}$ from $E_{n,k} + D_{n,k}$ or telescoping $S$-slices** yields an all-$n$ proof!).
4. Run 3x parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `probe_binomial_proof.py` — confirm bit-exact `ERZ26_BINOMIAL_CERT.json` SHA-256, `0` bare `assert`s, `<= 10s` runtime.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/PROOF_NOTE.md` documenting exact closed forms, proof status (`PROVED_ALL_N` or `PARTIAL_WITH_EXACT_OBSTRUCTIONS`), and exact algebraic identities/witnesses.
6. Write concise receipt (`<= 25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof_receipt.txt` including `STATUS=...`, `EXACT_FORMULA_B=...`, `ROUTE_A=...`, `ROUTE_B=...`, `ROUTE_C=...`, `CHECKS_PASSED=...`, `PARITY=3/3`, `CERT_SHA256=...`, `VERDICT=PASS`.
