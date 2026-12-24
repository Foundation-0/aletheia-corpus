Pure algebraic coding theory & Pure-`Init` Lean v4.36.0 discovery probe (`P674` × `P673` × `Foundation-0/gfq-codes`: Non-Binary Qudit $[[n, k, d]]_q$ Quantum MacWilliams / Rains Shadow LP Dual Certificates).

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/`.

CONTEXT TO INSPECT FIRST (keep reads focused):
1. Check existing Lean / Python files in `[REDACTED_SECRET:unix_home_path]/Projects/gfq-codes` (or `[REDACTED_SECRET:unix_home_path]/Projects/expedition` references to `gfq-codes` / `GF7Delsarte` if `[REDACTED_SECRET:unix_home_path]/Projects/gfq-codes` exists) to see our existing exact $\mathbb{Q}$ Delsarte–Krawtchouk LP framework.
2. Check the `P674` and `P673` entries near the end of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (`rg -n "P673|P674"`).

SCIENTIFIC OBJECTIVE (EXACT $\mathbb{Z}/\mathbb{Q}$ ARITHMETIC ONLY — `int` and `fractions.Fraction`, ZERO floats, ZERO bare `assert`s):
1. **Exact $q$-ary Quantum MacWilliams & Shadow Enumerator Setup ($q \in \{2, 3, 4, 5, 7\}$):**
   - For a general $[[n, k, d]]_q$ quantum stabilizer (or general CWS/non-additive via Shor–Laflamme) code over $\mathbb{F}_q$ (with $q^2$-ary Pauli/Weyl alphabet of size $Q = q^2$):
     - Define the exact $Q$-ary Krawtchouk polynomials $K_j(i; n, Q) = \sum_{r=0}^j (-1)^r (Q-1)^{j-r} \binom{i}{r} \binom{n-i}{j-r}$ in exact `int`.
     - Verify the exact **Shor–Laflamme quantum MacWilliams constraints**:
       $A_0 = 1$, $A_i \ge 0$, $B_j = \frac{1}{q^{n-k}} \sum_{i=0}^n A_i K_j(i; n, q^2) \ge A_j \ge 0$, and $B_j = A_j$ for all $1 \le j \le d-1$ (equivalently $B_j - A_j = 0$ for $1 \le j \le d-1$, $B_j - A_j \ge 0$ for $j \ge d$, and $B_0 = 1$? Wait: carefully verify the exact Shor–Laflamme normalization! In Shor–Laflamme for an $[[n,k,d]]_q$ code with $K = q^k$: $A_0 = 1$, $B_0 = K$, $B_j = \frac{K}{q^n} \sum_{i=0}^n A_i K_j(i; n, q^2)$ [or $B_0 = 1$ with $K B_j$], and pure/impure condition $K B_j - A_j = 0$ for $1 \le j \le d-1$, $K B_j - A_j \ge 0$ for all $j$, $A_j \ge 0$! DOUBLE-CHECK this exact normalization against known optimal codes like $[[5,1,3]]_q$ for $q=2,3,5$ where $A(z)$ and $B(z)$ are explicitly computable by hand/exhaustive table!).
   - **Check Rains's Shadow Inequality ($q=2$ vs odd prime $q=3, 5, 7$):**
     - Verify explicitly on concrete small stabilizer codes ($[[5,1,3]]_2$, $[[4,2,2]]_2$, $[[5,1,3]]_3$, $[[4,2,2]]_3$, $[[3,1,2]]_3$, $[[6,0,4]]_2$, $[[4,0,3]]_3$):
     - Does Rains's shadow enumerator $S_j = \frac{1}{q^n} \sum_{i=0}^n (-1)^i A_i K_j(i; n, q^2)$ (or Rains's odd-$q$ generalization using $\binom{\cdot}{\cdot}$ / Weyl-Heisenberg phase) remain $\ge 0$ for odd $q$, OR does naive $(-1)^i$ shadow FAIL for odd $q$ (giving an explicit exact-$\mathbb{Q}$ obstruction / sign witness showing why `P674`'s binary $q=2$ shadow LP does NOT naively port to odd $q$, alongside the exact valid odd-$q$ Shor–Laflamme / Rains Hermitian shadow formula)?
2. **Exact-$\mathbb{Q}$ Farkas Dual Impossibility Certificates Strictly Tighter Than Quantum Singleton ($k \le n - 2(d-1)$):**
   - Find at least 3 concrete non-binary qudit parameter triples $(n, k, d, q)$ with $q \in \{3, 5, 7\}$ (plus comparison against binary $q=2$ e.g. $[[3,1,2]]_2$ / $[[7,1,4]]_2$ / $[[6,1,3]]_2$ / $[[4,0,3]]_2$) where:
     - Quantum Singleton $n - k \ge 2(d-1)$ is SATISFIED (so Singleton cannot rule it out),
     - YET the exact Shor–Laflamme quantum MacWilliams LP (and/or valid qudit shadow LP) is **strictly infeasible**, certified by an **explicit rational Farkas dual vector** $(\mu_j, \nu_j)$ proving $0 < \text{LHS} \le 0$!
     - Also check **positive achievability** of the tight boundary (e.g., $[[5,1,3]]_q$ exact enumerator satisfies all constraints with equality for $q=2,3,5,7$, and check $[[4,0,3]]_q$ or $[[3,1,2]]_q$: does $[[3,1,2]]_2$ fail while $[[3,1,2]]_3$ succeeds? Check!).
3. **Pure-`Init` Lean v4.36.0 Formalization (`QuditMacWilliamsLP.lean`):**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/lean/` (standalone Lean `v4.36.0` project, ZERO Mathlib, pure `Init`), prove at least **12–16 self-contained theorems** with `#print axioms` = `[]` (ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`):
     - Exact $Q$-ary Krawtchouk identities & quantum MacWilliams duality,
     - Exact Farkas LP-dual infeasibility lemma (`∀ A, ValidQuditEnumerator n K d q A → False` from certified integer/rational dual multipliers),
     - Concrete certified impossibility theorems for at least 3 parameter families (including non-binary $q=3$ / $q=5$ qudit codes beating Quantum Singleton, PLUS concrete achievability witness theorems for $[[5,1,3]]_q$ / $[[4,2,2]]_q$ so vacuity is 0% possible!).
   - Build and verify under `flock /tmp/lean_build.lock`:
     - `lake build` (RC=0)
     - `lake env "$HOME/.local/bin/leanchecker" --fresh QuditMacWilliamsLP` (RC=0)
     - Print `#print axioms` for EVERY theorem (all MUST be `[]`).
4. **Python Verifier & Hygiene:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/verify_p674_qudit_lp.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s), emitting `P674_QUDIT_LP_CERT.json`.
   - Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming identical SHA-256 across all 3 runs and `all_checks_passed: true`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_p674_qudit_lp.py`, `QuditMacWilliamsLP.lean`, and `FINDINGS.md` (all MUST PASS).
   - Write compact `FINDINGS.md` (`<=30` lines) + concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp_receipt.txt`.
