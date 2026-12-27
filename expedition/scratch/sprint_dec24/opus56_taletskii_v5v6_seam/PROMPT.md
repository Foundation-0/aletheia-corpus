You are working in an isolated clean directory on closing the **SOLE REMAINING SEAM** of the **Connected `k = 4` Taletskii Conjecture** (graph-theoretic independent-set / dominating-set ratio bound $D_4^4 < 2^S i^4$, equivalently $\Phi(G) < 1$ for finite simple connected graphs of average degree $\le 4$!).

### What Is Already Sealed (Read `./prior_45_seal/{FINDINGS.md,PROOF.md,verify_mixed_456_exact.py}` FIRST!)
In `./prior_45_seal/`, we have a 100% exact-rational (`fractions.Fraction` / integer, `0` floats, `0` bare asserts, `3x R4` verified) proof covering:
- **ALL finite simple connected mixed `{4,5}` graphs at EVERY order $n$** (including EVERY high $K_5$ block touching $V_4$, `ne in {6,7,8,9}`, max bound `< 17319194/10^8 < (ln 2)/4`)!
- **ALL `{4,5,6}` graphs with no $K_6$ component and NO $V_5$–$V_6$ edge** (universal $V_6$ bound `55001/320000 = 0.17187812 < 0.17328680 = (ln 2)/4` per surplus unit, with $S = n_5 + 2 n_6$)!

### The Exact Remaining Seam (`V_5`–`V_6` Edges!)
Read `./prior_45_seal/FINDINGS.md` carefully:
> *"Arbitrary 5–6 edges remain outside the proof. On two $K_6$'s attached to different tips of $K_5 - e$, each degree-five integral is at least $(\log 3)/6 > (\log 2)/4$. That graph passes the total surplus inequality. A separate 14-vertex graph with $D_4=1732, i=86, S=24$ refutes the exponent $|V|/4$ on general three-degree cores. Both have average degree above four."*

**CRITICAL STRUCTURAL INSIGHT (Steelman & Solve!):**
1. Why did the per-vertex $V_5$ integral exceed $(\ln 2)/4$ on the two-$K_6$ + $(K_5 - e)$ witness? Because $V_5$ bore the cost alone while each adjacent $V_6$ vertex carries **huge unused negative surplus slack** (`55001/320000` vs `(\ln 2)/4`, AND $V_6$ vertices in a $K_6 - e$ or $K_6$-attached bridge contribute **2 units of surplus** `2 n_6`!).
2. **Test BOTH pathways honestly (Laws 2, 3, 4):**
   - **Pathway A (Discharging across $V_5$–$V_6$ edges / Coupled $V_5$–$V_6$ Block Potential):** Can an explicit, finite, exact-rational discharging weight $\tau > 0$ transferred from $V_6$ to $V_5$ across every $V_5$–$V_6$ edge (or an exact combined $V_5 \cup V_6$ interpolation / 2-hop block bound) close **ALL** $\{4,5,6\}$ graphs with no $K_6$ component (with $S = n_5 + 2 n_6$ and average degree $\le 4$, OR even unconditionally for all $\{4,5,6\}$ cores with no $K_6$ component)?!
   - **Pathway B (Exact Counterexample / Obstruction Search if Unconditional `{4,5,6}` Fails):** Test whether ANY connected $\{4,5,6\}$ graph (with or without average degree $\le 4$ constraint, i.e., $n_3 + 2 n_2 + 3 n_1 \ge n_5 + 2 n_6$) violates $D_4^4 < 2^S i^4$, OR whether the average-degree $\le 4$ condition (presence of low-degree vertices $V_{\le 3}$) is genuinely needed to close $V_5$–$V_6$!
   - **Also check the reduction from general connected graphs of average degree $\le 4$ down to $\{4,5,6\}$ cores** (are vertices of degree $\ge 7$ already strictly below $(\ln 2)/4$ per surplus unit $d - 4$, or does any $V_5$–$V_{\ge 7}$ seam exist too?).

### Concrete Deliverables (in your current isolated working directory)
1. **`V5_V6_SEAM_THEOREM_AND_ANALYSIS.md`:**
   - Complete mathematical derivation of the $V_5$–$V_6$ discharging / coupled-potential closure (or exact minimal counterexample + sharpened true theorem if unconditional $S = n_5 + 2 n_6$ fails without $V_{\le 3}$!), PLUS an explicit check of how this fits into the full **All-$n$ Connected `k = 4` Taletskii** proof architecture (enumerating every remaining case, if any, with 100% Law-4 honesty!).
2. **`verify_v5v6_seam_exact.py`:**
   - Standalone zero-float exact `fractions.Fraction` / `int` verifier (ZERO bare `assert`s, use explicit `require()`, `PYTHONDONTWRITEBYTECODE=1`) checking:
     - Exact values on the two-$K_6$ + $(K_5-e)$ witness, the 14-vertex witness ($D_4=1732, i=86, S=24$), and an exhaustive family of worst-case $V_5$–$V_6$ bridge/gadget graphs!
     - Exact rational Bernstein / discharging certificate for EVERY $V_5$–$V_6$ local configuration closed!
     - Adversarial negative/fault-injection controls!
     - Verified bit-exact across **`3x R4`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
3. **`SOP27_WHY_PEEL_V5V6_SEAM.md`:** Full `T1`–`T4` recursive Why-Peel.
4. `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS) + compact `FINDINGS.md` (`<=30L`).
