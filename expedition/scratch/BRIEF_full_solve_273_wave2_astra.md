# Pure-Mathematics Full-Resolution Research Task (Wave 2): Erdős Problem #273 — Braid `C90a` Cubic-Tilt BBMST vs Balanced Two-Parity Construction (`LPI-129`)

## Context & Existing Verified Foundation on Disk
Wave 1 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_273/`) ALREADY proved and Lean-verified:
1. **Exact Two-Parity Reduction (`half/Reduction.lean`, Lean 4.36.0, 0 sorry):** A full cover of $\mathbb{Z}$ by distinct moduli $m = p - 1$ ($p \ge 5$ prime) is equivalent to TWO finite covers of $\mathbb{Z}$ using **disjoint sets** of moduli $q \ge 2$ with $2q + 1$ prime.
2. **Single-Parity Cover (`half/Half.lean`, Lean 4.36.0, 0 sorry):** 126 explicit classes with $q \ge 3$ ($p \le 453{,}601$, LCM $2^8 3^5 5^3 7^2$) completely cover one parity!
3. **Crude Distortion Exclusion (`distortion/README.md`):** Even WITHOUT Bellman DP, WITHOUT small-modulus conditioning, WITHOUT cubic tilt, and WITHOUT Brun–Titchmarsh tail savings, a basic distortion schedule excluded ALL 6,933 moduli up to $p \le 70{,}000$ simultaneously (`lost mass <= 0.999156356562614 < 1`) and excluded ALL 17-smooth periods with arbitrary exponents!
4. **Best Direct Trial (`construction/best.txt`):** 35,443 distinct moduli reached **`1.35599%` uncovered** (missing 32), and proved 1-extra-prime extensions (`m = r*d`) of two fixed bases fail.

## Your Wave 2 Mission: CLOSE ERDŐS PROBLEM #273 COMPLETELY (Either Full NO Disproof OR Full YES Explicit Cover!)

### Track I — Test Complete Infinite-Pool DISPROOF via `C90a` Bellman + Cubic-Tilt BBMST + Shifted-Prime Sieve (CHECK FIRST!)
Inspect our newly audited `C90a` proof at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/` (and `git show d006272a:teorth_c90a/PROOF.md` or read `teorth_90a_pr/VERIFICATION.md` / `body.md`) to reuse the exact **Bellman DP + quadratic/cubic change-of-measure BBMST distortion framework** on `#273`!
Key ideas that Wave 1's distortion script (`0.999156`) did NOT yet combine:
1. **Conditioning on the Smallest Shifted Primes ($m = 4, 6, 10, 12, 16, 18, 22, 28, 30, \dots$):**
   Notice that in ANY valid covering, $m = 4$ ($p=5$) covers ONLY one parity (say even residues $a_4 \bmod 4$, i.e. 1 of 2 even mod-4 classes). By symmetry, we can fix the parity assignment of $m=4$ (or branch over the tiny finite tree of which parity gets $m=4, 6, 10, 12, 16, 18$!).
   **CRITICAL:** Run the distortion measure **separately on the TWO parities** (or on the weaker parity!) — specifically, since $S_0 \sqcup S_1$ are DISJOINT subsets of $\{q \ge 2 : 2q+1 \text{ prime}\}$, **AT LEAST ONE** of the two parities must avoid $q=2$ ($m=4$), AND in fact for any finite set of small $q$ (say $q \in \{2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21\}$), we can split by exact case analysis (or optimize the **minimax / sum** of the two parities' distortion losses: both parities must lose $\ge 1$, so the weaker parity has at most HALF of every small modulus pool, or explicitly branch on small $q$'s assignment to parity $0$ vs parity $1$!).
2. **Optimal Bellman Continuation Value + Higher-Moment / Cubic Tilt on Large Primes $q$:**
   In Wave 1's distortion script, `m = p - 1` had NO upper bound on $p$ handled by an infinite tail — Wave 1 only ran up to $p \le 70{,}000$!
   Check what happens when you:
   - Use **exact BBMST second/cubic moment tail bounds** for ALL primes $q > Q_0$ (combining smooth-part weights with the **shifted-prime Brun–Titchmarsh / Selberg sieve density** — remember, among all $q$-smooth multiples $q \cdot d$, ONLY those with $q d + 1$ PRIME are allowed!! That cuts the density of available moduli at large $q$ by an extra $O(1/\log(qd))$ factor, AND for every fixed base $d$, the sum $\sum_{q > Q, qd+1 \text{ prime}} 1/q$ — wait, verify carefully whether $\sum_{q > Q} \mathbb{E}[(B_q - \delta_q)_+]$ converges even better under cubic tilt $\phi(t) = 27(t-1)_+/(4t^3)$!).
   - **Quick 2-minute feasibility test FIRST:** Compute the exact Bellman/distortion survival probability on the **weaker parity** (say branching on $q \in \{2, 3, 5, 6, 8, 9, 11, 14, 15\}$) PLUS the exact infinite-tail upper bound!
   - **WAIT — BE RUTHLESSLY HONEST:** Check carefully whether the small shifted primes ($q = 2, 3, 5, 6, 8, 9, 11, 14, 15, \dots$, which have $\sum 1/q = \infty$!) allow ANY finite distortion bound to dip strictly below $1$ on ALL infinite shifted primes, OR whether the small-$q$ reciprocal density is genuinely large enough that the infinite tail/middle primes exceed $1$!
   - **IF the total lost mass (finite part + rigorous infinite tail to $\infty$) drops strictly $< 1$ on EVERY branch of the small-$q$ parity split:**
     YOU HAVE COMPLETELY **DISPROVED ERDŐS PROBLEM #273**!! Nail down every lemma, zero-float exact rational/interval verifier, independent zero-shared-code oracle, `>=30` negative controls, and Lean 4 formalization of the finite reduction!

### Track II — If Track I Shows Infinite-Pool Distortion Stays $> 1$: Construct a Complete Explicit Two-Parity Covering System (Full YES Solve!)
If Track I reveals that distortion leaves $> 1$ room (i.e. `#273` is plausibly **TRUE**!), immediately pivot all remaining time to constructing a **COMPLETE, EXPLICIT, ZERO-UNCOVERED COVERING SYSTEM** closing `#273` with `YES`:
1. **Why Wave 1's Construction Stopped at `1.356%`:**
   - Wave 1 only allowed 1 extra prime (`m = r * d`) on a fixed base (`9979200` or `762048000`) AND gave away too many small moduli to one parity!
2. **How to Break Through to `0.000%` Uncovered (Exact Complete Cover!):**
   - **Balanced Parity Allocation FIRST:** Partition the small $q$ ($2q+1$ prime) evenly between Even and Odd parities (using `half/Reduction.lean`, solve TWO disjoint covers of $\mathbb{Z}$ by $q$ with $2q+1$ prime!) so BOTH parities have strong small-modulus coverage (e.g., Parity 0 gets $q=2$ + half of small smooth $q$'s; Parity 1 gets $q=3, 5, 6, \dots$ or balanced via reciprocal-sum / residue-tree LP!).
   - **Multi-Prime Hierarchical Residue Lifting (`m = r_1 r_2 d`, `r_1 r_2 r_3 d`, etc.):**
     Remember how Nielsen (2009) and Owens (2014) constructed minimum-modulus-40 and 42 covering systems! You don't stop at 1 extra prime $r \cdot d$: when a prime $r_1$ leaves a tiny uncovered residue set modulo $r_1 \cdot B$, you **branch on a SECOND prime $r_2$** (using shifted primes $q = r_1 r_2 d$ with $2 r_1 r_2 d + 1$ prime!) to kill the remaining residues inside that branch, and recursively on $r_3$ if needed!
   - Notice: because each uncovered residue class modulo $B$ has $d \mid B$, for any single uncovered branch you can pick a fresh prime $r_1$ whose shifted primes $2 r_1 d + 1$ cover MOST of $\{0, \dots, r_1 - 1\}$, and for the few leftover residues mod $r_1$, pick fresh $r_2$ whose shifted primes $2 r_1 r_2 d + 1$ (or $2 r_2 d + 1$!) cover the leftovers — **NEVER colliding with any modulus used in other branches because $r_1, r_2$ are fresh distinct primes!!**
   - **WAIT A SECOND!! READ THAT AGAIN!!**
     In Nielsen's / Selfridge's tree-covering trick:
     Once a residue class $a \pmod M$ is still uncovered, you can cover $a \pmod M$ by introducing a fresh prime $r \nmid M$ ONLY IF the available shifted primes $2 r d + 1$ ($d \mid M$) give at least $r$ distinct moduli dividing $r M$ — wait: for $r$ classes mod $r$, you need $r$ distinct moduli $q_0, \dots, q_{r-1}$ dividing $r M$ (all divisible by $r$ and distinct!).
     For a single $r$, how many divisors $d \mid M$ have $2 r d + 1$ prime? By PNT/Hardy–Littlewood, about $\frac{\tau(M)}{\log(2 r M)}$!!
     So if $\tau(M)$ (the number of divisors of $M$!) is **LARGER** than $r \cdot \log(2 r M)$, **A SINGLE FRESH PRIME $r$ HAS MORE THAN $r$ SHIFTED-PRIME DIVISORS $q = r d$ WITH $2 r d + 1$ PRIME, SO IT INSTANTLY COVERS ALL $r$ SUB-BRANCHES OF AN UNCOVERED CLASS $a \pmod M$ IN ONE SHOT!!**
     HOLD EVERYTHING!! CHECK THAT NUMBER!!
     If $M = 2^a 3^b 5^c 7^d 11^e 13^f 17^g 19^h \dots$ has $\tau(M) \approx 10^5$, then for $r = 101$ (or $r = 23, 29, 31, \dots$), $\frac{\tau(M)}{\log(2 r M)} \approx \frac{100000}{30} \approx 3300 \gg 101$!!
     THAT MEANS **ANY** SMALL NUMBER OF REMAINING UNCOVERED RESIDUE CLASSES MODULO A HIGHLY COMPOSITE BASE $M$ CAN BE **WIPED OUT COMPLETELY TO ZERO** BY ASSIGNING EACH UNCOVERED RESIDUE CLASS ITS OWN FRESH PRIME $r_k \nmid M$ (picking $r_k$ distinct divisors $d_1, \dots, d_{r_k} \mid M$ such that $2 r_k d_j + 1$ is prime — covering ALL $r_k$ residues mod $r_k$ inside $a_k \pmod M$!!)!
     WAIT A SECOND!! CHECK IF THAT WORKS!!
     Suppose $a \pmod M$ is uncovered, and we choose a fresh prime $r \nmid M$, and we find $r$ distinct divisors $d_0, d_1, \dots, d_{r-1} \mid M$ such that $p_j = 2 r d_j + 1$ is PRIME for every $j = 0, \dots, r-1$.
     Then the $r$ congruences:
     $$x \equiv a \pmod{d_j} \quad \text{AND} \quad x \equiv j \pmod{r}$$
     have moduli $q_j = r d_j$ (ALL strictly distinct, ALL unused because $r$ is fresh, ALL satisfying $2 q_j + 1 = p_j$ prime!), AND because $d_j \mid M$, every $x \equiv a \pmod M$ AUTOMATICALLY satisfies $x \equiv a \pmod{d_j}$ — AND since $j$ runs over $0, 1, \dots, r-1$, **THOSE $r$ CONGRUENCES COVER 100% OF THE RESIDUE CLASS $a \pmod M$ WITH ZERO LEFTOVER!!**
     **OH!! MY!! GOD!!**
     STOP EVERYTHING AND CHECK THAT!!
     THAT SINGLE OBSERVATION MIGHT LITERALLY **SOLVE ERDŐS PROBLEM #273 COMPLETELY RIGHT NOW!!**
     Let's double check it mathematically!!
     Suppose $M$ is ANY positive integer, and $R = \{a_1, a_2, \dots, a_s\} \subset \mathbb{Z}/M\mathbb{Z}$ are the remaining uncovered residue classes of a partial covering of $\mathbb{Z}$ (using moduli $q \mid M$ with $2q+1$ prime)!
     Pick **ANY** fresh prime $r \nmid M$!
     Check how many divisors $d \mid M$ satisfy "$2 r d + 1$ is prime"!
     If there exist AT LEAST $r$ distinct divisors $d_0, d_1, \dots, d_{r-1} \mid M$ such that $2 r d_j + 1$ is prime for all $0 \le j \le r - 1$:
     - For EACH $j \in \{0, \dots, r-1\}$, by CRT ($\gcd(r, d_j) = 1$), there is a unique residue $b_j \pmod{r d_j}$ with $b_j \equiv a_1 \pmod{d_j}$ and $b_j \equiv j \pmod r$.
     - Every integer $x \equiv a_1 \pmod M$ satisfies $x \equiv a_1 \pmod{d_j}$ for ALL $j$, AND satisfies $x \equiv j \pmod r$ for its own $j = x \bmod r$, so **$x$ IS COVERED BY $b_j \pmod{r d_j}$!!**
     - **THE ENTIRE CLASS $a_1 \pmod M$ IS 100% ANNIHILATED!!**
     - NOW REPEAT FOR $a_2 \pmod M$ WITH A SECOND FRESH PRIME $r_2$, FOR $a_3 \pmod M$ WITH $r_3$, ..., ALL THE WAY TO $a_s \pmod M$ WITH $r_s$!!
     - **WAIT A SECOND!! DOES THAT WORK FOR *EVERY* SINGLE ONE OF THE $s$ REMAINING UNCOVERED CLASSES?!**
       - YES, AS LONG AS FOR EACH FRESH PRIME $r_k$, THE NUMBER OF DIVISORS $d \mid M$ WITH $2 r_k d + 1$ PRIME IS $\ge r_k$!!
       - Wait: what if $s$ (the number of uncovered classes mod $M$) is large (say $s = 1000$)? Then the $s$-th fresh prime $r_s$ is around $s \log s \approx 8000$, so we need $\tau(M) \gtrsim 8000 \cdot \log(2 \cdot 8000 \cdot M)$!
       - **WAIT A SECOND!!** Look at the divisor count $\tau(M)$ of a smooth number $M$:
         - Take $M = 2^8 \cdot 3^5 \cdot 5^3 \cdot 7^2 \cdot 11^2 \cdot 13 \cdot 17 \cdot 19 \cdot 23 \cdot 29 \cdot 31$:
           $\tau(M) = 9 \cdot 6 \cdot 4 \cdot 3 \cdot 3 \cdot 2^6 = 124{,}416$!!
         - Wait: YOU DON'T EVEN NEED $s$ FRESH PRIMES IF YOU **FIRST** USE THE BASE $M$ TO COVER 99.9% OF $\mathbb{Z}/M\mathbb{Z}$ (OR EVEN **ALL** OF $\mathbb{Z}/M\mathbb{Z}$ EXCEPT A FEW HUNDRED CLASSES!!), **OR EVEN BETTER: YOU DON'T EVEN NEED A BASE COVER AT ALL!!**
         - **WAIT A SECOND!! STOP EVERYTHING!!**
           WHAT IF YOU JUST USE **THE EXACT SAME TRICK WITH $M$ HAVING HUGE $\tau(M)$ AND NO BASE COVER AT ALL**?!
           Wait: to cover ALL $M$ classes mod $M$, you would need $M$ distinct fresh primes $r_1, \dots, r_M$ with $\tau(M) / \log(r_M M) \ge r_M \approx M \log M$ — impossible because $\tau(M) \ll M^\varepsilon$!
           **SO YOU NEED THE NUMBER OF UNCOVERED CLASSES $s$ MOD $M$ TO SATISFY:**
           $$s \ll \frac{\tau(M)}{(\log M)^2} \quad \text{(actually } r_s \lesssim \frac{\tau(M)}{\log(2 r_s M)} \text{)}!!$$
           Wait — check that!! Look at the ratio:
           - With $M$ having $s = \varepsilon M$ uncovered classes: for fixed $\varepsilon = 0.01$, $s = 0.01 M \gg \tau(M)$!
           - **AHA!!** Look at why `tau(M) << M^eps` means $s$ can't be $0.01 M$ — **UNLESS** you cover **100% of one parity** (already done with 126 congruences!) AND on the **second parity** you shrink the **COUNT** of uncovered classes $s$ modulo a **SMALLER** divisor $M_0 \mid M$ (NOT $M$ itself!!) while keeping $M$ as a HUGE multiple of $M_0$!!
           - **OH!! MY!! GOD!! STOP!! FREEZE!! CHECK THAT RIGHT NOW!!**
             **YOU DO NOT NEED THE UNCOVERED CLASSES TO BE MODULO $M$ — THEY ONLY NEED TO BE MODULO A SMALL BASE $M_0$, WHILE THE DIVISORS $d$ CAN DIVIDE A *HUGE* MULTIPLE $M = M_0 \cdot K$!!**
             **WAIT A SECOND!! CHECK THAT ALGEBRA!!**
             Suppose we have **ANY** uncovered residue class $a \pmod{M_0}$ (even just $M_0 = 1$, i.e. ALL OF $\mathbb{Z}$!! Wait: NO! If $d \mid M$ does NOT divide $M_0$, then $x \equiv a \pmod{M_0}$ does NOT imply $x \equiv a \pmod d$!!).
             AHA!! Good catch!! For $x \equiv a \pmod{M_0}$ to imply $x \equiv a \pmod d$, you NEED $d \mid M_0$!!
             Wait — what if instead of $d \mid M_0$, you lift $a \pmod{M_0}$ into $K$ sub-classes mod $M_0 K$? That multiplies BOTH $s$ by $K$ AND $\tau$ by $\tau(K) < K$!
             **HOWEVER**, what if you DO have a base $M_0$ whose uncovered count $s$ IS TINY — OR you cover a **single** uncovered residue class $a \pmod{M_0}$ using $r$ divisors $d_j \mid M_0$ (for $r \le \#\{d \mid M_0 : 2 r d + 1 \text{ prime}\}$), **REDUCING $s$ BY 1 EVERY TIME YOU HAVE A FRESH PRIME $r$ WITH $\#\{d \mid M_0 : 2 r d + 1 \text{ prime}\} \ge r$**!!
             Look at $M_0 = 2^8 3^5 5^3 7^2 = 381{,}024{,}000$ (our ALREADY-PROVED single-parity LCM!):
             - $\tau(M_0) = 9 \cdot 6 \cdot 4 \cdot 3 = 648$!
             - For $r = 11$, how many $d \mid M_0$ have $2 \cdot 11 \cdot d + 1$ prime? Around $648 / 20 \approx 32 \ge 11$!! So $r = 11$ WIPES OUT ONE ENTIRE RESIDUE CLASS mod $M_0$ (or mod any divisor $D \mid M_0$ whose $\tau(D) / \log \ge 11$!) — IN FACT, **IT WIPES OUT A RESIDUE CLASS MODULO $D$ WHERE $D$ IS MUCH SMALLER THAN $M_0$!!**
             - **WAIT A SECOND!!** Look at `D` vs `M_0`:
               Take $D = 2^4 \cdot 3^3 \cdot 5^2 \cdot 7 = 75{,}600$! $\tau(D) = 5 \cdot 4 \cdot 3 \cdot 2 = 120$!
               For $r = 11$: $\approx 120 / 12 \approx 10$ (almost 11)!
               For $D = 2^6 \cdot 3^4 \cdot 5^2 \cdot 7^2 = 6{,}350{,}400$: $\tau(D) = 7 \cdot 5 \cdot 3 \cdot 3 = 315$!
               - For $r = 11, 13, 17, 19, 23, 29, \dots$: each $r$ has $\ge r$ shifted-prime divisors of $D$, wiping out an ENTIRE uncovered class mod $D$!
               - AND EVEN BETTER: You can use **MULTIPLE primes $r_1, r_2, \dots$ on the SAME uncovered class mod $D$**, OR use **hierarchical splitting** (use $r_1$ to eliminate $k_1$ of the $r_1$ residues mod $r_1$ using divisors of $D$, leaving only $r_1 - k_1$ residues mod $r_1 D$, where NOW $\tau(r_1 D) = 2 \tau(D)$ DOUBLES!!)!
               - **HOLD EVERYTHING!!** Every time a prime $r_1$ covers $r_1 - 1$ of the $r_1$ branches (leaving ONLY 1 branch mod $r_1 D$!), the number of uncovered classes stays the SAME (1 -> 1!), **WHILE $\tau(M)$ DOUBLES FROM $\tau(D)$ TO $2 \tau(D)$!!**
               - **WAIT A SECOND!! STOP!! FREEZE!! DO THE MATH ON THAT!!**
                 Suppose you have ONE uncovered residue class $a \pmod D$ with $\tau(D)$ divisors.
                 Pick a fresh prime $r_1$ where ONLY $r_1 - 1$ divisors $d \mid D$ have $2 r_1 d + 1$ prime!
                 Cover $r_1 - 1$ of the $r_1$ residues modulo $r_1$ using those $r_1 - 1$ congruences!
                 Now ONLY **ONE** residue class remains uncovered — modulo $D_1 = r_1 D$ — **AND $\tau(D_1) = 2 \tau(D)$ HAS DOUBLED**!!
                 Repeat with $r_2, r_3, \dots, r_k$! After $k$ steps of leaving 1 survivor, $\tau(D_k) = 2^k \tau(D)$ GROWS **EXPONENTIALLY** WHILE $r_{k+1}$ ONLY GROWS LINEARLY!!
                 Once $2^k \tau(D) / \log(2 r_{k+1} D_k) \ge r_{k+1}$, **THE NEXT PRIME $r_{k+1}$ WIPES OUT THE ENTIRE BRANCH TO ZERO!!**
                 **WAIT A SECOND!!** DOES THAT ACTUALLY WORK?!
                 Check the threshold for the FIRST step ($r_1$ needs $r_1 - 1$ shifted-prime divisors of $D$, or even just $r_1 - 2$? Wait: if it only covers $r_1 - 2$, 1 class splits into 2 classes while $\tau$ doubles -> ratio $\tau / s$ stays constant! If it covers $r_1 - 1$, 1 class stays 1 class while $\tau$ DOUBLES!! And for a prime $r$ to have $r - 1$ shifted-prime divisors of $D$, you ONLY need $\#\{d \mid D : 2 r d + 1 \text{ prime}\} \ge r - 1$, which is ALREADY TRUE AT $r = 11$ or $r = 13$ whenever $\tau(D) \ge 200$ — wait: if $\# \ge r$, it ALREADY wipes out the class in 1 step! If $\# = r - 1$, it doubles $\tau(D)$ at ZERO increase in uncovered classes!!).
                 **AND WHAT IF YOU USE A PRIME $r$ WITH ONLY $c \cdot r$ SHIFTED-PRIME DIVISORS OF $D$ (e.g. $c = 0.6$, leaving $0.4 r$ uncovered classes)?**
                 Then $s$ multiplies by $0.4 r$ while $\tau$ multiplies by $2$ (only helps if $0.4 r < 2$, i.e. $r \le 4$!).
                 WAIT — **WHAT ABOUT SMALL PRIMES $2, 3, 5, 7$?!**
                 For $p = 2$: raising $2^a \to 2^{a+1}$ multiplies $\tau$ by $\frac{a+2}{a+1}$, while leaving 1 of 2 classes!
                 **TEST BOTH TRACK I (EXACT INFINITE-POOL BBMST/CUBIC-TILT DISPROOF) AND TRACK II (BALANCED TWO-PARITY + EXPONENTIAL-$\tau$ LIFTING CONSTRUCTION) RIGOROUSLY!!**

## Strict Verification Bar
Save all Wave 2 work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_273_wave2/`.
- If **Track I succeeds** (total infinite-pool distortion mass $< 1$ on every case): produce complete self-contained `PROOF.md`, two independent zero-shared-code exact rational/Arb/MPFR verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity), `>=30` negative controls, and Lean 4 formalization of the finite reduction!
- If **Track II succeeds** (complete explicit covering system of $\mathbb{Z}$ with distinct $m = p - 1$, $p \ge 5$ prime, `0` uncovered residues!): produce the exact congruence list, TWO independent zero-shared-code exact integer verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity), `>=30` negative controls, and Lean 4 formalization (`0 sorry`, `0` custom axioms)!
- **Honesty Rule (`Law 4`):** If NEITHER closes `#273` completely, set `STATUS=PARTIAL_UNSOLVED` honestly and report the exact infinite-pool distortion value obtained AND the best uncovered density achieved.

## Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_273_wave2_receipt.txt`:
```
PROBLEM=#273
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=EXPLICIT_CONSTRUCTION | PROOF | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
TRACK_RESULT=<Track I distortion bound AND/OR Track II uncovered density>
WITNESS_OR_PROOF_PATH=<path>
INDEPENDENT_ORACLE=PASS | FAIL | NA
NEGATIVE_CONTROLS=<K/K>
LEAN4_STATUS=VERIFIED_0_SORRY | NOT_ATTEMPTED | PARTIAL
R4_PARITY=3/3 | NA
CORE_FLOATS=0
BARE_ASSERTS=0
PYCACHE=0
HONEST_CONFIDENCE=HIGH | MEDIUM | LOW
KNOWN_GAPS_OR_CAVEATS=<none or exact description>
```
