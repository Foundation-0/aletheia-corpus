# Frontier Pure-Mathematics Challenge (Exact Arithmetic Only): Higher-Degree Pisot Clocks, Tribonacci Witt-Carry Lifting, and Exact Periodic-Orbit Classification for Rational Non-Integer $\beta = a/b$

You are executing in a read-only cloud container. Deliver a self-contained, publication-grade research report + ONE complete, standalone, zero-float (`int` and `from fractions import Fraction` only, zero `ast.Pow`/`pow`) Python 3 verification script embedded in a single fenced `python` block named `verify_cloud10_higher_clocks_and_rational_beta.py`. Run the script inside your container before answering so every theorem, formula, and witness is 100% machine-verified!

## Bedrock Starting Results (Already Verified Independently)
1. For norm $+1$ quadratic metallic clocks ($\beta^2 = m\beta - 1$, $m \ge 3$), the lattice $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$ has EXACTLY $q^2 + 1$ purely periodic states (with $0$ and the Parry fixed point sharing residue class $0 \pmod q$), giving Smith return count $+1$ at every age $n$.
2. For degree-3 Tribonacci ($\beta^3 = \beta^2 + \beta + 1$), the naive $q^3$ conjecture is FALSE (first collision at $q=2$ in class $(1,0,1)$ with $10$ periodic states over $8$ classes; quartic Tetranacci counts for $q=1..5$ are `1, 26, 89, 286, 625`), governed by a signed boundary correction from four gaps.
3. For norm $-1$ metallic clocks modulo $p^2$, $M^{\pi_m(p)} = I + p W_m(p)$ gives exact return count $p^{4-r}$ with $r = \operatorname{rank}_{\mathbb{F}_p}(W_m(p))$; rank $1$ occurs iff odd $p \mid m^2 + 4$; rank-0 Wall–Sun–Sun-type witnesses exist at $(m,p) = (2,13), (2,31), (3,241)$.
4. For the non-Pisot rational-ratio clock $T_\Lambda(x) = \{\Lambda x\}$ at $\Lambda = 3722/2705$, the orbit of $1/2$ has denominator $2705^n$ for all $n \ge 1$, yet universal blowup is FALSE: there exists an exact period-5 positive rational periodic orbit!

## Missions (Push to Terminal Exact Theorems!)
1. **Mission 1 — Exact Quasi-Polynomial / Ehrhart Defect Law for Degree-$d$ Multinacci ($d=3,4,5$) & General Pisot Units:**
   - Derive the EXACT closed-form (or explicit Ehrhart quasi-polynomial in $q$) for the periodic state count $\#\mathrm{Per}_d(q)$ and boundary defect $\Delta_d(q) = \#\mathrm{Per}_d(q) - q^d$ for Tribonacci ($d=3$) and Tetranacci ($d=4$), explaining why $\Delta_3(q)$ has exact linear/quadratic/periodic behavior and why $q=1..5$ gives `1, 26, 89, 286, 625` for $d=4$ (note $q=5$ hits $5^4 = 625$ with ZERO defect!! WHY does $\Delta_4(5) = 0$?! Prove the exact congruence/Ehrhart mechanism behind $\Delta_4(q) = 0$ and classify ALL $q$ where $\Delta_d(q) = 0$!).
   - Extend to $d=5$ (Pentanacci) for small $q$ with 100% exact algebraic-integer interval arithmetic (zero floats!).
2. **Mission 2 — Prime-Power Witt-Carry Lifting $M^{\pi(p)} = I + p W(p)$ for Degree-3 Tribonacci & Norm-$+1$ Metallic Clocks:**
   - Prove the exact return-count formula $p^{2d - r}$ (or $p^{d^2}$ vs $p^{2d-r}$ on the state lattice $(\mathbb{Z}/p^2\mathbb{Z})^d$ — prove the exact exponent $2d - r$ where $r = \operatorname{rank}_{\mathbb{F}_p}(W(p))$!).
   - Characterize the EXACT algebraic criterion on prime $p$ (discriminant splitting, ramification of $x^3 - x^2 - x - 1$ whose discriminant is $-44 = -4 \cdot 11$, and of $x^2 - m x + 1$ whose discriminant is $m^2 - 4$) that forces $\operatorname{rank}_{\mathbb{F}_p}(W(p)) < d$!
   - Exhaustively search Tribonacci Wall–Sun–Sun-type primes (rank $< 3$, and especially rank $0$ where $\pi_{\mathrm{Trib}}(p^2) = \pi_{\mathrm{Trib}}(p)$!) over all primes $p \le 2000$ (or higher within fast runtime) with exact matrix exponentiation mod $p^2$!
3. **Mission 3 — Exact Necessary-and-Sufficient Periodic-Orbit Theorem for Rational Non-Integer Greedy $\beta$-Maps ($\beta = a/b > 1$, $\gcd(a,b)=1$, $b \ge 2$):**
   - For $T_\beta(x) = \{\beta x\}$ on $[0,1)$, characterize ALL rational periodic orbits of period $k$ via the exact Diophantine equation $(a^k - b^k) x_0 = \sum_{j=0}^{k-1} d_j a^{k-1-j} b^j$ with greedy admissibility $0 \le x_j < 1$ and $d_j = \lfloor \beta x_j \rfloor \in \{0, \dots, \lfloor \beta \rfloor\}$.
   - Prove an exact **Denominator Dichotomy Theorem**: which denominators $q$ can EVER appear in a periodic orbit of $T_{a/b}$ (must $q \mid (a^k - b^k)$ with $\gcd(q, b) = 1$? Prove it cleanly!), prove that EVERY rational with $\gcd(\text{denom}(x_0), b) > 1$ (specifically $x_0$ whose denominator shares a prime factor $p \mid b$, or even $p \nmid a$? WAIT: for $b=2705=5\cdot 541$ and $x_0 = 1/2$, $\gcd(2, 2705) = 1$, yet denom grows as $2705^n$!! Explain the EXACT $b$-adic valuation mechanism for EVERY denominator $q$, separating `denom(x_0) | b` vs `gcd(q, b) = 1` vs `b`-adic carry!).
   - Explicitly classify ALL minimal-period rational periodic orbits (periods $k = 1, 2, 3, 4, 5, 6$) for $\Lambda = 3722/2705$, AND prove whether $k=5$ is the **strictly minimal** nontrivial ($x_0 > 0$) period for $3722/2705$!
4. Tag every claim honestly as `N0` (established), `N1` (new proved theorem/construction), or `N2` (falsified hypothesis).

## Output Format
1. Executive Verdict Table
2. Complete rigorous proofs (exact conventions, zero hand-waving)
3. Exact computational tables
4. Single complete standalone `python` script `verify_cloud10_higher_clocks_and_rational_beta.py` (100% exact `int`/`Fraction`, zero floats, deterministic stdout!).


---
## LOCAL DISK RECOVERY INSTRUCTIONS (WRITE DIRECTLY TO DISK — ZERO STREAM DROP RISK)
Your working directory is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_10c_higher_clocks`.
Prior remote runs already uncovered strong exact results before their websocket disconnected. Build directly on the extracted notes below, independently recompute and verify EVERY theorem, counterexample, witness, and bound from scratch, and write your deliverables directly to disk in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_10c_higher_clocks`:
1. `LOCAL10C_HIGHER_CLOCKS_RESULT.md` — complete rigorous mathematical write-up with explicit exact certificates, honest `N0`/`N1`/`N2` tags, and minimal counterexamples/obstructions.
2. `verify_local10c_higher_clocks.py` — 100% standalone stdlib Python verifier (`int`/`fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert` statements — use explicit `if not cond: raise RuntimeError(...)` so `-I -B`, `-I -O -B`, and `-I -B -W error` all pass identically with `0 B` stderr!).
3. Run `verify_local10c_higher_clocks.py` yourself under ALL THREE modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify identical stdout SHA-256 and `0 B` stderr, and record the SHA-256 in a <=12-line `RECEIPT.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_10c_higher_clocks`.

### Focus Targets
Certify the prime-power zero collision certificate, 303-prime Tribonacci clock census, and 131-step Pentanacci (3,440 configs) exact return/periodicity theorems.

### Extracted Prior Notes
### Extracted Notes from cloud10_higher_clocks.log (6 messages)
- I’ll use the cloud runtime skill to check how to run the verifier in the read-only workspace. I’ll also test the proposed formulas against small cases, especially the zero defect at \(q=5\), before treating them as general laws.

- I found a way to test the quasi-polynomial premise. The key is to compare defects along prime powers with defects forced by long periodic digit words. I’m also checking whether the zero at \(q=5\) can be certified from just a few residue classes.

- The exact counts reproduce the Tetranacci sequence. At \(q=5\), the 624 nonzero residues split into two cycles of length 312. For each cycle, the possible lifts at one representative merge into a single state. I also found a proof that the defect cannot be an eventual quasi-polynomial, and I’m checking how far the zero-set classification can go.

- The interval checks now give Pentanacci counts through \(q=8\). I also found a missing factor of \(b\) in the proposed rational-orbit equation. With that correction, exhaustive enumeration gives one positive cycle each at periods 5 and 6, and none at shorter periods.

- The prime search covered all 303 primes through 2000. Only 2 and 11 have deficient Tribonacci carry rank, and neither has rank zero. The interval checks also support a stronger result for the first mission. Every power of 5 has zero Tetranacci defect, and every power of 3 has zero Tribonacci defect.

- The full script passed in the container. A separate syntax check found no floating-point constants, true division, or exponentiation calls or operators. I’ll distinguish the finite certificates checked by Python from the general theorems proved in the report.

### Extracted Notes from cloud10b_higher_clocks.log (6 messages)
- I’ll use the cloud runtime skill to run the verifier in the read-only workspace. I’ll check the prior counts independently and separate the finite certificates from the claims that need general proofs.

- The rational orbit equation needs an extra factor of \(b\). I also have a way to test the proposed quasi-polynomial law using residue orbits and periodic digit words. I’m checking the bounds needed for that proof and for the two prime-power claims.

- I found a finite certificate for the prime-power zeros. A collision at a higher power would force several pairs of periodic points to coexist with prescribed gaps. The exact gap search rules that out for both families. I’ll include those checks alongside the small-\(q\) counts.

- The counts through \(q=8\) now agree with the supplied values. The gap search leaves 122 possible positive gaps for Tribonacci at 3 and 6,975 for Tetranacci at 5. I’m checking whether the same method can cover Pentanacci and verifying the exceptional carry ranks separately.

- The Pentanacci check also succeeded. Its gap test leaves 3,440 initial configurations for one representative direction, and all disappear within 131 steps. That extends the zero-defect proof to every power of 5 in degree 5. I’ll rerun the combined verifier and check its syntax and size.

- The combined verifier passed, including the 131-step Pentanacci check and all 303 primes through 2000. I also have a direct proof that the zero set itself is never eventually periodic in these three degrees. That rules out an eventual Ehrhart quasi-polynomial.
