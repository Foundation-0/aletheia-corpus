# Frontier Trio Round 2 (Astra 6.3 Adversarial Verifier & Obstruction Mapper): Attack & Sharpen Neon's 4 Quotient-Congruence & Dual-Certifiability Theorems

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/round2_astra`.
This is 100% pure mathematics & adversarial verification (NO ML training/quant/RL code — strictly pure combinatorics, directed graphs, linear/nuclear-norm optimization, order theory, formal logic).

## Context (Read In Full!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/FINDINGS.md`, `ROUND1_NEON_BLUEPRINT.md`, and `verify_round1_witnesses.py` from Round 1 (`@trio-explorer`, Neon XHigh).

## Your Exact Role in the Frontier Trio (Adversarial Verifier & Obstruction Mapper)
Be RUTHLESS, HONEST, and SURGICAL (Laws 2, 3, 4, 5 & SOP-27 T1-T4!). Do NOT cheerlead Round 1 — TRY TO BREAK EVERY SINGLE THEOREM WITH MINIMAL COUNTEREXAMPLES, THEN REPAIR AND SHARPEN THE SURVIVORS FOR ROUND 3 (`Opus 5.6` Lean 4 Formalization)!

Attack ALL FOUR theorems from `ROUND1_NEON_BLUEPRINT.md`:
1. **Attack Theorem 1 (Sign-Graded Quotient Soundness, Opfibration Reflection & `(L,R)`-Cooldown):**
   - Test `T1A` (naive lax `min`-quotient unsoundness at $L=1$) and `Q_pm` repair: does `Q_pm` fail on any subtle multigraph edge case (zero-weight edges, self-loops, non-deterministic negative-zero-positive sequences, $L=0$)?
   - Test `T1B` (finite-fiber opfibration reflection): is `finite-fiber` strictly necessary (exact minimal infinite-fiber counterexample beyond Collatz?), and is weight-preservation required on ALL edges or only up to a bounded fiber coboundary?
   - Test `T1C` (`(L,R)`-cooldown over any ordered abelian group $K$: feasible iff $Lr \le Rd$): test neutral-0 laundering, non-Archimedean ordered groups (e.g. $\mathbb{Z}^2$ lex!), exact tightness of `phi`, and verify whether this is genuinely a clean Lean-4-core theorem!
2. **Attack Theorem 2 (Tight-Cut Quotient DAG $G/T$ & Universal `{1, 2, ∞}` Error-Bound Dichotomy — HIGHEST-VALUE `N1`/`N2` CANDIDATE!!):**
   - **CRITICAL CHECK:** Neon claims EVERY connected tight rank-1 completion/transport mask ($m \ge 2$) has **EXACT Hölder error-bound exponent $\gamma^* = 2$** (singularity degree $\le 1$ REGARDLESS of chain depth $m$!!), proved via zero-square-root algebra $\|X - M\|_F^2 \le 4(1 + D^2)^2 (\delta/f_{\min} + \delta^2/f_{\min}^2)$ and attained via $\|M - \varepsilon H_I\|_*^2 = 1 + \varepsilon^2$!
   - **TRY TO BREAK THIS!!**
     - Test non-square $p \times q$ masks, non-uniform marginals $(a, b)$, rank-1 matrices with arbitrary positive entries $M = u v^\top$, AND chains of depth $m = 3, 4, 5$! Does $\gamma^* = 2$ REALLY stay $2$ at chain depth $m=3, 4, 5$, OR does a higher singularity degree ($\gamma^* = 4$ or $2^{m-1}$) hide on non-uniform marginals or asymmetric perturbations?!
     - Audit EVERY step of Neon's zero-sqrt global lower-bound algebra `4(1+D^2)^2(...)` for hidden assumptions (positivity, spectral norm vs Frobenius vs nuclear norm, rank-1 vs higher rank $r \ge 2$!).
     - **Law-4 Prior-Art Check (`N0`/`N1`/`N2`):** How does this compare against Drusvyatskiy–Li–Wolkowicz (2017) / Sturm (2000) facial reduction & singularity degree for nuclear-norm / SDP error bounds, and Birkhoff / Dulmage–Mendelsohn tight-cut decompositions? Be 100% honest about what is classical (`N0`) vs genuinely new (`N1`/`N2`)!
3. **Attack Theorem 3 (3-Way Homological Separation — Feedback Arc Set over Positive Simple Cycles):**
   - Test Neon's claim that transition deletion $\Gamma \setminus D$ restores potential feasibility iff $D$ hits every positive-drift simple cycle: check edge cases (zero-weight cycles, self-loops, disconnected components, bounded-excursion $L$-cycles vs ordinary cycles!). Is there an exact **$L$-Excursion Feedback Arc Set** version where you only need to hit positive simple cycles of length $\le (L+1)|V|$?!
4. **Attack Theorem 4 (Split-Boundary Non-Congruence):**
   - Verify Neon's audit of Wave 1C's `A18` and test whether the 2-bit split-boundary obstruction holds at higher Markov orders ($k=2, 3$) or collapses when memory increases!

## Independent Verification (Zero-Shared-Code R4 Oracle!)
Write an independent exact-$\mathbb{Q}$/$\mathbb{Z}$ Python adversarial stress-tester `adversarial_round2_oracle.py` (0 shared code with Neon's `verify_round1_witnesses.py`, 3 R4 modes `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) that tries to break EVERY claim above across hundreds of adversarial instances (incl. $m=3,4,5$ tight-cut chains, non-uniform rank-1 targets, rank-2 tests, non-Archimedean ordered groups, zero-edge laundering)!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/round2_astra/`)
1. `ROUND2_ASTRA_ADVERSARIAL_VERDICT.md` (Full surgical verdict per theorem: SURVIVED / REPAIRED / KILLED, exact counterexamples found, Law-4 N0/N1/N2 assessment, and EXACT battle-tested theorem specs + Lean 4 module blueprint ready for Round 3 `Opus 5.6`!).
2. `adversarial_round2_oracle.py` (3-mode R4 verified, zero bare `assert`s).
3. `SUMMARY_ROUND2.md` (STRICTLY <=25 lines: exact verdict table for Thm 1-4, counterexamples/repairs, Law-4 novelty tag, exact Lean 4 spec handoff for Opus 5.6 Round 3, R4 stdout SHA-256).
