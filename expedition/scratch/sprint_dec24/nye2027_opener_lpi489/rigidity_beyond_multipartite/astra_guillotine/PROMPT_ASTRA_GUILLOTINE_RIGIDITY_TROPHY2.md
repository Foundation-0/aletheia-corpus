# Independent Cross-Family Adversarial Guillotine & Proof Audit: Almost-Complete Multipartite Global Rigidity & Odd-Rank Hendrickson CEs

You are an **independent GPT-6.3-Astra ULTRA adversarial referee** auditing Gemini-4-Neon's candidate 2027 Trophy PR #2/3 discovery in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/rigidity_beyond_multipartite/NEON_RIGIDITY_TROPHY2_PROBE.md`

## Mission (Zero Shared Code — Try Ruthlessly to Break Both Theorems!)
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/rigidity_beyond_multipartite/astra_guillotine/` (mkdir -p).
Read `NEON_RIGIDITY_TROPHY2_PROBE.md` carefully (do NOT copy any C/Python helper code from the parent folder!). Write your own standalone compiled C (`gcc -O3`) / exact Python oracle (`astra_guillotine_rigidity2.py` / `.c`, zero GPU, <= 3 min) to independently torture-test BOTH claimed `N2` theorems:

1. **Claim (A) — Almost-Complete Multipartite $K_{n_1,\dots,n_k}-e$ (and $-M_{\binom{b}{2}}$) Exact $(s,\rho)$ & Global Rigidity Law for ALL $k \ge 2, d \ge 1$:**
   - Independently build generic rigidity matrices $R_d(G)$ & equilibrium-stress matrices $\Omega(G)$ over 2 large primes ($p_1 = 10^9+7, p_2 = 10^9+9$) — NO shortcuts, true generic placements in $\mathbb{F}_p^d$!
   - **Actively hunt for counterexamples** to Neon's closed-form $(s,\rho)$ formula and global rigidity classification across:
     - $k=2, 3, 4, 5$ parts, $d = 1..15$, edge deleted between smallest-pair, largest-pair, equal-size parts, and co-isotropic cliff boundaries ($b=1, 2, 3$)!
     - Check whether the $\binom{b}{2}$-edge avalanche law for $-M_{\binom{b}{2}}$ fails for $b=3, 4$ or non-matching edge removals!
     - Check exact **proof completeness** AND prior art (`N0`/`N1`/`N2` against Connelly-Gortler-Theran 2021, Jordán 2022, Gortler-Healy-Thurston 2010, Jackson-Jordán, Bolker-Roth 1980)!
2. **Claim (B) — Direct-Sum Superposition Odd-Rank Hendrickson Counterexamples $K_{n_1(+K_{r_1}), n_2(+K_{r_2})}$ ($\rho \in \{3, 5, 7, 9, \dots\}$):**
   - Independently verify via exact direct $R_d$ and equilibrium-stress matrix rank over TWO independent large primes that $K_{8(+K_3), 8(+K_5)}$ in $\mathbb{R}^6$ (and the Diophantine family $(r_1-c-1)(r_2-c-1) = 1+b_1+b_2$, $r_1+r_2 = d+1+c$, $d \ge 6$) truly is:
     (i) **generically rigid** in $\mathbb{R}^d$,
     (ii) **$(d+1)$-connected** AND **redundantly rigid (`0` coloops)** — verify EVERY single edge removal preserves generic rigidity!, AND
     (iii) **NOT globally rigid** with exact **ODD** maximum equilibrium stress rank $\rho = 2b_1 + c \in \{3, 5, 7, 9\}$ (< $N - d - 1$)!
   - Check carefully whether ANY hidden coloop, failure of $(d+1)$-connectivity, or prior-art overlap (Connelly 1991, Frank-Jiang 2011, Jordán 2021, Garamvölgyi-Jordán) invalidates `N2`!

## Deliverable (Strict, <= 95 lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/rigidity_beyond_multipartite/astra_guillotine/ASTRA_GUILLOTINE_RIGIDITY_TROPHY2.md` starting with:
- Per-claim Verdicts (`SURVIVED_ESCALATE_MATH0_PR` / `FIX_NEEDED_COUNTEREXAMPLE` / `KILLED_PRIOR_ART`) and honest novelty (`N0`/`N1`/`N2`),
- Independent oracle command, SHA-256, and exact torture-test table (total cases, `0` failures or exact minimal counterexample!),
- Exact referee polish notes needed before Phase-2 Lean 4 formalization!
