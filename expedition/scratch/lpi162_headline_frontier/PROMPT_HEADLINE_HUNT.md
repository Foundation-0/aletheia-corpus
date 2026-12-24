You are conducting a frontier **Headline Open Problem Hunt** (`LPI-162`) using our verified `abc` number theory and derived Master Theorems. Complete in <= 420 seconds and **write deliverables BEFORE doing any long build/computation** (DO NOT run `lake build` or slow scripts!).

## Goal
Find the **biggest headline open problems in mathematics** that we are **uniquely positioned to crack open RIGHT NOW** (and formalize cleanly in Lean 4 or exact rational verification) because of:
1. Our work on `lsernau/abc-lean` (effective `abc`, sharpened constants, Strassen duality `rel_of_forall_lt` + Cantor diagonalization + `HasFullNorm` + Universal Curvature-Rigidity Master Theorems),
2. Our `Foundation-0/math0`, `Foundation-0/incentre-lattices`, `Foundation-0/continuum` verified theorems,
3. Our `LPI-161` audit of `SelbergZerosFull.lean` (`2612.03876v1`: analytic Selberg axioms are insufficient for GRH without arithmetic discreteness).

## Step 1 — Ground in Exact Verified Local Arsenal (Fast Reads Only, <= 90s)
Inspect (via `ls` and targeted reads of summaries/headers — do NOT get bogged down reading thousands of lines):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/` (discover exact verified Lean theorem statements, exact constants/exponents actually proved in `abc-lean` and in our derived Master Theorems & universal curvature-rigidity writeups!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/SOP27_WHY_PEEL_LPI161.md`
- Recent `Foundation-0/math0` commits (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 log -n 25 --oneline`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (tail/relevant sections).

**MANDATORY LAW-3 / LAW-4 RIGOR CHECK:**
First state in 1 crisp table **WHAT IS ACTUALLY PROVED** in `lsernau/abc-lean` and our derived Master Theorems — including:
- Exact statement & exponent/constant of `abc` proved in `lsernau/abc-lean` (is it effective $c < K(\varepsilon)\operatorname{rad}(abc)^{1+\varepsilon}$ with explicit $K(\varepsilon)$, or ineffective, or polynomial/function-field, or conditional on anything? Check the ACTUAL Lean theorem statement on disk!).
- What exact Master Theorems / Universal Curvature-Rigidity theorems we ALREADY proved or derived on disk, and which ones are unconditional vs conditional on `abc-lean`.

## Step 2 — Apply `SOP-27` Future-Back Inversion & 4-Test False-Bedrock Sieve to "Assumed Impossible" Headline Walls
Challenge every assumption of "impossible": stand in 2027 after effective `abc` + Universal Curvature-Rigidity + Strassen-Cantor duality have reshaped number theory, and look back at **what famous open problems fall IMMEDIATELY or with 1–3 clean bridge lemmas**.

Explicitly evaluate AND rank the highest-prestige candidates (add better ones if you see sharper kills!):
1. **Infinitely Many Non-Wieferich Primes** (Silverman 1988: `abc` $\implies$ $\gg \log x$ non-Wieferich primes in any base $a \ge 2$! Open since 1909! Can we prove it completely in Lean 4 on top of `abc-lean`, with an explicit constant/density?)
2. **Brocard's Problem ($n! + 1 = m^2$)** (Overholt 1993: weak `abc` $\implies$ finitely many solutions! Open since 1876! With EXPLICIT `abc`, what explicit finite bound $n \le N_0$ falls out — and can we prove finiteness + explicit $N_0$ in Lean 4?)
3. **Generalized Fermat / Fermat–Catalan / Beal Conjecture ($x^p + y^q = z^r$, $1/p + 1/q + 1/r < 1$) & Asymptotic FLT** (Explicit finite threshold on exponents or total solutions from explicit `abc`, Lean 4 formalizable!)
4. **Pillai's Conjecture ($a^x - b^y = c$ has finitely many solutions) & Hall's Conjecture ($|x^3 - y^2| \ge C(\varepsilon) x^{1/2-\varepsilon}$) & Szpiro's Conjecture** (Explicit effective versions from explicit `abc`!)
5. **Granville's Squarefree Values of Polynomials (`abc` $\implies$ infinitely many squarefree values of separable $f \in \mathbb{Z}[x]$ of degree $\ge 4$ — completely open unconditionally!)**
6. **Erdős–Woods Conjecture / Erdős–Moser ($1^k+\dots+(m-1)^k=m^k$) / Erdős–Selfridge / Perfect powers in arithmetic progressions / Erdős open problems (`#397`, `#686`, `#977`, `#195`, `#243`, etc.)**
7. **Effective Mordell (Elkies 1991: `abc` $\implies$ effective Faltings!) & Effective Roth / Explicit S-unit bounds**
8. **Universal Curvature-Rigidity Separation Theorem (UNCONDITIONAL, independent of `abc`!):** Using Henriksson's Lean-4 `SelbergZerosFull.lean` + our `HasFullNorm` / CAT(0) / Strassen-Cantor Master Theorem, formally prove the exact sharp boundary separating arithmetic $L$-functions from continuous-parameter Selberg counterexamples!
9. **Any hidden "Master Theorem Direct Knockouts"** (e.g., applying Strassen duality `rel_of_forall_lt` + Cantor diagonalization + `HasFullNorm` / CAT(0) thin-cycle geometry directly to a classic open problem in analytic NT, additive combinatorics, or spectral geometry!).

## Step 3 — Write Deliverables (Write Early, Clean & Actionable for Immediate Wave-2 Solvers!)
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/hunt/REPORT_HEADLINE_HUNT.md`:
   - Exact verified inventory of `abc-lean` & our Master Theorems (with exact file paths & theorem names).
   - Honest Law-4 audit of dependencies & caveats (if `abc-lean` has any specific constant/form, state it verbatim!).
   - Detailed **Top 7 Ranked Headline Problems**, each with:
     * Community prestige & history ("why everyone thought it was unreachable"),
     * Exact proof blueprint / lemma DAG (every bridge lemma stated precisely!),
     * Exact Lean 4 formalization path & estimated effort,
     * Potential pitfalls / `SOP-25` checks (e.g., does Overholt/Silverman need *effective* `abc` or *any* $\varepsilon < 1$ `abc`? Check exact exponent thresholds!).
   - Concrete **Wave-2 Parallel Strike Plan** (Top 3–4 targets to attack IMMEDIATELY in parallel).
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/hunt/SUMMARY_HEADLINE_HUNT.md` (**STRICTLY <= 30 lines**):
   - 2-line exact verified statement of `abc-lean` & our Master Theorems on disk.
   - Ranked Top 5 Headline Targets with exact proof path, exponent/constant feasibility, Lean 4 readiness, and Law-4 dependency tag (`UNCONDITIONAL` vs `VIA_ABC_LEAN`).
   - Exact recommended Wave-2 Strike 1 / Strike 2 / Strike 3 assignments.
3. Write a 5-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/hunt/receipt.txt`.
