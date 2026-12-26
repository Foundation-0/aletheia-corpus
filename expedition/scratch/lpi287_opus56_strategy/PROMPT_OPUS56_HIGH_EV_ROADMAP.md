You are consulting as our senior mathematical strategist and collaborator on what the **highest expected-value (+EV), highest-impact next research work** is, building directly on our existing pure-mathematics, exact-certificate, and formal-verification foundation.

### Context to Read (stay strictly inside `./context/` in your working directory)
Read the files in `./context/`:
1. `./context/PORTFOLIO_FOUNDATION_GREEN.md` (overview of our full pure-math & exact-verification foundation)
2. `./context/01-odd-girth-bipartite-deletion-k3-k4-k5.md` (our odd-girth $k=3,4,5$ bipartite deletion proofs & $k=5$ audit)
3. `./context/02-sharp-extremal-bounds-union-closed-and-square-energy.md` (our sharp union-closed & square-energy proofs)
4. `./context/03-stripping-aco-and-bees-for-exact-proof-search.md` (our exact proof-search ablations on `Foundation-0/verge` PR #34)
5. `./context/verge_meta_search.md` (if present) and any other files in `./context/`.

Do NOT browse outside `./context/`. Everything you need is in `./context/` plus your own deep mathematical knowledge of the current open-problem landscape in extremal combinatorics, graph theory, spectral graph theory, flag algebras, discrete geometry, algebra, and Lean 4 formalization.

### Your Assignment
Think deeply and critically from first principles — do NOT give generic textbook advice or a laundry list of vague ideas. Be brutally honest about where our current toolkit has an **unfair comparative advantage** versus where we would just be grinding low-impact incremental variations (or hitting walls where our tools don't fit).

Deliver a crisp, structured strategic report written to:
- **Main report:** `./OPUS56_HIGH_EV_ROADMAP.md`
- **Short receipt (<=15 lines):** `./RECEIPT_LPI287_OPUS56.md`

### Required Sections in `./OPUS56_HIGH_EV_ROADMAP.md`
1. **Honest Diagnosis of Our Real Edge (and Our Traps):**
   - Looking at what we actually proved and built (`k=3,4,5` odd-girth deletion, Frankl 3-set pairs, EFGW joins, Verge's exact algebraic search + Lean 4 empty-axiom pipeline, Faddeev-LeVerrier / Schur / matroid exact identities): what is the *distinctive structural edge* we have that most human/automated efforts lack?
   - What are the **-EV traps** we should explicitly AVOID right now (e.g., diminishing returns like grinding $k=6$ if it adds no new idea, or chasing problems where our exact-certificate machinery has no leverage)?
2. **Top 5 Highest-+EV Concrete Research Strikes (Ranked #1 to #5):**
   For EACH of the 5 ranked proposals, give:
   - **Exact mathematical target / conjecture** (precise statement, literature status, why the math community actually cares — not a toy!).
   - **Why OUR foundation gives an unfair edge** (exact link to one or more tools/results already in `./context/`).
   - **Exact first-week attack plan & Stage-1 falsification / kill gate** (what concrete computation/exact-$\mathbb{Q}$ test in 1-2 days tells us whether the route is alive or dead — zero wasted months!).
   - **Expected payoff & novelty profile** (honest estimate of probability of breakthrough vs partial publishable theorem vs informative obstruction, and what a clean `math0` blog post + Lean 4 PR looks like).
   - **Make sure the Top 5 span a genuinely balanced portfolio** across:
     - (a) A **headline open-problem / high-ceiling strike** (e.g. pushing Erdős #23 / odd-girth structural mechanism, Frankl beyond fixed-weight averaging, EFGW beyond joins, or a high-profile open Erdős / extremal / spectral / tensor-rank problem),
     - (b) A **compounding force-multiplier bridge** (wiring `Foundation-0/verge`'s exact algebraic certificate engine directly onto a real open family of extremal/flag-algebra/tensor-rank/matroid problems rather than synthetic benchmarks),
     - (c) At least **one orthogonal / cross-domain strike** leveraging our algebraic/geometric/spectral machinery (`Faddeev-LeVerrier`, `Schur/Cayley`, `point-charges`, `incentre-lattices`, matroids, or `bayt-al-hikma`) in a way that could surprise us!
3. **Cross-Pollination & Synthesis Opportunities (Hidden Bridges Inside Our Own Portfolio):**
   - Are there two pieces *already* in our portfolio that should be braided together because one solves the other's bottleneck (for example: Verge's exact orbit-quotient / circuit-decomposition / Rayleigh engine applied to flag-algebra rounding or EFGW spectral witnesses or Frankl non-linear weights or tensor-rank flip graphs)? Be mathematically explicit — give the exact mathematical map, not vague analogies.
4. **Immediate 2-Week Execution Sequence (What to Run First Tomorrow Morning):**
   - Give an exact ordered 3-track parallel schedule (Track A: fast high-probability win; Track B: moonshot / high-ceiling strike; Track C: force-multiplier tool/bridge), with concrete Day-1 verification criteria and kill switches.

### Writing Hygiene
- Crisp, direct, mathematically rigorous prose (British or clean technical English, zero em dashes `—` or en dashes `–`, zero fluff).
- Write `./OPUS56_HIGH_EV_ROADMAP.md` and `./RECEIPT_LPI287_OPUS56.md` (<=15 lines: file SHA-256, ranked Top 5 titles, #1 recommendation, and top -EV trap to avoid).
