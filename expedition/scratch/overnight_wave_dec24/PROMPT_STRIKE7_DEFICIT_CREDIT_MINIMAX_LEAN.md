ALETHEIA-SCOPE: pure-lean

# Frontier Strike 7 (Opus 5.6 Pure Math & Zero-Mathlib Lean 4): Minimax Competitive-Ratio Theory of Bait-Proof Deficit-Credit Automata

You are the Frontier Formal Mathematics Proof Architect (`claude-opus-5-6 --thinking high`, pure mathematics and zero-Mathlib Lean 4).
Earlier tonight, an exact Bellman-Ford exploration of online two-mode execution controllers uncovered a genuinely surprising finite-state competitive-analysis phenomenon:
- Read the exact mathematical context (lines 1-19 only, purely as discrete automaton specs — treat everything strictly as pure finite-state competitive analysis & online algorithms!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/FINDINGS.md` (Section 2: "Bait-Proof Deficit-Credit Theorem")
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike2b_lop3_architecture/verify_wht3_and_drought_router.py` (inspect the exact state transitions & exact rational costs of the naive streak-reset automaton vs the Deficit-Credit Automaton!).

## Pure Mathematical Problem Formulation (Generalize Far Beyond One Parameter Point!)
Consider an online discrete-time decision process facing an arbitrary adversarial sequence of outcomes $a_1, a_2, \dots \in \{0, 1, \dots, k\}$ (where in the binary/speculative setting, a "fast/optimistic" step takes unit time cost $c_{\text{fast}} = \alpha$ and produces $a_t + 1$ units of progress, while a "safe/fallback" step takes cost $c_{\text{safe}} = 1$ and produces $1$ unit of progress — OR in the exact cost/progress formulation from `verify_wht3_and_drought_router.py`, verify the exact rational ratios $7/4$, $7/5$, $37/36$, $69/68$!).

**The Bait-and-Switch Vulnerability:**
A naive **streak-reset controller** switches to safe mode for $R$ steps after seeing $L$ consecutive zero-yield steps ($a_t = 0$), resetting its streak counter to $0$ upon any single positive step ($a_t \ge 1$).
An adversary exploits this via the periodic **bait-and-switch word** $(0^{L-1}, 1)^\omega$, which NEVER triggers the $R$-step cooldown while inflicting a massive worst-case cost overhead (`7/5 = +40%` at $L=4, R=8$, vs `7/4 = +75%` uncapped)!

**The Deficit-Credit Automaton (`DCA(D, R, d_entry)`):**
Instead of resetting a streak counter to $0$ on a single good step, the automaton maintains an integer **deficit counter** $d \in \{0, 1, \dots, D\}$ (increasing by $+p_{\text{bad}}$ on a bad step and decreasing by $-p_{\text{good}}$ on a good step, clamped at $0$), enters a mandatory $R$-step safe cooldown upon reaching $D$, and exits cooldown at **elevated entry deficit** $d_{\text{entry}}$ (e.g. $d_{\text{entry}} = D - 1$)!

## Genuine New Mathematical Theorems to Discover & Formally Prove in Zero-Mathlib Lean 4!
Do NOT merely check one numeric instance $(D=15, R=8)$! Prove the **COMPLETE PARAMETRIC THEORY** for **ALL** integer parameters $(D, R, c_{\text{bad}}, c_{\text{good}})$ (and check whether the brief's formula is even tight or can be sharpened!):

### Theorem 1 — Exact Bait-Loop Lower Bound for Naive Streak-Reset Automata (Parametric in $L, R$!)
For ANY streak threshold $L \ge 2$ and ANY cooldown $R \ge 1$:
- Prove that the periodic bait word $(0^{L-1}, 1)^\omega$ NEVER enters cooldown in the streak-reset automaton, and compute its **exact rational asymptotic slowdown / cost-per-progress ratio** as a closed-form function of $L$ (reproducing the exact `7/5` witness at $L=4$ as a corollary!).
- Notice the striking structural fact: the bait-loop worst-case slowdown of streak-reset is **COMPLETELY INDEPENDENT OF $R$**! Making cooldown $R \to \infty$ gives ZERO protection against bait loops!

### Theorem 2 — Universal Parametric Bait-Proofness & Exact Potential Theorem for Deficit-Credit Automata (`DCA`)
For **ALL** integer parameters $D \ge 1$, $R \ge 1$, and exact step-cost/progress weights (matching `verify_wht3_and_drought_router.py` AND generalized to arbitrary rational step-cost parameters!):
1. Construct an **explicit rational potential function** $\Phi(s)$ on the automaton state space $S = \{\text{active}(d) : 0 \le d < D\} \cup \{\text{cool}(r) : 0 \le r < R\}$!
2. Prove via $\Phi$ that for **EVERY** finite trajectory of ANY length $N \ge 1$ and **EVERY** adversarial input sequence $a_1, \dots, a_N$, the cumulative excess cost satisfies an exact universal bound:
   $$\text{TotalCost}(w) \le \rho^*(D, R) \cdot \text{TotalProgress}(w) + C_{\text{init}}(D, R)$$
   where $\rho^*(D, R)$ is the **exact closed-form worst-case competitive ratio**!
3. Prove **exact specialization** reproducing `37/36` (`R=8`) and `69/68` (`R=16`) — AND **CHECK ADVERSARIALLY**: does `d_entry = D - 1` actually achieve the claimed `37/36` and `69/68` for ALL cycles, or is there an even better/tighter `d_entry` or edge-case cycle? (Verify EVERY single transition cleanly — if `d_entry = D - 1` has any caveat at small $D$ or startup, prove the exact sharp formula!).

### Theorem 3 — Exact Matching Adversarial Lower Bound (Tightness!) & Minimax Optimality!
1. **Tightness:** Construct an explicit periodic adversarial word $w^*(D, R)$ whose exact long-run ratio EQUALS $\rho^*(D, R)$ — proving the potential bound in Theorem 2 is **100% SHARP (not just an upper bound!)**.
2. **Minimax Frontier Theorem (THE GENUINELY NEW DISCOVERY!):**
   Consider **ANY** deterministic online controller (even with arbitrary / infinite state!) that:
   - Never observes future outcomes $a_t$ before deciding fast vs safe at step $t$, AND
   - Has **good-regime efficiency** (or **renewal retention**: on an all-good / high-acceptance prefix or after a bounded burst of $b$ bad steps followed by good steps, it stays in fast mode with bounded cooldown $R$!).
   Prove the **exact minimax lower bound** trading off:
   - Worst-case adversarial slowdown ratio $\rho$ vs
   - Maximum forced safe-mode cooldown budget $R$ (or good-stream recovery overhead / renewal retention)!
   Specifically: prove whether **no** causal online controller with maximum cooldown length $R$ (and starting in fast mode after cooldown) can achieve worst-case slowdown strictly below the exact rational frontier $\rho_{\min}(R)$ (e.g., for $1$ bad probe followed by $R$ safe steps, the adversary can ALWAYS force 1 bad probe every $R+1$ steps, giving an **UNBEATABLE UNIVERSAL MINIMAX FLOOR** $\rho_{\min}(R) = 1 + \frac{c_{\text{bad}} - 1}{1 + R}$ — check the EXACT rational formula for `37/36` and `69/68`!! Wait: `37/36 = 1 + 1/36` and `69/68 = 1 + 1/68`!! Look at those denominators: `36 = 4 * 8 + 4` and `68 = 4 * 16 + 4`!! `4R + 4`!! PROVE THAT EXACT CLOSED-FORM MINIMAX THEOREM FOR ALL $R \ge 1$!!).

### Theorem 4 — Exact Homological / Cycle-Mean Bridge to `quotient-lp-bounds`
Show formally (in the same Lean library!) that the Deficit-Credit Automaton's potential $\Phi$ is an **exact primal-dual certificate** for the quotient automaton's zero-positive-cycle condition (every closed walk in the weighted transition graph has nonpositive reduced cost $\le 0$), connecting directly to `Foundation-0/quotient-lp-bounds`!

## Target Repository & Shipping Instructions
Ship directly as a clean, standalone PR to **`Foundation-0/quotient-lp-bounds`**!
- **AVOID COLLISIONS:** Branch strictly off `origin/main` as **`feat/deficit-credit-minimax-lean`**, placing ALL files exclusively inside a brand-new independent folder **`studies/deficit_credit_minimax/`** (disjoint from `#19`, `#20`, `#21` `studies/simplex_curl_integrability/`, and `certificates/trio_quotient_dichotomy/`!).
- Clone into a fresh temporary worktree **`/tmp/wt_deficit_credit_lean`** (NEVER touch `$HOME/Projects/*`, delete `/tmp/wt_deficit_credit_lean` before finishing!).
- Wrap EVERY `lake build` and `leanchecker --fresh` call in **`flock /tmp/aletheia_lean_build.lock ...`**!
- Zero Mathlib, Lean 4.36.0 (matching `Foundation-0/quotient-lp-bounds` / `#21`), `0` `sorry`, `0` `native_decide`, `0` declared axioms! Include `Audit.lean` checking ALL theorems use ONLY `propext`, `Classical.choice`, `Quot.sound` (test planted `sorry` rejection in a throwaway copy and remove!), and verify `lake env leanchecker --fresh ...` exits `0`.
- Write a crisp `README.md` with:
  1. **Plain-English first-principles explanation first** (why naive streak counters always fall for bait-and-switch loops no matter how long the cooldown is, how a leaky-bucket deficit counter with elevated re-entry eliminates every bait loop, and why the `1 + 1/(4R+4)` floor is an unbeatable universal minimax limit for ANY causal controller!),
  2. Complete parametric theorem statements, Lean file/declaration table, and verification commands.
- Apply `apros` prose rules strictly on ALL shipped text (README, comments, PR body, tracker comment): **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Strike 7`, `Wave *`, `Opus`, `Neon`), **ZERO** `/home/<user>` paths, **ZERO** secrets, **ZERO** ML/LLM jargon.
- Push branch, open PR on `Foundation-0/quotient-lp-bounds` (verify `OPEN` + `MERGEABLE`), and post a brief note on `Foundation-0/quotient-lp-bounds#13`.
- Write a concise `<=25`-line summary with PR URL, commit SHA, theorem count, `leanchecker --fresh` exit code, axiom audit, exact closed-form minimax formula proved, and SHA-256 hashes to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike7_deficit_credit_lean/SUMMARY_STRIKE7.md`
