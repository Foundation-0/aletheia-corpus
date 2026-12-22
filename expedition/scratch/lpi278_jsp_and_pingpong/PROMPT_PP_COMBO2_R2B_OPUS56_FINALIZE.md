# Ping-Pong Combo 2 (Round 2b: Finalize Quantitative Brouwer k = 3 Breakthroughs, Dual-Toolchain Lean 4 & Report)

You already ran a deep Round 2 session inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/brouwer_k3` building on Peer 1's verified handoff (`PINGPONG_R1_PEER1.md`, `work/pp_peer1_check.py`), and left your new computations and scripts inside `work/r2/`.

STRICT RULES:
- Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
- Do NOT write any model, vendor, or CLI names in your outputs.
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`) in markdown files.

## Mission for Round 2b (Finish Strong & Certify Everything!)
Inspect your already-computed files in `work/r2/` first — do NOT redo slow searches that are already finished!

1. **Synthesize & Independently Certify Every Proved Theorem (`verify_brouwer_k3.py`):**
   - Update `verify_brouwer_k3.py` (stdlib `int`/`fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert`s; raise `RuntimeError` on failure; passes `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) so it verifies ALL Round 1 + Peer 1 + Round 2 results:
     - Peer 1's $\ell = 2$ limit theorem ($\Phi_2(H, \Delta) > 2 - \sqrt{2}$ for split $H$, hence all $\ell \le 2$ limits $\ge \min(2 - \sqrt{2}, c_2)$), non-split regular graphs $\ge 3 - \sqrt{5}$ (unique tie $C_5, k=2$; $\ge 1$ otherwise), non-split trees ($k \ne 2$) $\ge 1$, SOS floor $\operatorname{gap}_k \ge -k^{3/2}$ ($D_3 \le 39$ uncond / $19$ under $\operatorname{gap}_3 \ge 0$).
     - ALL new Round 2 breakthroughs from `work/r2/` (e.g., $\ell = 3$ limit configs, tightened $D_3$, new infinite families, conditional or unconditional $c_3 > 0$ or $c_3 = 2 - \sqrt{2}$!).
2. **Upgrade `BrouwerK3Sharp.lean` to Pass BOTH Lean 4.36.0 AND Lean 4.37.1 Silently:**
   - Incorporate the cleanest new theorems from Peer 1 + Round 2 (SOS bound, regular graph $3 - \sqrt{5}$ bound, $\ell = 2$ algebraic inequalities, any Round 2 theorems!) in zero-import, zero-`sorry` Lean 4.
   - CRITICAL: Fix the Lean 4.36.0 vs 4.37.1 `#guard_msgs` axiom mismatch on lines 271/274/277! Test BOTH:
     `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean BrouwerK3Sharp.lean`
     AND `lean BrouwerK3Sharp.lean` (v4.37.1)
     and guarantee **ZERO errors and ZERO warnings on BOTH toolchains** (omit brittle cross-version `#guard_msgs` strings while printing clean `#print axioms`, OR keep proofs `Classical.choice`-free so axioms match identically!).
3. **Update `REPORT_BROUWER_K3.md`:**
   - Self-contained publication-grade synthesis clearly distinguishing Round 1 vs Peer 1 vs Round 2 contributions, unconditional vs conditional (`c_2 = 2 - sqrt(2)` or `gap_3 >= 0`) theorems, exact remaining open boundary, and exact Lean 4.36.0 + 4.37.1 + 3-mode R4 verification receipts.

Deliverables (in CWD): updated `REPORT_BROUWER_K3.md`, `BrouwerK3Sharp.lean`, `verify_brouwer_k3.py`. Prioritize delivering and verifying ALL THREE well within 600s!
