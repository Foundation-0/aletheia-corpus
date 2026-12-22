# Ping-Pong Combo 2 (Round 2: Closing Quantitative Brouwer k = 3 Stability & Lean 4.36/4.37 Formalization)

## Context (Isolated Workspace Only)
In Round 1, you proved major quantitative stability theorems for non-split Brouwer gaps $c_k = \inf_{G\text{ non-split}} \operatorname{gap}_k(G)$ inside this directory (`REPORT_BROUWER_K3.md`, `BrouwerK3Sharp.lean`, `verify_brouwer_k3.py`, `work/cert_k3_exact.txt`).
Peer 1 has now audited your proofs and left a major verified breakthrough handoff in:
- `PINGPONG_R1_PEER1.md` (`95L`)
- `work/pp_peer1_check.py` (`27,151` exact `int`/`Fraction` checks, 3-mode R4 parity PASS!)

STRICT RULES:
- Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
- Do NOT write any model, vendor, or CLI names in your outputs.
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`) in markdown files.

## What Peer 1 Just Unlocked (Verify Every Step First!)
1. **ALL $\ell = 2$ Hub-Limit Configurations Cracked:** Proved $\Phi_2(H, \Delta) > 2 - \sqrt{2}$ for ALL split $H$, hence EVERY $\ell = 2$ limit configuration satisfies $\Phi_2(H, \Delta) \ge \min(2 - \sqrt{2}, c_2)$ (and since we already know $c_2 = 2 - \sqrt{2}$, ALL $\ell \le 2$ limits for $k = 3$ now satisfy $\ge 2 - \sqrt{2}$!).
2. **New All-$k$ Infinite Families:**
   - ALL non-split regular graphs satisfy $\operatorname{gap}_k(G) \ge 3 - \sqrt{5}$ (sharp uniquely at $C_5, k = 2$; and $\ge 1$ for every non-split regular graph $G \ne C_5$!).
   - ALL non-split trees satisfy $\operatorname{gap}_k(G) \ge 1$ for all $k \ne 2$.
   - Modular closure, bridge-splitting ($k \ge 3$), saturated cones ($r \ge k$).
3. **8x Sharper Universal Floor + Quantitative Multi-Hub Peeling:**
   - 10-line SOS bound proves $\operatorname{gap}_k(G) \ge -k^{3/2}$ ($k = 3$: $-3\sqrt{3}$, rational $-21/4$ vs your earlier $-42$), slashing the degree threshold $D_3$ from `215 -> 39` unconditionally (`19` under `gap_3 >= 0`)!
   - Exact $O(1/d_u)$ Quantitative Multi-Hub Peeling Lemma.
4. **Toolchain Compatibility Defect Caught:** `BrouwerK3Sharp.lean` lines 271/274/277 `#guard_msgs` failed under Lean v4.36.0 ONLY because v4.36.0 omits `Classical.choice` (`[propext, Quot.sound]`), whereas v4.37.1 prints `[propext, Classical.choice, Quot.sound]`.

## Your Mission for Round 2 (Push for $c_3 = 2 - \sqrt{2}$ & Upgrade Everything!)
1. **Adversarial Audit of Peer 1's Proofs:** Independently check EVERY step of `PINGPONG_R1_PEER1.md` and `work/pp_peer1_check.py` (especially the $\ell = 2$ split-$H$ proof, the Grone-Merris step for $r \ge 4$ / $r = 3$, the $r = 2$ factorizations, the non-split regular graph $\ge 3 - \sqrt{5}$ proof, and the $-k^{3/2}$ SOS bound). Fix ANY subtle gap!
2. **GO FOR THE KILL ON $c_3$ (Can We Close $c_3 = 2 - \sqrt{2}$ or $c_3 > 0$?!):**
   - Look at what remains for $k = 3$ now that ALL $\ell \le 2$ limit configs are $\ge 2 - \sqrt{2}$ and $D_3$ dropped to `39` (or `19` under Brouwer `gap_3 >= 0`)!
   - **Step A:** Check $\ell = 3$ limit configs (and check if the Quantitative Multi-Hub Peeling Lemma + finite degree cutoff $D_3 \le 39$ reduces $c_3 = 2 - \sqrt{2}$ to a finite graph set — AND whether a fast exact C++ BFS/branch-and-bound + exact integer certificate can actually **CLOSE $c_3 = 2 - \sqrt{2}$** unconditionally OR conditionally on Brouwer $\operatorname{gap}_3 \ge 0$, OR prove **$c_3 > 0$** unconditionally!).
   - **Step B:** Even if full finite enumeration of $D_3 \le 39$ exceeds 600s, push as far as possible: prove the sharpest theorem possible on $\ell = 3$ (and general $\ell \le k$!) limit configs, tighten $D_3$ even further, and prove any extra infinite families (e.g. non-split bipartite graphs, threshold+edge, unicyclic, bounded-degree / bounded-clique-number, etc.)!
3. **Upgrade `BrouwerK3Sharp.lean` for BOTH Lean 4.36.0 AND 4.37.1:**
   - Incorporate the cleanest new theorems from Peer 1 + Round 2 (e.g., the 10-line SOS bound $\operatorname{gap}_k \ge -k^{3/2}$ / rational $-21/4$, regular graph $3 - \sqrt{5}$ inequality, $\ell = 2$ algebraic inequalities, any new $k = 3$ theorem!) in zero-import, zero-`sorry` Lean 4.
   - CRITICAL: Test compilation with BOTH `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean BrouwerK3Sharp.lean` AND `lean BrouwerK3Sharp.lean` (v4.37.1) and guarantee **ZERO errors, ZERO warnings, ZERO `#guard_msgs` diffs on BOTH toolchains** (avoid `Classical.choice` or remove brittle cross-version `#guard_msgs` text while keeping `#print axioms` clean!).
4. **Upgrade `verify_brouwer_k3.py` & `REPORT_BROUWER_K3.md`:**
   - Extend `verify_brouwer_k3.py` (stdlib `int`/`Fraction` ONLY, zero floats, zero bare `assert`s, 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`) to independently verify ALL Round 1 + Peer 1 + Round 2 claims.
   - Update `REPORT_BROUWER_K3.md` into a complete, publication-grade synthesis (clearly distinguishing what is unconditionally proved, what is proved assuming $c_2 = 2 - \sqrt{2}$ or $\operatorname{gap}_3 \ge 0$, and the exact remaining open frontier if any).

Deliverables (in CWD): updated `REPORT_BROUWER_K3.md`, `BrouwerK3Sharp.lean`, `verify_brouwer_k3.py`. Begin immediately!
