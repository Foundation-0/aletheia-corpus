# Ping-Pong Combo 1 (Round 2b: Finalize Exact Rational Certificate, Lean 4 Formalization & Report)

You already ran a deep Round 2 session inside this workspace (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23`) building on Peer 1's handoff (`PINGPONG_R1_PEER1.md`, `work/pp_r1_check.py`), and left your new computations and solvers in `work2/` (`cf.cpp`, `tf.cpp`, `cf2`, `tf2`, `cuts49.txt`, `sharp.py`, `shrink.py`, `sdp.cpp`, `flag5.py`, `build.py`, `o_*`, `oT_*`, `tf6_23.5.log`).

STRICT RULES:
- Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
- Do NOT write any model, vendor, or CLI names in your outputs.
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`) in markdown files.

## Mission for Round 2b (Finish Strong & Certify Everything Exactly!)
Start by inspecting your latest files in `work2/` (`sharp.py`, `shrink.py`, `cuts49.txt`, `sdp.cpp`, `tf6_23.5.log`, `oT_*`, `o_*`) — DO NOT re-run slow searches from scratch unless needed for exact rational certificate extraction!

1. **Exact Rational Verification of Every Theorem & New Breakthrough:**
   - Complete your exact rational (`int` / `fractions.Fraction`) certification in `verify_erdos23.py` (stdlib only, ZERO floats, ZERO bare `assert`s; raise `RuntimeError` on failure; passes `-I -B`, `-I -O -B`, `-I -B -W error`!).
   - Verify EVERY theorem you claim with zero floating-point trust:
     - Peer 1's 38-weight order-6 SDP obstruction + finite-graph Theorems 1, 2, 3 (fixing any gaps you found during your audit).
     - Your NEW odd-girth $\ge 7$ breakthrough (`cuts49.txt` / `sharp.py` / `shrink.py` — did you close **$F \le 1/49$** for ALL odd-girth $\ge 7$ graphs at EVERY density, or a strictly tighter bound below $1/44$? Certify the exact rational PSD / SOS / cut-combination certificate with exact `Fraction` LDLT / Cholesky / Bernstein checks!).
     - Your NEW triangle-free / $C_5$-density / flag-algebra findings (`oT_*`, `tf6_23.5.log`, `sdp.cpp`, `flag5.py`): report ONLY what is rigorously proved/certified with exact rational arithmetic (and clearly separate heuristic/numerical observations from certified bounds!).
2. **Zero-Import, Zero-`sorry` Lean 4 Formalization (`Erdos23Bounds.lean`):**
   - Formalize the core algebraic, quadratic, Bernstein-polynomial, cut-inequality, and exact-certificate theorems in pure zero-import, zero-`sorry` Lean 4 (`Erdos23Bounds.lean`).
   - CRITICAL: Test compilation with BOTH `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean Erdos23Bounds.lean` AND `lean Erdos23Bounds.lean` (v4.37.1)! Ensure ZERO errors and ZERO warnings on BOTH toolchains (if using `#guard_msgs`, avoid `Classical.choice` so `#print axioms` matches identically across 4.36.0 and 4.37.1, or omit brittle `#guard_msgs` strings while keeping `#print axioms` clean!).
3. **Final Self-Contained Report (`REPORT_ERDOS23.md`):**
   - Crystal-clear statement and complete proof of EVERY certified theorem (explicitly marking what came from Round 1, Peer 1, and Round 2).
   - Honest scope and boundary table (certified exact rational + Lean 4 vs numerical/open frontier).
   - Exact verification receipts (commands run, Lean 4.36.0 + 4.37.1 status, 3-mode R4 parity status).

Deliverables (in CWD): `REPORT_ERDOS23.md`, `Erdos23Bounds.lean`, `verify_erdos23.py`. Prioritize writing and verifying ALL THREE deliverables well within 600s!
