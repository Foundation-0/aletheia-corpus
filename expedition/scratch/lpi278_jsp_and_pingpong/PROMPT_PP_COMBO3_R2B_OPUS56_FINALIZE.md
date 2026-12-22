# Ping-Pong Combo 3 (Round 2b: Finalize Proofs, Lean 4 Formalization & Report on Positive-Part Differences)

You already ran a deep Round 2 session inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff` building on Peer 1's handoff (`PINGPONG_R1_PEER1.md`, `work/pp_r1_posdiff.py`), and left your new C++ decision-tree provers, certificate tables, and Lean scratch file inside `work/r2/` (`game`, `tree.cpp`, `tree2.cpp`, `t45.txt`, `t6a.txt`, `t6b.txt`, `u*.txt`, `v*.txt`, `chk.py`, `tree2.py`, `t.lean`).

STRICT RULES:
- Work ONLY inside the current working directory. Do NOT inspect parent directories or use web search.
- Stay 100% in pure discrete lattice geometry, combinatorics, and convex/order geometry.
- Do NOT write any model, vendor, or CLI names in your outputs.
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`) in markdown files.

## Mission for Round 2b (Finish Strong & Certify Everything!)
Inspect your already-computed files in `work/r2/` first — do NOT redo slow searches that are already finished!

1. **Complete & Verify Every Proved Theorem (`verify_posdiff.py`):**
   - Write `verify_posdiff.py` (stdlib `int` / `fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert`s; raise `RuntimeError` on failure; passes `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
   - Independently check:
     - Your small-$n$ theorem (e.g., $h(n) = n$ for all $n \le 6$ in every dimension $d \ge 1$, and $h(7) = 6$, verifying all `work/r2/` certificate files cleanly!).
     - Your best exponent constructions beating Peer 1's $\log 6 / \log 7 \approx 0.92078$ (exact integer $|S|$ and $|D_+(S)|$, exact submultiplicative tensor powers, hypercube slices / higher-dimensional slabs / best achieved $\log |D_+(S)| / \log |S|$!).
     - Your fixed-dimension ($d = 2$ and general $d$) upper and lower bounds (e.g., $h(n) \ge \lceil \sqrt{n} \rceil$ or sharper, $h_2(n)$ linear lower bound or best upper bound beating $2/3$).
2. **Zero-Import, Zero-`sorry` Lean 4 Formalization (`PosDiffBounds.lean`):**
   - Formalize your cleanest proved theorems (including small-$n$ theorem / decision-tree reflection if feasible, $h_1(n) = n$, universal lower bound, product submultiplicativity, $S_7$ witness, and any new exponent/fixed-$d$ theorem!) in zero-import, zero-`sorry` Lean 4 (`PosDiffBounds.lean`).
   - CRITICAL: Test `PosDiffBounds.lean` with BOTH `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean PosDiffBounds.lean` AND `lean PosDiffBounds.lean` (v4.37.1) and ensure ZERO errors and ZERO warnings on BOTH toolchains!
3. **Final Self-Contained Report (`REPORT_POSDIFF.md`):**
   - Complete proofs of all verified theorems (clearly crediting Peer 1's Round 1 results vs Round 2 breakthroughs), exact tables, honest open boundaries, and exact Lean 4.36.0 + 4.37.1 + 3-mode R4 verification receipts.

Deliverables (in CWD): `REPORT_POSDIFF.md`, `PosDiffBounds.lean`, `verify_posdiff.py`. Prioritize delivering and verifying ALL THREE well within 600s!
