# Round 2 Continuation: Sharp Non-Split Brouwer Gap at k = 3 and General k

## Environment Rules (Strict)
- Stay strictly inside your current working directory. Do NOT inspect parent directories, do NOT run `ls ..`, and do NOT use WebSearch or WebFetch.
- Every numerical claim must use exact integer (`int`) or exact rational (`fractions.Fraction`) arithmetic, or compiled C++ (`g++ -O3 -std=c++20 -Wall -Wextra -Werror`) with exact integer arithmetic. Zero floating-point tolerances in proofs or certifications.
- Do not use em dashes or en dashes anywhere in reports or code comments.
- Lean 4 file must compile standalone with `lean` using ZERO imports (`0` Mathlib, `0` Std), ZERO `sorry`, ZERO `axiom`, and ZERO `native_decide` or `ofReduceBool`. Verify with `#print axioms`.

## Pick Up Where Round 1 Left Off
Your Round 1 work is already in `work/` (`gen.hpp`, `explore.cpp`, `phi.cpp`, `anneal.cpp`, `bfs_k3_exact.cpp`, `work/bin/`). Do NOT redo exploratory searches that already finished; inspect your existing files in `work/` first and drive straight to complete, rock-solid mathematical deliverables!

## Round 2 Priorities (Finish Everything Cleanly Within 900s)
1. **Complete & Prove ALL General-$k$ Structural Theorems:**
   - Formally prove your **join / limit functional identity** $\Phi_\ell(H, \Delta) = e(H) + \ell(\ell+1)/2 - S_\ell(L(H) - \operatorname{diag} \Delta)$, your **compactness theorem** for the non-split infimum $c_k$, and your **`gap_k(G) >= 1` theorem for non-split cographs** (check all hypotheses carefully: exact range of $k$, exact sharpness witness, zero gaps!).
   - Prove the exact **upper bound $c_k \le 2 - \sqrt{2}$ for EVERY $k \ge 2$** via an explicit non-split infinite family (e.g., $K_{k-2} \vee (C_4 + p\text{ pendants})$ or join-cone family) using exact rational / algebraic Sturm or characteristic polynomial identities!
   - Determine whether you can also prove a **non-trivial universal positive lower bound** on $c_k$ or an **exact sharp `c_3 = 2 - sqrt(2)` proof** (or identify the exact remaining analytic/computational boundary cleanly!).
2. **Finish `work/bfs_k3_exact.cpp` (Exact Zero-Float Certification for $k = 3$):**
   - Fix the `-Werror=misleading-indentation` on `gen.hpp:34` and compile cleanly under `g++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread`.
   - Run your exact integer certifier (keeping runtime well within budget, e.g., <= 180s total across threads!) and save its full exact certificate log to `work/cert_k3_exact.txt`. Do NOT leave uncertified graphs undocumented; state exact scope (exact $n$ or exact $m$ or exact degree box certified).
3. **Deliver All Three Required Final Artifacts (MUST ALL EXIST AND PASS BEFORE EXIT):**
   - `BrouwerK3Sharp.lean`: standalone Lean 4 (`0` imports, `0` `sorry`, `0` custom axioms) proving the join/cone shift identity, the $c_k \le 2 - \sqrt{2}$ algebraic upper bound core for general $k$, the cograph / integer-spectrum core lemmas, and `#guard_msgs in #print axioms` checks. Confirm `lean BrouwerK3Sharp.lean` exits 0 with zero output.
   - `verify_brouwer_k3.py`: exact `int`/`Fraction` verifier (zero floats, zero bare `assert`s) rechecking all algebraic lemmas, witness families for $k = 2, 3, 4, 5$, cograph bounds, and exact certificate integrity. Confirm byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - `REPORT_BROUWER_K3.md`: complete, self-contained mathematical report with full rigorous proofs, exact tables, certified scope, and honest statement of what is proved unconditionally vs. finite-certified vs. open. Clean up compiled binaries from `work/bin/`? No need, or keep `work/bin` separate; ensure all 3 top-level deliverables exist and pass!
