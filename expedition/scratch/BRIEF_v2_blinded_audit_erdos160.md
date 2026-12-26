# Independent Adversarial Mathematical Audit — Rainbow 4-AP Colouring & Convex Lattice Geometry Package

You are an independent adversarial referee auditing the mathematical proofs and verification scripts in your current working directory (`README.md`, `colouring.md`, `finite.md`, `weighted.md`, `verify.py`, `progressions.py`, `oracle.py`, `lattices.py`, `scores.py`, `circle.py`, `weighted.py`, `ERDOS_107_160_CERT.json`).

## Primary Audit Target (Highest Priority)
1. **Asymptotic Upper Bound on Erdős #160 (`colouring.md`):**
   - Audit EVERY step of the proposed proof of $\log h(N) = O((\log N)^{13/14} \log\log N)$ for 4-term arithmetic progressions with at least 3 colours.
   - Check specifically:
     (a) Exact definition of the colour map and why every non-trivial 4-AP $(a, a+d, a+2d, a+3d)$ receives $\ge 3$ distinct colours (look hard for subtle edge cases: carry propagation across blocks, degenerate digits, shared colour collisions across layers, boundary indices, zero-step or wraparound cases, radix/base arithmetic errors!).
     (b) Parameter optimization / balancing leading to the exponent $13/14$ and the $\log\log N$ factor (verify every asymptotic inequality, constant dependence, hidden exponential blowup in colour count, and regime validity as $N \to \infty$).
     (c) Comparison with prior constructions (e.g. symmetric-pair / Behrend-type constructions with exponent $> 13/14$): is the claimed exponent improvement genuinely valid, or is there a fatal gap, missing factor, or hidden hypothesis?
2. **Finite & Explicit Bounds on Erdős #160 (`finite.md`, `progressions.py`, `verify.py`):**
   - Check the proof and code for $h(98) \le 8$, the claimed classification of the 2 minimal 4-substitution insertion repairs of Schluer's 97-word, and the explicit $h(N) \le 3 (N/4)^{\log_{21727}(102)}$ lifting lemma (check wraparound / carry / base-$21727$ lifting carefully!).
3. **Erdős #107 (`weighted.md`, `lattices.py`, `circle.py`, `weighted.py`, `oracle.py`):**
   - Spot-check the sharp `33`-point threshold for ordered blocks $\le 25$ and the six lattice thresholds ($f_{7\times 7}(7)=14$, etc.) for any logical flaw or hidden assumption.

## Output Format (Concise Referee Verdict)
Return a structured adversarial referee report with:
- `VERDICT_160_ASYMPTOTIC`: `PASS` | `PASS_WITH_MINOR_FIX` | `FAIL_GAP_FOUND`
- `VERDICT_160_FINITE`: `PASS` | `FAIL_GAP_FOUND`
- `VERDICT_107`: `PASS` | `FAIL_GAP_FOUND`
- `MINIMAL_COUNTEREXAMPLE_OR_GAP`: Exact equation, line reference in `colouring.md`/`finite.md`/`weighted.md`, and whether the gap is repairable or fatal.
- `JOINT_PR_READINESS`: `READY` | `REPAIR_FIRST` | `HOLD`
- Concise bulleted line-by-line audit findings (`<=50` lines total).
