# Frontier Math Strike (Wave 2): Completely New Exact Extremal / Spectral / Zero-Sum / Algebraic Graph Theory Theorem

## Mission
Discover and completely prove **at least one completely new, genuinely non-trivial settled open problem OR sharp infinite-family extremal theorem** in:
- Extremal graph / hypergraph theory (Turán, Ramsey multiplicity, Mantel/Zykov/Brown–Erdős–Sós generalizations, Erdős open graph/hypergraph problems), OR
- Spectral graph theory / Rayleigh-quotient / inertia / interlacing sharp bounds, OR
- Zero-sum combinatorics (Davenport / Olson / Erdős–Ginzburg–Ziv / Kemnitz / Reiher-type exact thresholds) or Černý / synchronizing automata / Hadamard-matrix / sign-rank exact obstructions.

## Hard Quality & Verification Standards
1. **Genuine Originality & Strict Improvement:**
   - Do NOT prove a textbook identity or trivial corollary. Explicitly check novelty against the published literature and identify the exact bound beaten or open question settled.
   - Clearly separate unconditional proved results from scope boundaries.
2. **Self-Contained Pure-Init Lean 4.36.0 Formalization:**
   - Produce a **complete, self-contained Pure-Init Lean file** (`import Init` ONLY — zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`; dependencies strictly within `[propext, Classical.choice, Quot.sound]`).
   - If Lean or WebAssembly Lean is available in your container, compile and verify your Lean file directly!
3. **Independent Exact-$\mathbb{Q}$ / Exact-$\mathbb{Z}$ Python Verification Oracle (`3× R4`):**
   - Produce a complete standalone Python 3 verification script using ONLY standard-library exact arithmetic (`int`, `fractions.Fraction`, `math.isqrt`, `math.gcd` — zero floats, zero bare `assert` statements; raise explicit `RuntimeError` on failure).
   - Execute it under ALL THREE modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify at least **10 negative controls** are cleanly rejected.
4. **CRITICAL Cloud Stream Safety (Save & Emit Cleanly):**
   - Save your final Lean file to `/tmp/deliverable/Theorem.lean` and your Python oracle to `/tmp/deliverable/oracle.py` during your run.
   - Keep your final message crisp and directly structured (under 2 minutes to emit!) containing:
     1. Exact theorem statement(s) in LaTeX + verification table + honest novelty audit (15–25 lines)
     2. Complete verbatim `/tmp/deliverable/Theorem.lean` in a fenced ````lean` block
     3. Complete verbatim `/tmp/deliverable/oracle.py` in a fenced ````python` block
     4. Draft headliner JSON object (`title`, `tex`, `text`, `evidence`, `problem`).
   - Zero local paths, zero internal IDs, zero model/vendor names in your final output.
