# Frontier Math Strike (Wave 2): Completely New Settled Problem or Sharp Infinite-Family Theorem in Additive / Multiplicative / Extremal Number Theory & Erdős Problems

## Mission
Discover and completely prove **at least one completely new, genuinely non-trivial settled open problem OR sharp infinite-family theorem** in additive number theory, multiplicative number theory, covering systems, Egyptian/unit fractions, Sidon/$B_h$ sets, or extremal Erdős combinatorics (checking open problems from the Erdős Problems catalogue / `google-deepmind/formal-conjectures` / `facebookresearch/atlas-lean` if reachable, or well-known open finite-threshold / extremal / divisibility problems).

## Hard Quality & Verification Standards (Zero Shortcuts)
1. **Genuine Originality & Non-Triviality:**
   - Do NOT re-prove a textbook lemma or known trivial bound. Explicitly check novelty against known published bounds/theorems and honestly label any overlap.
   - Aim for either: (a) a **full closure** of an open problem or open sub-family, OR (b) an **exact sharp threshold / iff characterization / infinite family** strictly beating published bounds by an unbounded margin.
   - Clearly separate what is unconditionally proved from any scope boundary.
2. **Self-Contained Pure-Init Lean 4.36.0 Formalization:**
   - Emit a **single, complete, self-contained Pure-Init Lean 4.36.0 file** (`import Init` ONLY — zero Mathlib imports so it compiles standalone in seconds under native `lean -DwarningAsError=true` and passes `leanchecker -v`).
   - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`. All theorem dependencies must lie strictly within `[propext, Classical.choice, Quot.sound]`.
   - If Lean is available in your cloud container, compile and kernel-replay it yourself; otherwise make sure every tactic/term is 100% valid Lean 4.36.0 `Init` syntax (`Nat.rec`, `omega`, `decide` only on small propositions without `native_decide`, clean structural proofs).
3. **Independent Exact-$\mathbb{Q}$ / Exact-$\mathbb{Z}$ Python Verification Oracle (`3× R4`):**
   - Emit a complete, standalone Python 3 verification script using ONLY standard library exact arithmetic (`int`, `fractions.Fraction`, `math.isqrt`, `math.gcd` — ZERO floats, ZERO third-party packages, ZERO bare `assert` statements — raise explicit `RuntimeError` on failure).
   - Run it in your container under ALL THREE modes:
     - `python3 -I -B oracle.py`
     - `python3 -I -O -B oracle.py`
     - `python3 -I -B -W error oracle.py`
   - Include **at least 10 deliberately falsified negative controls** (off-by-one thresholds, broken certificates, violated hypotheses) and prove the oracle rejects ALL of them cleanly.
4. **Clean Public Output Format:**
   - Use zero local paths, zero internal code names, zero model/vendor names.
   - Structure your final response with:
     1. **Executive Summary & Exact Main Theorem Statement(s)** (verbatim LaTeX formulas + verification table)
     2. **Complete Mathematical Proof & Honest Novelty Audit** (citing prior published bounds and exact gap beaten)
     3. **Complete Self-Contained Pure-Init Lean 4.36.0 Source Code** (single fenced ````lean` block)
     4. **Complete Standalone Exact-$\mathbb{Q}$ Python Verification Oracle** (single fenced ````python` block, 0 bare asserts)
     5. **Draft Headliner Entry (JSON)** with fields `title`, `tex`, `text`, `evidence`, `problem` (clear, dense mathematical prose, no marketing hype).
