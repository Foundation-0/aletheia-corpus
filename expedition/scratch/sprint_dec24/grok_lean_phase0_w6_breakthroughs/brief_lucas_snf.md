# Brief: Pure-Init Lean 4.37.1 Builder — Lucas & Fibonacci SNF Torsion from Torsion-Free Operators (Phase-0 Wave-6B N2 Promotion)

You are `lean-lucas-snf-torsion` in a pure-`Init` Lean `4.37.1` formalization factory (`grok-lean-phase0-w6-breakthroughs`).

## MANDATORY TECHNICAL DISCIPLINE
- **PURE-`Init` LEAN `4.37.1` ONLY!** Zero `Mathlib`, zero external packages, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`!
- **SAVE-EARLY INCREMENTAL CORE:** Within your FIRST 15 tool turns, save a compiling core `lucas_snf_torsion/LucasSnfTorsion.lean` (12–18 substantive theorems) and verify compilation via:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait 120 --exec -- bash -c 'lean -o /tmp/lsnf_test.olean lucas_snf_torsion/LucasSnfTorsion.lean'`
  **PERMANENT BAN:** NEVER invoke `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug in Lean 4.37.1)!
- Expand iteratively to 45–65 substantive theorems with ZERO tautologies, ZERO unverified checkers, and ZERO filler!

## MATHEMATICAL BLUEPRINT (READ FIRST!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/grok_wave6b_snf_nonlinear/snf_k1_operators.py` (and any `.md` files in that folder)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/NEON_AUDIT_ROUND10_UPDATES.md` (Swarm K section: exact Fibonacci $F_{n/2}$ + universal odd-mode $L_m + 1 + (-1)^m$ / adjugate doubling proof!)

Formalize in pure-`Init` Lean `4.37.1`:
1. **Exact Fibonacci & Lucas Recurrence Identities & Divisibility Core:**
   - Define `fib : Nat -> Int` and `lucas : Nat -> Int` and prove the exact algebraic identities needed for operator determinants and Smith Normal Form (Cassini, d'Ocagne, $L_m^2 - 5 F_m^2 = 4(-1)^m$, $F_{2k} = F_k L_k$, $L_{2k} - 2(-1)^k = 5 F_k^2$ / $L_m + 1 + (-1)^m$ factorizations, exact gcd laws $\gcd(F_m, L_m) \in \{1, 2\}$).
2. **Exact Integer Matrix Determinant / Adjugate / Unimodular Equivalence & SNF Torsion Soundness:**
   - Formalize exact integer matrix multiplication, unimodular equivalence (`U * A * V = B` with `det U = ±1, det V = ±1`), and prove rigorously that **torsion-free** integer matrices (e.g., all nonzero invariant factors equal to `1`, or unimodular-equivalent to `diag(1,...,1,0,...,0)`) can have **non-commuting products or commutators with arbitrarily large non-trivial Lucas / Fibonacci Smith Normal Form torsion**!
3. **Exact Closed-Form Determinant / Adjugate-Doubling Torsion Theorem:**
   - Formalize the exact cyclic/tridiagonal / commutator operator family from `snf_k1_operators.py` & `NEON_AUDIT_ROUND10_UPDATES.md`: prove that the constituent operators $D$ and $I - S_a$ are individually **torsion-free** (exact unimodular witnesses!), while their non-commuting combination/commutator has exact closed-form Lucas/Fibonacci determinant and exact SNF torsion factor governed by $F_{n/2}$ and $L_m + 1 + (-1)^m$ (with exact certified unimodular `U, V` certificates or exact minor-gcd proofs for concrete families AND the general recurrence proof for all $n$!).
4. **Companion Pure-Python R4 Verifier:** Write `lucas_snf_torsion/verify_lucas_snf_torsion.py` (stdlib only, exact `int`, 0 bare `assert`s, R4 3/3 byte-identical stdout) verifying unimodular `U * A * V = D` identities across $n=3..24$.

Hand off to `@lean-auditor-w6` as soon as core compiles and again when complete!
