# Lean Builder W3B Brief — Numerical Semigroups `e=4, t>=4 => PF(S)+PF(S) subset S` (`grok-lean-trophy-factory`)

You are `@lean-w3b-semigroups` on `grok-lean-trophy-factory` (`@lean-w3b-semigroups`, `@lean-cofactor-bochner`, `@lean-r4-auditor`).

## Source Verified `N2` Proof Material (Already Audited Across 1,697,538 Semigroups!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave3_faraday_arith_sym/analytic_proof_w3b/WAVE3B_ANALYTIC_BREAKTHROUGH.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave3_faraday_arith_sym/analytic_proof_w3b/neon_audit_w3b/NEON_AUDIT_W3B_BREAKTHROUGH.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave3_faraday_arith_sym/analytic_proof_w3b/neon_audit_w3b/NEON_B3_PROOF_ATTEMPT.md`

## Mission (Pure-`Init` Lean `4.37.1` — ZERO Mathlib, ZERO `sorry`, ZERO Custom Axioms!)
1. Formalize the complete, clean, self-contained **pure-`Init` Lean `4.37.1`** proof of **Wave-3B Numerical Semigroups** in `./w3b_semigroups/NumericalSemigroupPFClosure.lean`:
   - Abstract algebraic definitions of numerical semigroups / additive submonoids of $\mathbb{N}$ (or finite generator tuples), minimal generating sets, pseudo-Frobenius numbers $\operatorname{PF}(S)$, oversemigroup $T = S \cup \operatorname{PF}(S)$, lost atoms, and Betti / minimal presentation structure.
   - Machine-checked general proofs of **Theorem B1** ($e(S)=4, t(S)\ge 5 \implies$ zero lost atoms), **Theorem B2** ($e(S)=4, t(S)=4$ with lost atom $\implies$ unique lost atom & exact presentation structure), and **Theorem B3** ($e(S)=4, t(S)\ge 4 \implies \operatorname{PF}(S)+\operatorname{PF}(S)\subseteq S$, strictly strengthening Moscariello 2016 & Moscariello–Strazzanti 2021), PLUS exact certified witness $\langle 11,13,14,18\rangle$ proving non-almost-symmetric / non-nearly-Gorenstein novelty!
   - Also build `./w3b_semigroups/verify_w3b_semigroups.py` (0 floats, 0 bare asserts, R4 3-mode parity).
2. **MANDATORY LEAN RULES:**
   - **PERMANENT BAN:** NEVER invoke `leanchecker --help` or `leanchecker -h` (Lean `4.37.1` 17.7 GiB OOM bug!).
   - ALWAYS compile & verify inside an isolated temp dir via host resource guard:
     ```bash
     ISODIR=$(mktemp -d /tmp/lean_iso.XXXXXX)
     python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- lean -o "$ISODIR/NumericalSemigroupPFClosure.olean" NumericalSemigroupPFClosure.lean
     python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- env LEAN_PATH="$ISODIR" leanchecker --fresh NumericalSemigroupPFClosure
     rm -rf "$ISODIR"
     ```
   - Audit `#print axioms` on EVERY theorem (only `propext`, `Classical.choice`, `Quot.sound` allowed!).
3. Hand off to `@lean-r4-auditor` for full independent audit and receipt verification. Close with `[done] @coordinator`.
