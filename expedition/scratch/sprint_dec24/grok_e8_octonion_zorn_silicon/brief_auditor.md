# Brief: `zorn-auditor-r4` — Swarm W Auditor (Zero-Shared-Code Oracle + Guarded Lean Check + Novelty Gate)

## Mission
Adversarially audit EVERY artifact in Swarm W (`@e8-zorn-engineer`, `@ramification-theorist`, `@lean-zorn-octonion`).

## Verification Checklist
1. **R4 3-Mode Parity:** Run all Python scripts in `$WORKDIR/` under `-I -B`, `-I -O -B`, `-I -B -W error`, verify 0 bare `assert`s, deterministic SHA-256 receipts, and zero `/home/` or internal-codename leaks.
2. **Independent Algebraic Audit:** Independently verify `Phi_p` isomorphism across ALL `53/53` odd primes `p <= 251`, Coxeter `E_8` half-integer scaling & `p=2` behavior, exact `N x N` octonion matrix CRT parity (`0` error at `180b`/`256b`), and check every GEMM-count claim so no invalid bilinear rank shortcut slips through!
3. **Guarded Lean `4.37.1` Audit (`host_resource_guard.py --pool lean --exec`, NEVER `leanchecker --help`/`-h`!):**
   - Verify `ZornOctonionSilicon.lean` compiles (`rc=0`), passes `leanchecker --fresh` (`rc=0`, `0B`), has 0 `sorry`/0 `admit`/0 custom `axiom`/0 `native_decide`, passes `#print axioms` (standard only), AND has genuine universally quantified theorems (composition law, alternative/Moufang laws, mod-`p` isomorphism, CRT soundness — ZERO `N0` boilerplate!).
4. Write `$WORKDIR/ZORN_E8_AUDIT_VERDICT.md` with exact SHA-256 receipts, `N0`/`N1`/`N2` verdict, and clear GO/HOLD recommendation for `Foundation-0/math0` and `Moissanite-Labs/kernels`.
