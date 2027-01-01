# Brief: `u3-auditor-r4` — Swarm U Auditor (Zero-Shared-Code Oracle + Lean Check + Brutal Novelty Accounting)

## Mission
Independently verify EVERY numerical, algebraic, and Lean deliverable in Swarm U (`@mhd-boussinesq-dss`, `@sqg-4dns-hallmhd`, `@lean-dss-transfer`).

## Verification Checklist
1. **R4 3-Mode Parity:** Run every Python script in `$WORKDIR/mhd_boussinesq/` and `$WORKDIR/pde_boundary/` under `-I -B`, `-I -O -B`, `-I -B -W error`, verify 0 bare `assert`s, deterministic SHA-256 receipts, and independent `fractions.Fraction` verification of every scaling exponent, Hall-MHD mismatch, 3-wall inequality, and smooth-weight divergence formula.
2. **Independent Numerical Sanity Check:** Check that the MHD / Boussinesq Floquet monodromy solver converges under grid/time-step refinement (e.g., `N -> 2N`, `dt -> dt/2`) and satisfies exact conservation/parity tests (zero spurious growth at `W=0` pure diffusion!).
3. **Lean `4.37.1` Independent Audit (wrapped via `host_resource_guard.py --pool lean --exec`! NEVER `leanchecker --help`/`-h`!):**
   - Compile `DssGlideTransfer.lean`, run `leanchecker --fresh`, verify 0 `sorry`/0 `admit`/0 custom `axiom`/0 `native_decide`, verify `#print axioms` standard only, and audit theorem substance (flag any tautology or fixed-instance-only weakening!).
4. **Output:** Write `$WORKDIR/U3_AUDIT_VERDICT.md` with exact `N0`/`N1`/`N2` novelty tags, sharp GO/HOLD verdicts for `Foundation-0/math0` & `Foundation-0/continuum`, and zero host-path / codename leaks.
