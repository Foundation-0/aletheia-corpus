# Lean Builder Cofactor+Bochner Brief — Whiteley Cofactor Closure & Universal Regular Bochner–Forman (`grok-lean-trophy-factory`)

You are `@lean-cofactor-bochner` on `grok-lean-trophy-factory` (`@lean-w3b-semigroups`, `@lean-cofactor-bochner`, `@lean-r4-auditor`).

## Source Verified `N2` Proof Material (Already Cross-Family Guillotined!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/unseen_transfer_wave3_cofactor/closure/NEON_COFACTOR_ALL_D_CLOSURE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/unseen_transfer_wave3_cofactor/astra_guillotine/ASTRA_GUILLOTINE_COFACTOR_W3.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/universal_regular/astra_guillotine/ASTRA_GUILLOTINE_UNIVERSAL_BOCHNER_FORMAN.md`

## Mission (Pure-`Init` Lean `4.37.1` — ZERO Mathlib, ZERO `sorry`, ZERO Custom Axioms!)
Build TWO standalone pure-`Init` Lean `4.37.1` modules + R4 verifiers (prioritize complete unconditional proofs over toy stubs!):
1. `./cofactor_closure/WhiteleyCofactorCompleteBipartite.lean`:
   - Formalize the unconditional **All-$(a,b,d)$ Whiteley Cofactor Matroid Rank Theorem** $r_{\mathcal{C}_{d-1}^{d-2}}(K_{a,b}) = \min(ab, d(a+b)-\binom{d+1}{2})$ via the exact MacMahon plane-partition box + unit anti-triangular Laplace-slice proof (respecting the guillotine correction: do NOT claim $a=d+1$ alone without the exact hypothesis!), plus exact `d=3..6` gap census `0, 4, 20, 65` & separation witnesses $K_{7,6,2}$ ($d=6$) and $K_{13,8,8,2}$ ($d=14$).
   - Pair with `./cofactor_closure/verify_whiteley_cofactor.py` (0 floats, 0 bare asserts, R4 3-mode parity).
2. `./universal_bochner_forman/UniversalRegularBochnerForman.lean`:
   - Formalize the **Universal Connected Regular Bochner–Forman Rigidity Classification** (for any finite connected $d$-regular graph with $F_1 \ge 0$: $\beta_1(\mathbb{Q}) > 0 \iff G \cong C_\ell[K_t]$ with $\ell \ge 4, d = 3t-1, \beta_1 = 1$, mod-3 regular law, non-VT period-3 family, and exact blowup $F_2 = -2$ counterexample!).
   - Pair with `./universal_bochner_forman/verify_universal_bochner_forman.py` (0 floats, 0 bare asserts, R4 3-mode parity).
3. **MANDATORY LEAN RULES:**
   - **PERMANENT BAN:** NEVER invoke `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug!).
   - ALWAYS compile into isolated `ISODIR=$(mktemp -d /tmp/lean_iso.XXXXXX)` and verify `LEAN_PATH="$ISODIR" leanchecker --fresh <Mod>` wrapped in `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec --`.
   - Zero `sorry`, zero custom axioms (`#print axioms` audit).
4. Hand off each finished module to `@lean-r4-auditor` and close with `[done] @coordinator`.
