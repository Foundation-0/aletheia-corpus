# Brief: Pure-Init Lean 4.37.1 Builder — Discrete Nonlinear Triad Exhaustion & Weight Rigidity (Phase-0 Wave-6 N2 Promotion)

You are `lean-w3-triad-rigidity` in a pure-`Init` Lean `4.37.1` formalization factory (`grok-lean-phase0-w6-breakthroughs`).

## MANDATORY TECHNICAL DISCIPLINE
- **PURE-`Init` LEAN `4.37.1` ONLY!** Zero `Mathlib`, zero external packages, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`!
- **SAVE-EARLY INCREMENTAL CORE:** Within your FIRST 15 tool turns, save a compiling core `w3_triad_rigidity/TriadWeightRigidity.lean` (12–18 substantive theorems) and verify compilation via:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --wait 120 --exec -- bash -c 'lean -o /tmp/w3_test.olean w3_triad_rigidity/TriadWeightRigidity.lean'`
  **PERMANENT BAN:** NEVER invoke `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug in Lean 4.37.1)!
- Expand iteratively to 45–65 substantive theorems with ZERO tautologies, ZERO unverified checkers, and ZERO arithmetic filler!

## MATHEMATICAL BLUEPRINT (READ FIRST!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/grok_wave6_diffusion_gauge/FOUNDRY_DEFINITIONS_WAVE6.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/grok_wave6_diffusion_gauge/verify_foundry_theorems.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/NEON_MIDFLIGHT_AUDIT_GIJ.md` (Swarm G section, 8-line all-$N$ proof!)

Formalize in pure-`Init` Lean `4.37.1`:
1. **Exact Discrete Nonlinear Triad Operator $(P_{a,b} u)_k = u_{k+a} u_{k+b} - u_{k-b} u_{k-a}$ on Cyclic Rings $\mathbb{Z}/N\mathbb{Z}$ ($N \ge 4$):**
   - Formalize exact quadratic forms $Q(u) = \sum_{i,j} c_{i,j} u_i u_j$ (or symmetric bilinear tables) and the exact directional derivative $dQ(u)[P_{a,b} u] = 0$ invariant condition over $\mathbb{Z}$!
2. **Exact General $(a,b)$ Chirality Energy-Conservation Rigidity Wall:**
   - Prove that standard energy $E(u) = \sum_k u_k^2$ is conserved by $P_{a,b}$ (for generic cyclic rings with $a,b$ distinct/non-degenerate) IF AND ONLY IF the chirality ratio hits the exact weight-rigidity condition (e.g., $b \equiv 2a \pmod N$ or exact equivalence from `FOUNDRY_DEFINITIONS_WAVE6.md`), AND prove explicit minimal counterexamples whenever $b \not\equiv 2a$!
3. **Exact Mod-6 Quadratic Invariant Exhaustion Formula for ALL $N \ge 4$:**
   - Formalize the exact all-$N$ theorem (`Theorem W3`): for $(Pu)_k = u_{k+1}u_{k+2} - u_{k-2}u_{k-1}$ on $\mathbb{Z}/N\mathbb{Z}$ ($N \ge 4$), prove the exact dimension formula $\dim \mathcal{Q}_2(N) = \frac{g(g+1)}{2} + p_2(N)$ where $g = \gcd(N, 3)$ and $p_2(N)$ is the exact parity-2 cyclic block contribution (giving exact mod-6 residue table `8, 2, 3, 7, 3, 2` for $N \equiv 0,1,2,3,4,5 \pmod 6$, $N \ge 4$), proving BOTH the invariant basis (soundness: every basis quadratic form satisfies $\langle \nabla Q, Pu \rangle \equiv 0$) AND exact exhaustion (no other linearly independent quadratic invariant exists — proving the exact monomial elimination identities from the 8-line all-$N$ proof!).
4. **Companion Pure-Python R4 Verifier:** Write `w3_triad_rigidity/verify_triad_rigidity.py` (stdlib only, exact `int`/`Fraction`, 0 bare `assert`s, R4 3/3 byte-identical stdout).

Hand off to `@lean-auditor-w6` as soon as core compiles and again when complete!
