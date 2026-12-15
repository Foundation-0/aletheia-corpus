Pure-mathematics and Pure-`Init` Lean 4 (`v4.36.0`, ZERO Mathlib, ZERO axioms `[]`) formal-verification build strike: **`U-E6-LEAN` — `TropicalValuationCone.lean` (Bridge $\gamma$ crossing Artin–Schreier Wall `W-I` via Tropicalization + Bedrock Wall `W-V` Kernel Proof + `InertStaircaseCone` ($r \ge 5$) + Exact Newton-Polygon Slope Duality)**.

**SPEED NOTE:** `lakefile.toml` and `lean-toolchain` are already created in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean/`. Read only the relevant Lean spec section of `E6_TROPICAL_CROSSING_PEEL.md`, write `TropicalValuationCone.lean` immediately, compile with `flock /tmp/lean_build.lock lake build` + `leanchecker --fresh`, and seal `FINDINGS.md` + `u_e6_lean_receipt.txt`!

### Strict Scope & Hygiene Rules
- Pure mathematics / pure-`Init` Lean 4 formal verification ONLY (zero ML/RL/quant/kernel code).
- **ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`, ZERO `partial`, ZERO `Classical.choice`/`propext`/`Quot.sound` in final `#print axioms` (`[]` ONLY — axiom-free pure `Init`!).**
- **ZERO internal tracking IDs** (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `U-E6-*`), **ZERO `/home/` host paths**, and **ZERO AI/model/CLI names** inside any `.lean`, `lakefile.toml`, `README.md`, or `FINDINGS.md` file!
- Wrap `lake build` and `$HOME/.local/bin/leanchecker --fresh` under `flock /tmp/lean_build.lock` (do NOT pass `-j 1` on Lean `v4.36.0`). Pure-`Init` Lean 4 builds use `<200 MB` RAM and finish in `<15s`.

### Primary Source Spec to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/E6_TROPICAL_CROSSING_PEEL.md` (especially the `TropicalValuationCone.lean` Bridge $\gamma$ spec, Bedrock Wall `W-V` kernel theorem, Newton-polygon critical slope $\mu_{\mathrm{crit}}(p) = (p-4)/(p-3)$, and `InertStaircaseCone` $r \ge 5$ strict dominance proof!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/lean-toolchain` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/lakefile.toml` (copy exact Lean `v4.36.0` pure-`Init` toolchain setup!).

### Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean/`
1. Clean pure-`Init` Lean `v4.36.0` package (`lean-toolchain`, `lakefile.toml`, `TropicalValuationCone.lean`) proving ALL of the following with `#print axioms` strictly `[]` (no axioms at all!):
   - **Section 1 — Tropical Semiring `TropVal` ($\mathbb{Z}\cup\{\infty\}$ with $\min, +$):**
     - `TropVal` inductive (`fin (z : Int)` | `inf`), total order `le`, `tropAdd` ($\min$), `tropMul` ($+$).
     - Complete algebraic laws: commutativity, associativity, idempotence (`a ⊕ a = a`), identity elements (`inf` for `⊕`, `fin 0` for `⊙`), absorption, distributivity (`a ⊙ (b ⊕ c) = (a ⊙ b) ⊕ (a ⊙ c)`), monotonicity.
   - **Section 2 — Ultrametric Valuation Bridge $\gamma$ (`ValuatedRing` / `StrictDominanceCert`):**
     - Structure capturing an abstract non-Archimedean valuation `v : R → TropVal` (`v 0 = inf`, `v (-x) = v x`, `v (x + y) ≥ min (v x) (v y)`, `v (x * y) = v x ⊙ v y`).
     - **Theorem `strict_dominance_eq` (Ultrametric Zero-Collar Strictness):** If `v x < v y` (strict inequality, i.e. OFF the tropical hypersurface $\Sigma_{\mathrm{trop}}$), then `v (x + y) = v x` — **EXACT equality with ZERO collar error and ZERO residue bits!**
     - **Theorem `sum_strict_dominance` (Multi-term Tropical Cone Certificate):** For any list of terms with a unique strict minimum `m`, `v (sum xs) = m`.
     - **Theorem `cancellation_forces_tropical_hypersurface`:** Whenever `v (x + y) > min (v x) (v y)` (strict valuation jump / supercongruence cancellation), we MUST have `v x = v y` (i.e., the pair lies ON $\Sigma_{\mathrm{trop}}$!).
   - **Section 3 — Bedrock Wall `W-V` (Phase-Erasure Blindness & Witt-Level Hierarchy):**
     - **Theorem `trop_blind_to_cancellation_depth`:** Construct explicit parameterized exact-$\mathbb{Z}$ witness pairs `(a, b₁)` and `(a, b₂)` for arbitrary prime $p \ge 2$ and arbitrary lift depth $k \ge 1$ (e.g., `a = p^m`, `b₁ = p^m`, `b₂ = -p^m + p^(m+k)` or explicit `p`-adic valuation function on `Int` / divisibility `p^d ∣ n`!) proving:
       (i) Identical termwise valuations `v_p(a) = v_p(b₁) = v_p(b₂) = m`,
       (ii) Yet `p^(m+k) ∣ (a + b₂)` while `¬ (p^(m+1) ∣ (a + b₁))` (for $p \ge 3$)!
       This formally proves in Lean 4's kernel that **bare tropicalization (`W_0`) CANNOT separate cancellation depth $k \ge 1$**, and generalize cleanly to **Level-$k$ residue blindness** (`a + b` agrees mod $p^{m+k-1}$ yet splits at $p^{m+k}$)!
   - **Section 4 — Angular Component Lift (`W_1` Hyperfield / `AngularComponentLift`):**
     - Exact divisibility theorem over $\mathbb{Z}$: if `x = p^m * u` and `y = p^m * w` with `¬ (p ∣ u)` and `¬ (p ∣ w)`, then `p^(m+1) ∣ (x + y) ↔ p ∣ (u + w)`!
     - Exact separation: if `¬ (p ∣ (u + w))` (non-cancelling leading residue in $\mathbb{F}_p^\times$, matching Wave 4 Regime B `2+2≡4 mod 5` and `2+1≡3 mod 7`), then `v_p(x + y) = m` exactly!
   - **Section 5 — Track 1A Wave 4 Applications (Pure $\mathbb{Z}$-Order Tropical Dominance!):**
     - **Theorem `inert_staircase_strict_dominance`:** For ALL $r \ge 5$, `(5 * r) / 2 - 2 < 3 * r - 4` (strictly OFF $\Sigma_{\mathrm{trop}}$!), whereas at $r = 4$ we have exact tie `(5 * 4) / 2 - 2 = 8 = 3 * 4 - 4` (unique vertex ON $\Sigma_{\mathrm{trop}}$!), and deduce the two-step ultrametric recurrence valuation equality for ALL $r \ge 5$ directly from `strict_dominance_eq`!
     - **Theorem `faulhaber_newton_polygon_slope`:** For every integer $p \ge 5$, verify in exact integer cross-multiplied form (no `Rat` import needed!) that the vertex $(p, p - 1)$ sits strictly below the naive line from $(3, 3)$ with slope $1$ (since $(p - 1) - 3 = p - 4 < p - 3$), and that the dual Legendre–Fenchel linear functional `(p - 3) * y - (p - 4) * x` achieves exact equal minimum `3` at BOTH `(3, 3)` and `(p, p - 1)`, and strictly exceeds `3` at every interior integer vertex `(d, d)` for `3 < d < p`!
   - **Section 6 — Concrete Axiom-Free Instantiations & Kernel `#print axioms` Audit:**
     - Concrete `p`-adic divisibility checks + `#print axioms` on EVERY major theorem proving `0` axioms (`[]`!).
2. Build and verify cleanly:
   - `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean && flock /tmp/lean_build.lock lake build`
   - `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean && flock /tmp/lean_build.lock "$HOME/.local/bin/leanchecker" --fresh TropicalValuationCone`
   - Capture build + `leanchecker --fresh` + `#print axioms` output into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean/lean_verify.log`!
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean/TropicalValuationCone.lean` (must PASS!).
3. Write a concise `FINDINGS.md` (`<=30` lines, zero internal IDs/host paths/AI names) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/e6_tropical_lean/FINDINGS.md`, AND a compact `<=12`-line receipt in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_lean_receipt.txt` with Theorem count, `lake build` RC, `leanchecker --fresh` RC, `#print axioms` status (`[]`), file SHA-256s, and `aletheia audit-check` status.
