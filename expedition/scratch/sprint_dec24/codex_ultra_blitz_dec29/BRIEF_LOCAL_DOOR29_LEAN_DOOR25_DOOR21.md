# Door 29 — Pure-`Init` Lean 4.37.1 Formalization of Door 25 (Octonion & Fano Exact Tensor-Rank Records) + Door 21 (Killing–Cartan Coxeter Prime Collapse)

**Model/Role:** `gpt-6.3-astra --thinking ultra` (local pure-`Init` Lean `v4.37.1` formalization).
**Target Working Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door29_lean_door25_door21`
**Toolchain:** `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean`, `lake`, and `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker`.
**Strict Constraints:**
- ZERO Mathlib! Pure Lean `Init` ONLY (`lean-toolchain` = `leanprover/lean4:v4.37.1`).
- ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide` (use kernel `decide`, algebraic proofs, `omega`, `simp`, `rfl` ONLY — verify via `#print axioms` that every theorem depends ONLY on standard Lean axioms or zero axioms!).
- ZERO repo clones (`git clone` forbidden). Build a clean standalone Lake project in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door29_lean_door25_door21/lean_project/`.
- Keep GPU untouched (`CUDA_VISIBLE_DEVICES=""`).

## Source Materials to Formalize (READ EXACT FILES FIRST!)
1. **Door 25 (Octonion & 7D Fano Exact Bilinear Tensor Rank):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door25_octonion_fano_record_hunt/DOOR25_OCTONION_FANO_RECORD_HUNT_REPORT.md`
   - Plus the exact witness scripts/JSONs in that directory (`ls` first!).
   - Formalize exact kernel-verified theorems proving:
     - **Split Octonions $\mathbb{O}_s$ (`Z21`):** Exact rank-`21` pure-ternary (`{-1, 0, +1}`) Zorn vector-matrix bilinear decomposition matching the exact split-octonion multiplication tensor entry-by-entry (`8 x 8 x 8 = 512` exact integer tensor equations verified in Lean's kernel with ZERO `native_decide`!).
     - **Compact 7D Fano Cross Product (`F20` rational & `F21` pure-ternary):** Exact rank-`20` cleared-denominator integer bilinear identity AND exact rank-`21` pure-ternary (`{-1, 0, +1}`) identity matching all `7 x 7 x 7 = 343` Fano cross-product structure constants!
     - **Compact Octonions $\mathbb{O}$ (`O24` rational & `O28` pure-ternary):** Exact rank-`24` cleared-denominator integer bilinear identity AND exact rank-`28` pure-ternary identity matching all `512` Cayley–Dickson octonion structure constants!
     - **Tightened Lower Bounds (`LB >= 17` for $\mathbb{O}_s$, `LB >= 15` for Fano, `LB >= 18` for $\mathbb{O}$):** Formalize the exact substitution-method / Alder–Strassen / rank-reduction lower-bound proof certificates from Door 25 cleanly in pure-`Init` Lean `v4.37.1`!
2. **Door 21 (Killing–Cartan All-Rank Coxeter Prime Collapse):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door21_killing_cartan_coxeter_collapse/LEAN_PROOF_BLUEPRINT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door21_killing_cartan_coxeter_collapse/DOOR21_KILLING_CARTAN_COXETER_COLLAPSE_REPORT.md`
   - Formalize the core all-rank structural theorems from `LEAN_PROOF_BLUEPRINT.md`:
     - Exact pigeonhole lower support: for any `a : Fin r -> Nat` with `sum a = r * h`, there exists `i` with `a i >= h`, hence `h! | prod (a i)!` (so every prime `q <= h` divides `M`!).
     - Exact classical witness prime-cutoff bound: every prime factor of `|T| = K^2 * d^(n*h) * n! * (h!)^n` is `<= h` (for `A_n, B_n, C_n, D_n` with their exact `(K, d, h)` parameters!).
     - Exact exceptional-type (`G_2, F_4, E_6, E_7, E_8`) Coxeter vs dual-Coxeter table (`h = 6, 12, 12, 18, 30` vs `h^v = 4, 9, 12, 18, 30`), explicit `m = r * h`, height-product factorizations, and sharp prime-support equivalence `{q prime | q <= h}`!

## Mandatory Build & Verification Gates
1. `lake build` -> exit code `0`, ZERO warnings, ZERO `sorry`.
2. Run `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` on EVERY compiled `.olean` module -> ALL exit code `0`!
3. Run a `#print axioms` verification module confirming ZERO custom axioms, ZERO `sorryAx`, ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide` strictly forbidden!).
4. Compute exact SHA-256 of every `.lean` file and write a concise, complete receipt & summary report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door29_lean_door25_door21/DOOR29_LEAN_FORMALIZATION_REPORT.md`
