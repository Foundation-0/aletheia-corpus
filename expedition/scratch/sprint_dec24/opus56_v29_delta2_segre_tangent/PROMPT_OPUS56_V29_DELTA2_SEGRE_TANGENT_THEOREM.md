# Opus Wave 29 (Pure Math & Init-Only Lean 4.37.1): General `Delta = 2` Mod-4 (and Mod-`p^2`) Segre-Tangent Reachable-Set Theorem + Exact `47 -> 49` / `R -> R+2` Obstruction Test

**STRICT PURE-MATH SCOPE:** Pure multilinear algebra, finite-field tensor geometry, mod-4 / mod-`p^2` arithmetic lifting, and `Init`-only Lean 4.37.1 formalization.

- **Workspace:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent`
- **Deliverable dir (PR-ready for `Foundation-0/math0`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/deliverable`
- **Report (`--expect`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/OPUS56_V29_REPORT.md`

## Scientific Background (Read T^0 Primary Inputs First)
Inspect:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/deliverable/lean/Mod4Lifting/` (our Lean 4.37.1 proof of `even_sum_halves_rank_le` and `Delta >= max_i mu_i(D)`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/deliverable/data/seeds/` (all 7 binary matrix-multiplication schemes: `f444`, `optf444`, `path47`, `atgl`, `c3`, `f445`, `f445` / `optf445`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/deliverable/src/small_cases.py`
- If already complete, also read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/OPUS56_V28_REPORT.md` (do NOT modify V26 or V28!).

In the previous study, exhaustive enumeration on `2 x 2 x 2` showed that integer rank-1 pairs `x_1 + x_2 = 2 E` reach **exactly `244 / 256` tensors `E mod 2`**, equal to `sigma_2 ∪ Tan` (`190 + 136 - 82 = 244`), where `sigma_2` is the set of `F_2`-rank `<= 2` tensors and `Tan` is the Zariski tangent set of the Segre variety (`u'⊗v⊗w + u⊗v'⊗w + u⊗v⊗w'`, which includes the rank-3 W-state!). Meanwhile `optf444` has flattening rank-deficits `mu = (2, 2, 2)`, so flattening rank alone cannot decide whether an unrestricted local `47 -> 49` (`Delta = 2`) mod-4 lift of `optf444` exists!

## Three Tight, High-Impact Objectives (Single Focused Pure-Math Strike)

### Objective 1 — General Dimension-Free & Order-Free Theorem in `Init`-Only Lean 4.37.1 (`Delta2SegreTangent`)
Prove in **`Init`-only Lean 4.37.1** (ZERO Mathlib, `packages = []`, ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`, `lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` exit 0, `#print axioms` ONLY `[propext, Classical.choice, Quot.sound]`):
1. **Main Theorem (`delta2_mod4_iff_secant_or_tangent`):** For **ARBITRARY** dimensions `a, b, c : Nat` and **EVERY** tensor `E : Fin a -> Fin b -> Fin c -> ZMod2` (using `Bool` / `Nat % 2` in `Init`-only Lean):
   There exist two integer rank-1 tensors `x_1 = u_1 ⊗ v_1 ⊗ w_1` and `x_2 = u_2 ⊗ v_2 ⊗ w_2` over `Int` with `x_1 + x_2 ≡ 2 * E (mod 4)` (or exactly `x_1 + x_2 = 2 * E_Z` with `E_Z mod 2 = E`) **IF AND ONLY IF** `E ∈ sigma_2(a,b,c) ∪ Tan(a,b,c)`!
   - Check EVERY subtlety carefully! Does `Tan(a,b,c)` include the `u ⊗ v ⊗ w` diagonal term `u⊗v⊗w + a'⊗v⊗w + u⊗b'⊗w + u⊗v⊗c'`? Notice `(u + a') ⊗ v ⊗ w + u ⊗ b' ⊗ w + u ⊗ v ⊗ c'` absorbs `u⊗v⊗w` into `a' := a' + u`! Verify BOTH directions (`=>` NECESSITY AND `<=` SUFFICIENCY, including edge cases when one or both `x_i ≡ 0 (mod 2)`!).
   - Verify whether `sigma_2 ∪ Tan` is strictly invariant under `GL(a, F_2) × GL(b, F_2) × GL(c, F_2)` (provable directly from definition!).
2. **General Prime-`p` Extension (`delta2_mod_p2_iff_secant_or_tangent`):**
   - For ANY prime `p` (or odd prime `p` separately from `p=2`, checking carefully whether `p=2` vs odd `p` differs on the `u⊗v⊗w` cross-term since `(-1)^3 = -1` for odd `p` so `(u+p a_1)⊗(v+p b_1)⊗(w+p c_1) - (u+p a_2)⊗(v+p b_2)⊗(w+p c_2)` gives ZERO diagonal term while for `p=2`, `1+1 = 2` adds `u⊗v⊗w` which is STILL in `Tan`!):
   - Prove the exact bidirectional characterization `x_1 + x_2 ≡ p * E (mod p^2) <=> E mod p ∈ sigma_2(F_p) ∪ Tan(F_p)` (checking the scalar-unit ambiguity `u_2 ≡ c_u u_1`, `v_2 ≡ c_v v_1`, `w_2 ≡ c_w w_1` with `c_u c_v c_w ≡ -1 (mod p)`!!). Prove BOTH directions cleanly in `Init`-only Lean 4.37.1!
3. **Exact Polynomial / Algebraic Obstruction for `E ∉ sigma_2 ∪ Tan`:**
   - What exact computable criterion certifies `E ∉ sigma_2 ∪ Tan`? Notice:
     - Every `E ∈ sigma_2 ∪ Tan` has ALL THREE flattening ranks `<= 2` (proved in Lean!).
     - Even sharper: if `E ∈ Tan(u, v, w)` has flattening ranks `(2, 2, 2)`, then `u` lies in the 2D mode-1 image, `v` in the 2D mode-2 image, `w` in the 2D mode-3 image, AND the `2 × 2 × 2` core tensor of `E` in ANY basis of its `(2, 2, 2)` flattening images MUST be one of the `244/256` reachable `2×2×2` tensors (never one of the **12 forbidden `2×2×2` non-tangent rank-3 tensors**, i.e., `E` has NO `2×2×2` projection isomorphic to the 12 forbidden rank-3 tensors — wait: for a `(2,2,2)` flattening-rank tensor over `F_2`, its core IS a unique `GL_2^3`-orbit in `F_2^{2×2×2}`! Over `F_2`, there are ONLY **2** orbits of `(2,2,2)` flattening-rank tensors of tensor rank 3: the W-state orbit (size `|Tan \ sigma_2|` = `54`!) and the **12-element non-tangent orbit** (Cayley hyperdeterminant `Det(T) = 1`?! Check the exact Cayley `2×2×2` hyperdeterminant over `F_2`!!)!).
   - **WAIT A SECOND — CHECK CAYLEY'S `2×2×2` HYPERDETERMINANT `Det(T) ∈ F_2`!!**
     In `F_2^{2×2×2}`, `Det(T) = (t_000 t_111 + t_001 t_110 + t_010 t_101 + t_100 t_011)^2 + ...` — over `F_2`, does **`Det(T) = 0 <=> T ∈ sigma_2 ∪ Tan`**?! Count: `|GL_2(F_2)|^3 / stab`! `|F_2^{2×2×2}| = 256`, `256 - 244 = 12`! Check whether the **12 forbidden tensors in `F_2^{2×2×2}` are EXACTLY `{T : CayleyHyperdet(T) = 1}`** (or the `F_4`-conjugate rank-2 orbit `x_0⊗x_0⊗x_0 + x_1⊗x_1⊗x_1` over `F_4`, which splits over `F_4` with `Det = 1` over `F_2`!!)!
   - **IF `E ∈ sigma_2 ∪ Tan <=> (all 3 flattening ranks <= 2) AND (when all 3 flattening ranks = 2, the 2×2×2 core has Cayley hyperdeterminant 0 over F_2)`** — PROVE THAT EQUIVALENCE IN `Init`-ONLY LEAN 4.37.1!! That would turn `Delta = 2` mod-4 liftability into an **EXACT CLOSED-FORM POLYNOMIAL + RANK INVARIANT FOR ALL DIMENSIONS `(a, b, c)`**!!

### Objective 2 — Independent Exhaustive Computational Verification (`2×2×2`, `2×2×3`, `2×3×3`)
- Write zero-bare-assert Python + `-Wall -Wextra -Werror` C++ (`static_cast<std::size_t>` on ALL index products!) verifiers confirming:
  - `2×2×2` exact census (`244/256` vs `12/256`, exact match against Cayley hyperdeterminant over `F_2` AND over `F_3` for `p=3`!).
  - `2×2×3` exact exhaustive census over `F_2` (`2^{12} = 4,096` tensors!): confirm 100% agreement between (a) direct `x_1 + x_2 ≡ 2E (mod 4)` reachability, (b) `sigma_2 ∪ Tan`, and (c) the Lean-proved flattening-rank + `2×2×2` core Cayley hyperdeterminant criterion!
  - `2×2×2` over `F_3` (`3^8 = 6,561` tensors!): verify exact `p=3` `x_1 + x_2 ≡ 3E (mod 9)` reachability vs `sigma_2(F_3) ∪ Tan(F_3)` and Cayley hyperdeterminant over `F_3`!

### Objective 3 — Immediate Application to `optf444` (and `f444`, `path47`, `atgl`, `c3`, `f445`, `optf445`) `R -> R+2` (`Delta = 2`) Mod-4 Lifting!
- Apply our brand-new **Cayley-Hyperdeterminant + `(sigma_2 ∪ Tan)` Criterion** directly to the `optf444` defect tensor (whose flattening deficits are `mu = (2, 2, 2)`, where flattening rank alone failed to rule out `47 -> 49`!):
  - Check whether `optf444` (and every other `mu = (2,2,2)` cell among the 7 binary FMM schemes!) admits ANY affine perturbation `E = D + sum_r c_r (u_r ⊗ v_r ⊗ w_r)` inside `sigma_2 ∪ Tan` — OR whether the **Cayley hyperdeterminant obstruction** blocks `47 -> 49` for `optf444` (or reveals an explicit `Delta = 2` local mod-4 lift candidate for `optf444`!)!
  - Report honestly with exact witnesses/certificates and Law-4 novelty tags (`N0`/`N1`/`N2 provisional`).

## Mandatory Hygiene & Verification Checklist (Zero-Error First-Run PR Quality)
- **Lean 4.37.1:** `lean-toolchain` = `leanprover/lean4:v4.37.1`, `lake-manifest.json` `packages = []`, ZERO Mathlib, `lake build --wfail` clean, `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta2SegreTangent` exit 0, `#print axioms` ONLY standard axioms, save logs in `deliverable/lean/`, DELETE `.lake/` before generating `SHA256SUMS`!
- **Python & C++:** ZERO bare `assert`s (AST check), pass `-I -B`, `-I -O -B`, `-I -B -W error` with identical output, all C++ compiles with `-O3 -std=c++20 -Wall -Wextra -Werror` and ALL signed/unsigned index multiplications explicitly cast to `std::size_t` (0 CodeQL alerts; delete temp binaries!).
- **Prose & Privacy:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`; run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0 PASS`). Zero internal IDs (`OPUS56`, `V29`, `V26`, `LPI-*`, `SOP-*`, `CLOUD*`, `LOCAL*`), zero `/home/<user>` paths, zero model/vendor names inside `deliverable/`.
- **Manifest:** Generate `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` `100% OK`.
- **Report (`OPUS56_V29_REPORT.md`):** Concise (`<= 60` lines) executive summary of Lean theorems, `2×2×2` / `2×2×3` / `F_3` exact counts, Cayley hyperdeterminant equivalence, `optf444` `47 -> 49` verdict, and verification receipts.
