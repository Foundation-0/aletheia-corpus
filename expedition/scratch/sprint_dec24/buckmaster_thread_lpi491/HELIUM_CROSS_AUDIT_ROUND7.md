# HELIUM Cross-Family Audit — Round 7 (`LPI-491`)

Independent Lean `4.37.1` (`commit 6be762c4573d467cf3159beda61a8e74cc269a36`) compilation + `leanchecker --fresh` verification (guarded via `host_resource_guard.py --pool lean`, isolated `/tmp/lean_r7_*` dirs) + R4 3-mode verification for Swarms M and J.

*(Swarms C `grok_lean_trophy_factory` and M `grok_emad_diffusion_bridge` had no `.lean` files on disk at audit time.)*

---

## 1. Pure-`Init` Lean `4.37.1` + `leanchecker --fresh` Audit

| # | Module | SHA-12 | Lines | Imports | `sorry`/`admit`/`axiom`/`native_decide` | Thms | `lean` rc | `leanchecker --fresh` rc | Verdict |
|---|---|---|---:|---|---|---:|---:|---:|---|
| 1 | `SignedComplexTorsionUniversality.lean` | `5ef7c0f17245` | 562 | `Init` | `0 / 0 / 0 / 0` | 50 | **`0`** | **`0`** | **`READY_TO_SHIP`** |
| 2 | `WittCarryObstruction.lean` | `f7d2d46b9743` | 208 | *(prelude)* | `0 / 0 / 0 / 0` | 34 | **`0`** | **`0`** | **`READY_TO_SHIP`** |
| 3 | `AlignedRnsSoundness.lean` | `740500503e8f` | 1,044 | `Init` | `0 / 0 / 0 / 0` | 69 | **`1`** | — | **`NEEDS_FIX`** |
| 4 | `SignedTreeInertia.lean` | `8bcba6098b5a` | 634 | `Init` | `0 / 0 / 0 / 0` | 68 | **`1`** | — | **`NEEDS_FIX`** |
| 5 | `ForcedGCLMSQGHopf.lean` | `56a58757d321` | 389 | `Init` | `0 / 0 / 0 / 0` | 39 | **`1`** | — | **`NEEDS_FIX`** |

*Axiom check on `SignedComplexTorsionUniversality.lean`:* `#print axioms` shows only `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
*`WittCarryObstruction.lean`:* 0 imports, 0 warnings, 0 bytes stdout/stderr on both `lean` and `leanchecker --fresh`.

### Exact Compiler Errors on the 3 `NEEDS_FIX` Files

1. **`AlignedRnsSoundness.lean` (`grok-buckmaster-lean-foundations`) — 2 errors:**
   - `L481:4`: `Eq.symm (scaled_shift_mul t emin anchor hmin hanch hle)` has type `t.mant * pow2 (t.exp - anchor).toNat * quantum anchor emin = scaled t emin`, expected `scaled t emin = ...` (drop `Eq.symm`!).
   - `L517:59`: `rewrite` failed — pattern `(↑?n).natAbs` not found in `t.mant.natAbs * Int.natAbs 2 ^ (t.exp - emin).toNat % (2 ^ (anchor - emin).toNat).natAbs = t.mant.natAbs * 2 ^ α % 2 ^ (α + δ)`.
   - *(Warnings: unused `hS` at L282, unused `hmin` at L469.)*
2. **`SignedTreeInertia.lean` (`grok-buckmaster-lean-foundations`) — 1 error:**
   - `L632:2`: ``error: `grind` has failed, use `+verbose` to obtain diagnostic information``.
   - *(Warnings: unused `Bool.and_eq_true_iff` at L366, unused `List.getD_cons_zero` at L562, unused `h` at L610.)*
3. **`ForcedGCLMSQGHopf.lean` (`grok-lean-factory-w2`) — multiple `Rat` `rfl`/`decide` errors in Lean `4.37.1`:**
   - `L80:50`: `rfl` failed on `pythagorean 3 = 3 / 5`.
   - `L84:8`: `rfl` failed on `(3 : Rat) * (1 / 3) = 1`.
   - `L90:2`: `decide` stuck reducing `Rat.instDecidableLt` on `lower19 < A ∧ A < A + 1 / 10 ^ 40 ∧ ...`.
   - *(Warnings: deprecated `if_neg` L54, `if_pos` L58 → use `ite_eq_right` / `ite_eq_left`.)*
   - Fix: state/prove numeric equalities and inequalities via integer cross-multiplication (`Int` / `Nat`) or explicit `Rat` lemmas, since pure-`Init` `Rat` division does not reduce under `rfl`/`decide` in Lean `4.37.1`.

---

## 2. Standalone R4 3-Mode Python Verification (Swarms M & J)

| Swarm | Script | Size (B) | File SHA-12 | Bare `assert` | `I-B` | `I-O-B` | `I-B-Werr` | Out SHA-16 | Verdict |
|---|---|---:|---|---:|---:|---:|---:|---|---|
| **M** | `emad_diffusion_bridge_kernel.py` | 34,077 | `8c71df42d1eb` | 0 | `0` | `0` | `0` | `2a5944a6a4dbae26` | **PASS** (0 floats, `PLANTED caught 9/9`) |
| **J** | `exterior_census_mech_a.py` | 33,128 | `cfb7fc4c8d67` | 0 | `0` | `0` | `0` | `aad01268597a51ad` | **PASS (FIXED!)** |
| **J** | `mhd_glide_dynamo_probe.py` | 26,313 | `66995a33a3f0` | 0 | **`1`** | **`1`** | **`1`** | `3cdc826592827ac7` | **FAIL (L276 `exp_pos series not contracted`)** |
