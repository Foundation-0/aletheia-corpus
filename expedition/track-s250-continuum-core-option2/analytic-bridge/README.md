# Isolated Tier-1 Classical Companion (`analytic-bridge/`)

> **Status:** `SPEC_ONLY_PENDING_PINNED_MATHLIB_BUILD` (zero `.lean` files claiming live Mathlib compilation exist in this directory yet; all machine-checked proofs in this track live in offline Tier-0 `../core/`).

## Purpose & 5-Layer Zero-Leak Firewall

`analytic-bridge/` is the strictly isolated **Tier-1 Audited Classical Companion** of the Option-II Two-Tier Continuum Architecture (`Tier-0 Pure-Init` $\hookrightarrow$ `Tier-1 Classical`). It houses continuous real/complex analysis theorems that genuinely require Mathlib (`Classical.choice`, `Filter.Tendsto`, Lebesgue/Fourier integration, and smooth $C^1/C^2$ manifolds) without contaminating the offline Tier-0 kernel in `../core/`.

The **5-Layer Zero-Leak Firewall** is enforced structurally and mechanically:

1. **Lake Package Separation:** `../core/lake-manifest.json` MUST remain `"packages": []` with zero `[[require]]` entries in `../core/lakefile.toml`. `analytic-bridge/` is never a dependency of `../core/`.
2. **One-Way Read-Only Import (`Tier-1 -> Tier-0` ONLY):** `analytic-bridge/` depends read-only on `../core` (`ContinuumCore`), while `../core/` contains zero references to `AnalyticBridge`, `Mathlib`, `Batteries`, `Aesop`, `Qq`, or `Std.Tactic.BVDecide`. Formalized in `ContinuumCore.ContinuumBridge.firewall_transitive_closure`.
3. **Separate Verification Lanes:** Tier-0 compiles and passes `VerifyAxioms.lean` 100% offline (`[propext, Quot.sound]` only). Tier-1 compiles only in its own isolated lane with a pinned 40-hex Mathlib `v4.36.0` commit SHA in `analytic-bridge/lake-manifest.json`.
4. **Explicit `Tier1_Classical` Stamping:** Every Tier-1 theorem is stamped `Tier1_Classical` (`⊆ [propext, Classical.choice, Quot.sound]`, `0` `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`) and never conflated with `Tier0_PureConstructive` (formalized in `ContinuumCore.ContinuumBridge.tier_conflation_rejected`).
5. **Clean-Room Apache-2.0 License Fence:** All Tier-1 modules are authored 100% clean-room under `Apache-2.0`. Zero code is copied from `facebookresearch/atlas-lean`, `0thernes/ultrametrica`, or `aquariuslab/aquarius`; mathematical theorems receive `N0` citations only.

## Files in This Directory

- `TIER1_MANIFEST.json` — Machine-verifiable `aletheia.lean_tier_manifest.v1` contract declaring allowed/forbidden axioms, local Tier-0 dependency (`../core`), package allowlist, pinning rules, clean-room attestation, and flagship bridge targets.
- `BRIDGE_SPEC.md` — Clean-room formal specification (type signatures, embedding homomorphisms, proof blueprints, and axiom/license boundaries) for `Tier0Embed`, `SteklovRealBridge`, `PeriodizedGaussianBridge`, `KahlerBregmanBridge`, and `VerifyTier1Axioms`.
- `lakefile.toml.spec` — Exact Lakefile template for Step-5 Mathlib activation (kept with `.spec` extension until pinned `lake-manifest.json` is generated).
- `lean-toolchain` — Exact toolchain pin (`leanprover/lean4:v4.36.0`) matching `../core/lean-toolchain`.

## Activation Checklist (Follow-On Step 5)

1. Rename `lakefile.toml.spec` $\to$ `lakefile.toml` and pin Mathlib `v4.36.0` to an exact 40-hex commit SHA in `analytic-bridge/lake-manifest.json`.
2. Implement the clean-room modules specified in `BRIDGE_SPEC.md` (`AnalyticBridge.lean`, `AnalyticBridge/{Tier0Embed,SteklovRealBridge,PeriodizedGaussianBridge,KahlerBregmanBridge}.lean`, `VerifyTier1Axioms.lean`) with `0` `sorry`.
3. Run `lake build && lake env lean VerifyTier1Axioms.lean` inside `analytic-bridge/`, verify all flagship theorems sit inside `[propext, Classical.choice, Quot.sound]`, and update `TIER1_MANIFEST.json` `lifecycle_stage` only after live passing verification.
