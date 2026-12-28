# SOP-27 Recursive Why-Peel — OPUS56_V32 (`WittCarryBorderRank`)

Companion to `AUDIT_FLASH_OPUS56_V32_VERDICT.md` (Gate 7). Auditor-owned analysis; deliverable audited read-only.

## Peel question (level 0)

**WHY did `κ(U) ∈ T(U)` hold for every single cancelling tuple across the entire census** — nearly a million multisets, covering `3×3×3` up to `Δ=6` (`p=2`), `2×2×2` up to `Δ=6` (`p=3`), and `2×2×2` up to `Δ=4` (`p=5)` — with zero nonzero carry classes found?

The naive answers are peeled one at a time. Each peel either survives (becomes bedrock) or is exposed as false, and the false ones delimit exactly what the evidence does and does not prove.

## T1 — "The carry is literally zero as a tensor" — **FALSE**

If `κ(U) = 0` entrywise, membership `κ(U) ∈ T(U)` would be trivial. It is not zero. The deliverable's own `carry_nonzero_example` (Lean-certified, `Example.lean`) exhibits `p=2`, `Δ=2`, `x₁ = x₂ = e₁⊗e₁⊗e₁` on shape `1×1×1` with carry `κ = 1 ≠ 0` while `[κ] = 0` in `F_p^{n1×n2×n3} / T(U)`. So the phenomenon is genuinely about **coset absorption**, not vanishing: the carry is a nonzero tensor that happens to land inside the tangent space. Any "explanation" that relies on `κ = 0` is dead bedrock and is rejected.

## T2 — "The `3×3×3 Δ≤6` census proves the universal statement `L_Δ(p) = B_Δ^{(1)}(p)` for all `Δ` and all shapes" — **FALSE**

Two independent reasons:

1. **Finite vs universal.** The census is a finite enumeration over specific shapes, primes, and `Δ` ranges. No finite census can prove a statement quantified over all primes, shapes, and `Δ`.
2. **Codimension collapse (the subtle killer).** At shape `3×3×3` the ambient space is 27-dimensional, and each rank-one term contributes at most `n1+n2+n3−2 = 7` tangent dimensions. For `Δ ≥ 4`, `Δ·7 ≥ 28 > 27`, so `T(U)` can be the *entire* ambient space — at which point `κ(U) ∈ T(U)` holds **vacuously** for dimension reasons alone, independent of any deep carry structure. Large parts of the `3×3×3`, `Δ≥4` rows therefore carry little evidentiary weight. High-codimension regimes where `T(U)` is genuinely small — `4×4×4`, or order-4 tensors `2×2×2×2` — remain **completely untested**.

## T3 — "At order 2 (matrices), `[κ(U)] = 0` universally" — **TRUE** (proof sketch, auditor-owned)

For matrices (`n3 = 1`, i.e. order-2 tensors), given a cancelling tuple, lift each row-span basis vector with **zero complementary coordinates**: choose integer lifts whose non-row-space coordinates vanish. Then the entire integer carry is concentrated in `R ⊗ F_p^{n_2} ⊆ T(U)` — the carry lies in the tangent space by construction, for every cancelling matrix tuple and every prime. This is a genuine theorem-shaped reason, but note: it is **not** formalized in the deliverable's Lean library; it is the auditor's peel-level explanation of why the order-2 case should be expected to be clean, and it marks the boundary of what a future Lean proof must generalize.

## T4 — Certified bedrock boundary — **CONFIRMED against the Lean sources**

What is rigorously certified (Lean 4.37.1, zero dependencies, kernel-replayed with `leanchecker --fresh`, all 18 theorems on standard axioms only):

- `witt_carry_coset_well_defined` — the carry class `[κ(U)]` mod `T(U)` is independent of the chosen integer lift;
- `reach_iff_coset` — `L_Δ(p)` is exactly the union of cosets `κ(U) + T(U)`;
- `border_iff_fiber` — `B_Δ^{(1)}(p)` is exactly the union of fibers `T(U)`;
- `reach_iff_border_of_carry_trivial` — the lifting criterion: trivial carry classes imply `L_Δ(p) = B_Δ^{(1)}(p)`;
- `carry_trivial_one` / `reachModP2_iff_borderRank1_one` — `L_1(p) = B_1(p)` for **all** primes and **all** shapes;
- `carry_nonzero_example` — the T1 counterexample.

What remains **explicitly OPEN** (stated as such in the deliverable README, and confirmed by absence in the Lean sources):

- any `Δ ≥ 2` equality proof in Lean (the `Δ=2,3` evidence is census-only);
- the universal question "is `κ(U) ∈ T(U)` for every cancelling tuple, every `Δ`, every prime?";
- high-codimension regimes: `4×4×4` and order-4 `2×2×2×2`, including the dual quadratic-form obstruction checks there.

## Peel conclusion

The why-peel terminates at a certified bedrock of five reduction theorems plus the `Δ=1` theorem, with the census as finite supporting evidence whose weight is diminished exactly in the codimension-collapsed regimes (T2). The surviving open frontier is precisely: `Δ ≥ 2` formal proofs, and high-codimension shapes (`4×4×4`, order-4) where the tangent space is too small for vacuous absorption. No false bedrock survives the sieve; no certified claim was found to be overstated in the deliverable's own README.
