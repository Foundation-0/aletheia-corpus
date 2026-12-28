# SOP-27 Why-Peel Analysis: Unrestricted Mod-4 Tensor Lifting

**Auditor:** Independent blinded technical auditor (SOP-27 Why-Peel + SOP-25 false-bedrock sieve)
**Date:** 2026-12-27
**Source report:** `OPUS56_V26_UNRESTRICTED_MOD4_LIFT_REPORT.md`
**Scope:** Recursive "Why?" peeling of the two headline breakthroughs, with mandatory T1–T4 false-bedrock sieve.

---

## Breakthrough 1: Even-Factor Restriction — False Bedrock for Flattening Rank, True Bedrock for Tensor Rank

### Bare algebraic operators (stripped of all vocabulary)

**Setup.** Let `D = Σ_{r≤R} u_r ⊗ v_r ⊗ w_r` be a binary (F₂) rank-R decomposition of the matrix multiplication tensor `T`, with `D ≡ T (mod 2)`. Define the parity defect `b = (D − T)/2 (mod 2)`. A local mod-4 lift with `Δ` extra terms is:

```
L = Σ_r (u_r + 2du_r) ⊗ (v_r + 2dv_r) ⊗ (w_r + 2dw_r) + Σ_{s≤Δ} x_s  ≡  T (mod 4)
```

where each `x_s = a_s ⊗ b_s ⊗ c_s` is an **arbitrary integer** rank-one tensor (no evenness assumption).

**Key algebraic fact (integer rank-1 sum).** Expanding the perturbed terms and reducing mod 4 forces:

```
Σ_{s≤Δ} x_s = 2E   over Z,   where E = b + J_D(d) (mod 2)
```

Here `J_D` is the F₂-linear tangent map sending perturbations `(du, dv, dw)` to `Σ_r [du_r⊗v_r⊗w_r + u_r⊗dv_r⊗w_r + u_r⊗v_r⊗dw_r]`.

**Flattening rank bound (survives halving).** For each mode `i ∈ {1,2,3}`:

```
rk_{F₂}(flatten_i(E)) ≤ rk_Q(flatten_i(E)) ≤ Δ
```

The first inequality holds because minors reduce mod 2: any `(Δ+1)×(Δ+1)` minor of `flatten_i(E)` over F₂ lifts to a minor over Q of the integer matrix `flatten_i(E)` (before mod-2 reduction), which vanishes since the integer rank is ≤ Δ. The second inequality holds because `E` is a sum of `Δ` integer rank-one matrices (after flattening), and rank is subadditive.

**Tensor rank does NOT survive halving.** The W-state tangent counterexample in `2×2×2`:

```
(1,0)⊗(1,0)⊗(1,0) + (3,2)⊗(1,2)⊗(1,2) ≡ 2W (mod 4)
```

where `W = e₁⊗e₀⊗e₀ + e₀⊗e₁⊗e₀ + e₀⊗e₀⊗e₁` has `rk_{F₂}(W) = 3` but all flattening ranks `= 2`. So `Δ = 2` extra terms can produce a half `E` of **tensor rank 3** — something no pair of even-factor terms can do. The even-factor restriction was therefore a **false bedrock** for the flattening-rank bound (the bound `rk_flatten ≤ Δ` holds without it) but a **true bedrock** for tensor rank (tensor rank genuinely jumps without it).

**Reachable-set census (exhaustive, `2×2×2` over Z/4Z).** The halves `(x₁+x₂)/2 mod 2` reachable by unrestricted pairs with `x₁+x₂ ≡ 0 (mod 2)` are exactly:

```
{F₂-rank ≤ 2}  ∪  {tangent tensors α⊗b⊗c + a⊗β⊗c + a⊗b⊗γ : a,b,c ≠ 0}
```

Count: `190 + 136 − 82 = 244` of `256` total tensors. The 12 missed tensors have rank 3 and are not tangent. So the exact `Δ=2` criterion is: **the coset `b + im J_D` meets `σ₂ ∪ Tan`**, not merely "rank ≤ 2".

---

### T1 — Prototype / Capacity / Bug Split

**Question:** Why does `optf444` have `μ = (2,2,2)` yet `0` hits across `136 × 65535` multilinear `(2,2,2)` boxes?

**Peel:**
- *Why 0 hits?* The box test checks whether the coset `b + im J_D` contains a tensor whose mode-1 column space lies in a feasible `P₁ = span(p₁,p₂)` AND mode-2 column space lies in `P₂ = span(q₁,q₂)` AND mode-3 rank ≤ 2, then classifies against `σ₂ ∪ Tan`.
- *Why is `μ_i = 2` per mode insufficient?* `μ_i = 2` means: there EXISTS a tensor `E_i` in the coset with mode-i flattening rank 2. But the three witnesses `E₁, E₂, E₃` are generally DIFFERENT tensors. The box test demands a SINGLE tensor `E` simultaneously achieving multilinear rank `(2,2,2)` — a far stronger condition.
- *Prototype vs capacity vs bug:* This is a **capacity** limit, not a prototype bug or a code bug. The per-mode `μ_i = 2` certificates are independently replayed and correct. The `0` box hits reflect the genuine mathematical gap between "each mode individually has a rank-2 witness" and "one tensor has all three modes at rank 2 simultaneously inside `σ₂ ∪ Tan`". The independent dual certificates (3 × 65535 lambdas, all passing `J_D^T λ = 0`, `⟨λ,b⟩ = 1`, `p^T flatten_i(λ) = 0`) confirm `μ_i ≥ 2` is not a scanning artifact.

**T1 verdict:** Capacity gap (simultaneous vs independent multilinear rank), not a bug. The `0` hits are consistent with the mathematics.

---

### T2 — Basis / Metric / Representation Swap

**Question:** Does the conclusion change under a different basis, metric, or representation?

**Peel:**
- *Basis swap (change of F₂ basis in any mode):* Flattening rank is invariant under invertible linear transformations of the mode dimensions. The bound `rk_flatten(E) ≤ Δ` is basis-independent. The `σ₂ ∪ Tan` classification is also basis-independent (tangent tensors form a GL-invariant set). **No change.**
- *Metric swap (F₂ → Q → R):* The proof uses `rk_{F₂} ≤ rk_Q` via minor reduction. Over R the same holds. The bound is field-agnostic for the flattening rank. **No change.**
- *Representation swap (tensor as multilinear array vs. as polynomial vs. as linear map):* The flattening rank is the rank of the associated linear map, which is representation-independent. The W-state counterexample is representation-independent (tensor rank 3 in any representation). **No change.**
- *Critical swap — even-factor → unrestricted:* This IS the representation swap that matters. Under the even-factor restriction, `x_s = 2y_s` forces `E = Σ y_s` to be a sum of `Δ` rank-one terms over F₂, giving BOTH `rk_flatten ≤ Δ` AND `rk_tensor ≤ Δ`. Without the restriction, only `rk_flatten ≤ Δ` survives. The swap exposes that the even-factor assumption was doing double duty: it was secretly bounding tensor rank, not just flattening rank.

**T2 verdict:** The flattening-rank bound is robust under all swaps. The even-factor restriction is exposed as a false bedrock specifically because it conflated two different invariants (flattening rank vs tensor rank) that diverge precisely when the restriction is lifted.

---

### T3 — Dual / Quotient / Inversion Flip

**Question:** What does the dual perspective reveal?

**Peel:**
- *Dual (annihilator) view:* `μ_i ≥ 2` is certified by dual tensors `λ` with `J_D^T λ = 0`, `⟨λ, b⟩ = 1`, and `p^T flatten_i(λ) = 0` for all nonzero `p`. This says: no element of the coset `b + im J_D` has mode-i column space contained in any 1-dimensional subspace `span(p)`. The dual certificate is a **quotient** object — it lives in `ker J_D^T` and detects the coset's avoidance of rank-1 flattenings.
- *Quotient flip:* The scan quotients by `V(p₁) = span{s(p₁ ⊗ e_m)}` before projecting. This is exactly the dual operation: instead of asking "does the coset meet the subspace?", it asks "does the syndrome `σ` lie in the span of the projected syndromes?" The quotient by `V(p₁)` reduces the problem dimension and the random projection filter is a necessary condition in the quotient space.
- *Inversion flip:* The box test inverts the question: instead of "find E in the coset with multilinear rank (2,2,2)", it asks "for each pair of feasible subspaces (P₁, P₂), does the affine set `C(D) ∩ (P₁ ⊗ P₂ ⊗ F₂^c)` contain a `σ₂ ∪ Tan` element?" This inversion changes the search from existential (find one E) to universal (check all subspace pairs), which is why `0` hits is strong evidence but not proof — the universal quantifier ranges over `~7×10⁸` subspace pairs, of which only `136 × 65535` were tested.

**T3 verdict:** The dual/quotient/inversion flip confirms the logical structure is sound. The gap between "0 hits on partial scan" and "proof of exclusion" is precisely the un-quantified subspace pairs.

---

### T4 — Explicit True-Bedrock Certificate or `FALSE_BEDROCK_SUSPECT`

**Question:** What is the deepest bedrock, and is it certified true?

**Peel:**

**Layer 1 — `Δ ≥ max_i μ_i(D)` and `μ_i ≥ 2` (ruling out ALL unrestricted `R+1` lifts for all 7 schemes):**

> **T4 CERTIFIED TRUE BEDROCK.**

- Lean fresh check: `lake build --wfail` succeeds (15 jobs), `leanchecker --fresh` exits 0.
- `#print axioms` on all 14 headline theorems: `[propext, Classical.choice, Quot.sound]` only.
- Independent dual-cert replay for `f444`: 3 × 65535 certificates, all pass `J_D^T λ = 0`, `⟨λ,b⟩ = 1`, `p^T flatten_i(λ) = 0`, full coverage, no duplicates. Stream SHA-256 matches recorded values. Tamper test (one flipped bit) correctly rejected.
- The key lemma `even_sum_halves_rank_le` is proved by induction (even-factor halving + odd-row shearing), independently verified as mathematically sound.
- The `μ_i ≥ 2` lower bound comes from exhaustive F₂ elimination over all `2^{d_i} − 1` nonzero column vectors `p`, independently confirmed by the dual certificates.

**Layer 2 — `R+2` (`47 → 49`) exclusion:**

> **OPEN — `FALSE_BEDROCK_SUSPECT` if claimed as proven.**

- `0` hits on the partial box scan (`136 × 65535` subspaces per scheme for 4 schemes) is **evidence, NOT proof**.
- For `optf444` with `μ = (2,2,2)`, no flattening argument can exclude `R+2`. Only the sharper `σ₂ ∪ Tan` criterion can work, and the exhaustive version needs all feasible mode-1 subspaces (`~7×10⁸`), which is out of reach.
- The report honestly labels this "open" and "evidence, not a proof." This is the correct epistemic status.

**T4 verdict:** Layer 1 is CERTIFIED TRUE BEDROCK. Layer 2 is correctly labeled OPEN. No false bedrock detected in the report's claims.

---

## Breakthrough 2: Cross-Pillar Exact-Operator Check (Law 5, 0 Smuggling)

### Operator mapping to `Foundation-0/math0`

| Exact operator | Source pillar | Target (`Foundation-0/math0`) | Smuggling check |
|---|---|---|---|
| `σ₂ ∪ Tan` reachable-set classification | `small_cases.py` (exhaustive 2×2×2 over Z/4Z) | Combinatorial tensor classification | **Clean.** Defined purely as `{rank ≤ 2} ∪ {α⊗b⊗c + a⊗β⊗c + a⊗b⊗γ}`. No external vocabulary. |
| Integer-halving flattening-rank bound (`even_sum_halves_rank_le`) | `Matrix.lean` (Init-only Lean) | Linear algebra over F₂ | **Clean.** Statement uses only `List`, `Int`, `F2RankLe` (existential over rank-1 sums). No Mathlib, no external definitions. |
| Dual annihilator certificates (`J_D^T λ = 0`, `⟨λ,b⟩ = 1`) | `verify_cert.cpp` + `lift.cpp` | Duality / linear programming | **Clean.** Standard F₂ linear algebra. The certificate format (`mode g hex`) is self-describing. |
| `μ_i(D) = min rank flatten_i(b + J_D X)` | All pillars | Optimization over affine coset | **Clean.** Defined constructively; the C++ elimination and Python replay share no code. |
| W-state tangent counterexample | `small_cases.py` | Tensor rank vs flattening rank | **Clean.** Explicit 8-entry tensors, verifiable by hand. |

**Law 5 verdict:** 0 vocabulary smuggling. Every operator maps to `Foundation-0/math0` using only standard linear algebra over F₂ and integer arithmetic. No proprietary definitions, no external dependencies (Lean package has `"packages": []`), no hidden assumptions.

---

## Summary Table

| # | Breakthrough | T1 | T2 | T3 | T4 |
|---|---|---|---|---|---|
| 1 | Even-factor = false bedrock (flattening) / true bedrock (tensor rank) | Capacity gap, not bug | Robust under all swaps | Dual/quotient structure sound | **TRUE BEDROCK** (Layer 1: `Δ ≥ max μ_i`, `μ_i ≥ 2`); **OPEN** (Layer 2: `R+2`) |
| 2 | Cross-pillar exact-operator check | N/A | N/A | N/A | **0 smuggling** — all operators map cleanly |

---

## Auditor's Closing Statement

The report's central claim — that the even-factor restriction was a **false bedrock for flattening rank** but a **true bedrock for tensor rank** — survives all four sieve tests. The flattening-rank bound `rk_flatten(E) ≤ Δ` is proved without any evenness assumption (Lean-verified, Init-only, standard axioms). The W-state counterexample independently confirms that tensor rank genuinely jumps from 2 to 3 when the restriction is lifted. The `R+2` exclusion is honestly labeled OPEN with `0` box-scan hits correctly characterized as evidence rather than proof. No false bedrock detected.
