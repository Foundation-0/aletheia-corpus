# Open Quantum Problem 6: a non-monomial nice error basis in dimension 30, machine-checked

## 1. Result

Let `G = (F₂² ⋊ C₃) × (F₅² ⋊ C₃)`, a group of order `900 = 30²`. The 900 unitary `30 × 30` matrices

    U_((u,i),(v,j)) = (W_u Sⁱ) ⊗ (W_v Mʲ) ⊗ (Xⁱ Zʲ)   in U(2) ⊗ U(5) ⊗ U(3)

form a nice error basis that is not unitarily equivalent to a monomial basis, and hence is not
equivalent to any shift-and-multiply basis.

| Claim | Where it is checked | Status |
|---|---|---|
| Nice + monomial ⇒ subgroup of order `d` with trivial cocycle, over any `PDStarRing` | Lean, pure `Init` | proved |
| `G` has no subgroup of order 30 | Lean, pure `Init`; Python, exhaustively | proved |
| `U` is a nice error basis | Lean, pure `Init`; Python, exact | proved |
| Both conclusions, for every `F` containing `i, ζ₃, ζ₅, 1/10` | Lean, pure `Init` | proved |
| Both conclusions over the explicit ring `K = ℚ(i)(ω)(ζ₅)`, no hypotheses | Lean, pure `Init` | proved |
| The two literal `ℂ` statements of `6.lean` | Lean + Mathlib, supplementary (section 6) | proved |

**Novelty, stated conservatively.** `N0` for the mathematics: the problem was solved negatively by
Klappenecker and Rötteler (2003 preprint, 2005 journal). `N1` for the formalization: upstream still has
`sorry` for both theorems in the version fetched on 2026-12-29 (blob `f4f67a27…`), and we know of no
earlier machine-checked proof, but our search for one was light.

## 2. The construction

- `W_(a,b)|y⟩ = χ(by)|y+a⟩` are the Weyl operators in dimension `p = 2, 5`; `X, Z` are those for `p = 3`.
- `S = (-1 - i(X+Y+Z))/2` has order 3 and acts on `F₂²` by `[[0,1],[1,1]]`. The first factor is `A₄`.
- `M = 5^(-1/2) (ζ₅^(2xy+y²))` has order 3 and acts on `F₅²` by `[[4,2],[2,0]]`, with `√5 = 1+2ζ₅+2ζ₅⁴`.
- Both actions have determinant 1 and no eigenvector. All entries lie in `(1/10) ℤ[ζ₆₀]`.

`X^i Z^j` couples the two `C₃` factors. This makes the traces vanish when only the rotations differ,
which neither factor achieves alone.

## 3. Why it is not monomial

**General theorem** (`nice_monomial_implies_trivial_cocycle_subgroup`). Put `M_g = V U_g V†`, all
monomial.

1. The `d²` matrices `M_g` are orthogonal of squared length `d`. Bessel's inequality at position
   `(1,j)` gives `n_j := #{g : (M_g)_(1j) ≠ 0} ≤ d`, because nonzero entries have modulus one.
2. Every `g` has exactly one nonzero entry in row 1, so `Σ_j n_j = d²`. Hence every `n_j = d`.
3. `H = {g : (M_g)_11 ≠ 0}` is a subgroup of order `d`, and `χ(h) = (M_h)_11` satisfies
   `χ(h₁)χ(h₂) = ω(h₁,h₂) χ(h₁h₂)`.

This replaces the brief's transitivity and orbit–stabilizer steps. It needs no dimension theory, no
field inverses and no spanning argument, only that a sum of norms `Σ a ā = 0` forces every `a = 0`.

**`G` has no subgroup of order 30** (`no_subgroup_order_30`). Suppose `|H| = 30`. By Cauchy `H` contains
`a, b, c` of orders 2, 5, 3. The element `c` acts without eigenvector on `F₂²` or on `F₅²`, so `H` contains
`⟨a, a^c⟩` of order 4 or `⟨b, b^c⟩` of order 25. Neither divides 30. The Lean proof uses an equivalent
fibre count over `C₃ × C₃` that avoids Cauchy's theorem.

Conditions C1–C3 of the brief are therefore not needed: this is its first listed alternative, "no
subgroup of order `d` at all".

**Shift-and-multiply.** Equivalence allows independent unitaries `A, B`, phases and relabeling. Since
`U_1 = I`, `A U_g A†` is a phase times `E_(e(g)) E_(e(1))†`, a product of monomial matrices
(`isMonomialBasis_of_isShiftAndMultiplyBasis`).

## 4. Prior art, and corrections to the brief

- Klappenecker–Rötteler use `(H_p × H_q) ⋊ H_r` with `(p,q,r) = (5,11,3)`, dimension **165**, and the same
  obstruction (no subgroup of index `d`). Ours is the case `p = 2, q = 5, r = 3`, where the quaternion
  group replaces the Heisenberg group. We found no published example below 165, but the search was light.
- **Minimality of 30 is not claimed.** The paper reports `d ≤ 5` as monomial; we did not settle 6 to 29.
- **`d = 12` via `A₄ × A₄` is not a counterexample.** The diagonal `A₄` has order 12 and trivial restricted
  cocycle. The verifier constructs the monomializing matrix exactly.
- **Nice error bases do exist for `d = 6`**, for example with index group `A₄ × C₃` (also monomial).
- The problem has been solved since 2003; only its formal proof was open.

## 5. Pure-`Init` Lean development (`lean/`, Lean 4.37.1)

| Module | Content |
|---|---|
| `Sum`, `Defs`, `Matrix` | finite sums, definitions mirroring `6.lean`, matrix algebra |
| `Abstract`, `ShiftMultiply` | the general theorem; shift-and-multiply ⇒ monomial |
| `Group900`, `NoSubgroup` | the group, and the absence of subgroups of order 30 |
| `CompRing`, `Clifford`, `Data` | `ℤ[i]`, `ℤ[ζ₅]`, Weyl and Clifford operators, kernel-checked data |
| `Model` | `K = ℚ(i)(ω)(ζ₅)`; anisotropy from an explicit sum-of-squares trace form |
| `Counterexample`, `Sanity` | final theorems; the `d = 3` Weyl basis is nice and monomial |

`PDStarRing F` is a nontrivial commutative ring with involution in which `Σ aᵢ āᵢ = 0` forces all
`aᵢ = 0`. It is weaker than "field with positive-definite Hermitian trace", so the theorems are more
general than requested. `K` is proved to be such a ring; that it is a field is true but not formalized.

The only external import is `Init`. There is no `sorry`, `axiom`, `native_decide`, `unsafe` or `partial`.
`decide +kernel` is used for finite checks; it is plain kernel reduction and adds no axiom.

**Receipts** (`receipts/lake_build.txt`, `receipts/leanchecker_fresh.txt`; run under the K-06 guard with
the pool lock held, 12 GiB available, GPU 2 MiB):

    lake build RC=0 wall=23s                      (31 jobs, no warnings; earlier module outputs may be cached)
    leanchecker --fresh OQP6 RC=0 wall=57s

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for all nine audited theorems,
including the general theorem, `no_subgroup_order_30`, `U30_nice` and both final theorems over `F` and `K`.

## 6. Mapping to `google-deepmind/formal-conjectures#11887`

| Upstream | Here (pure `Init`) |
|---|---|
| `exists_non_monomial_nice_error_basis` | same name, for every `F` with `Roots F` |
| `is_every_nice_error_basis_shift_and_multiply` | `not_every_nice_error_basis_shift_and_multiply` |

The pure-`Init` theorems do not mention `ℂ`, which `Init` lacks, so on their own they do not close the
upstream `sorry`s. `bridge_mathlib/` does. It is **supplementary, uses Mathlib, and is not part of `lean/`**.
`Upstream.lean` is the upstream file with only repo-specific lines changed. `Bridge.lean` shows that `ℂ`
satisfies `PDStarRing` and proves both theorems; their statements are textually identical to upstream.
It was checked with Lean 4.36.0 and Mathlib `fc4f59e5…`, not 4.37.1, and not with `leanchecker`.
Axioms: `propext, Classical.choice, Quot.sound`. Receipt: `receipts/bridge_mathlib.txt`.

A PR would still need porting to the repository's toolchain and import conventions.

## 7. Independent exact verifier (`verify_nonmonomial_neb.py`)

Standard library only; integers and fractions modulo `Φ₆₀`; no floats and no `assert`.

- **(a) Group:** closure, unit, inverses; associativity by Light's test on four generators.
- **(b, c) Matrices:** all 900 matrices built entrywise; unitarity of each; `U_1 = I`.
- **(d) Orthogonality:** all 810,000 pairs through exact tensor-factor traces, and directly
  `tr U_g = 30 δ_(g,1)` on the `30 × 30` matrices.
- **(e) Cocycle:** all pairs in each tensor factor (hence all 810,000 by the mixed-product rule), plus
  generator × `G` directly on the `30 × 30` matrices, plus the cocycle identity on generators × `G` × `G`.
- **(f) Obstruction:** all 32,976 triples of orders (2,5,3), each with an order-4 or order-25 witness
  (29,376 and 3,600), and a second pass showing that every generated subgroup exceeds 30 elements.
- **(g) Controls:** Weyl bases `d = 2, 3, 5`, `A₄ × C₃` (`d = 6`) and `A₄ × A₄` (`d = 12`) are monomialized
  exactly; five tampered inputs are rejected.

**3× R4 parity: PASS**, byte-identical output under `-I -B`, `-I -O -B` and `-I -B -W error`:

    receipts/r4_{1,2,3}.txt  29add7f23fe20d1206ffee5ac720cc985b426e78102033b5a692068072668e15
    JSON result digest       f4da5ce51da62b66a6e2e9b83c46385b47499b4fe25bc996af9952f68262fb84
    all 900 matrices         1fbe9fcfa2af0410fe81dd1d2360fb01e5887747aa53ef20ccc2bb5efbd8cc2b
    900 x 900 cocycle        0ee67e92085c692d05afb6ae6c0d64aff1a5db78e2d5d2e0846897faaadf6974

## 8. Reproduce

    ./r4_parity.sh                      # three Python modes, compared byte for byte
    ./guarded.sh ./verify_lean.sh       # host guard, lake build, leanchecker --fresh OQP6
    bridge_mathlib/run_bridge.sh PACKAGES_DIR LEAN_BIN   # supplementary
    sha256sum -c SHA256SUMS

## References

- A. Klappenecker, M. Rötteler, *On the Monomiality of Nice Error Bases*, IEEE Trans. Inform. Theory 51
  (2005) 1084–1089, [arXiv:quant-ph/0301078](https://arxiv.org/abs/quant-ph/0301078).
- E. Knill, *Group Representations, Error Bases and Quantum Codes*,
  [arXiv:quant-ph/9608049](https://arxiv.org/abs/quant-ph/9608049).
- R. F. Werner, *All Teleportation and Dense Coding Schemes*,
  [arXiv:quant-ph/0003070](https://arxiv.org/abs/quant-ph/0003070).
- [`google-deepmind/formal-conjectures#11887`](https://github.com/google-deepmind/formal-conjectures/pull/11887).
