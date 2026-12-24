Extends #291 (`studies/bsd-further-transfers/hasse-weil/`) with four Lean 4.34.1 modules built strictly on the same 1,378-module subset of `bsd-further` (`1446e4a2`) — zero extra modularity premises beyond `(E : WeierstrassCurve ℚ) [E.IsElliptic]`, zero `sorry`, and `#print axioms = [propext, Classical.choice, Quot.sound]` across all 26 checked declarations.

### What this adds (commit `4fdfc2be` on top of #291 `cd2afeb9`)

1. **Hasse–Weil Functional Equation over $\mathbb{Q}$ (`HasseWeilFE.lean`):**
   - `Math0.HasseWeilFE.functionalEquation`: for every elliptic curve `E : WeierstrassCurve ℚ`, constructs `N > 0`, `w ∈ {1, -1}`, and entire `L : ℂ → ℂ` agreeing with Mathlib `E.LSeries` on `Re(s) > 3/2` whose removable analytic completion satisfies `Lambda N L (2 - s) = w * Lambda N L s` on all of `ℂ`.
   - `Math0.HasseWeilFE.certified`: further certifies `1 < N`, exact bad-prime support, entire `L` and `Lambda`, `1/3 ≤ ‖L 4‖`, `Lambda N L 4 ≠ 0`, all four width-1 coefficient laws, and proves that the raw totalized `Complex.Gamma` product fails at `s = -2` (motivating the punctured-limit completion `Lambda`).
2. **Global Analytic Root-Number Parity & Forced Central Vanishing (`HasseWeilParity.lean`):**
   - `Math0.HasseWeilParity.analyticParity`: proves `analyticOrderAt L 1 ≠ ⊤`, `(-1 : ℂ) ^ analyticOrderNatAt L 1 = w`, and `w = -1 → L 1 = 0` for every elliptic curve over $\mathbb{Q}$.
   - `Math0.HasseWeilParity.rootNumber_neg_one_vanishes`: standalone forced vanishing lemma `w = -1 → Lambda N L 1 = 0 ∧ L 1 = 0`.
3. **Standalone Repaired Width-1 Modularity Theorem over $\mathbb{Q}$ (`ModularityRat.lean`):**
   - `Math0.ModularityRat.modularity_rat`: for every `(E : WeierstrassCurve ℚ) [E.IsElliptic]`, produces `N > 1` and a normalised weight-2 width-1 Hecke eigenform `f : CuspForm (Gamma0 N) 2` (`IsNormalisedWidth1Eigenform N f`) with `width1Coeff f p = E.eulerAp p` for every prime `p ∤ N` (`modularity_rat_all` also matches bad-prime support).
   - `WeierstrassCurve.eulerAp_of_goodReduction`: proves `E.eulerAp p = p + 1 - #E_p(𝔽_p)` (projective point count including infinity) via Mathlib's `ℚ`-isomorphism-invariant minimal local Euler polynomial.
4. **Formal Refutation of the `qExpansion N` Bug in `formal-conjectures` (`ModularityObstruction.lean`):**
   - `ModularityConjecture.refute`: proves `¬ ModularityConjecture.modularityConjecture E` for every elliptic curve over $\mathbb{Q}$ against the pinned `google-deepmind/formal-conjectures` `Wikipedia/ModularityConjecture.lean` definition (`qExpansion N` forces `a_1 = 0` for all `N > 1`, while `CuspForm (Gamma0 1) 2 = 0`), and demonstrates that raw `E.ap p` changes under `ℚ`-rescaling at `p = 2, 3`.
5. **Audit & CI (`CheckFE.lean`, `lakefile.toml`, `README.md`, `.github/workflows/bsd-further-transfers-ci.yml`):**
   - Wires all four modules and `CheckFE.lean` (26 exact axiom-set checks) into the `hasse-weil` CI workflow.

### Scope & Honest Caveats
- Proves analytic continuation, global functional equation, analytic order-of-vanishing parity at `s = 1`, and width-1 modularity with matching bad-prime support from the 1,378-module core.
- Does **not** prove equality of the modular level `N` with the exact arithmetic wild conductor or algebraic Mordell–Weil rank / weak BSD.

### Verification
- `lake build HasseWeilFE ModularityObstruction HasseWeilParity ModularityRat CheckFE`: exit 0 (10,312 jobs, 0 warnings).
- `lake env leanchecker -v`: exit 0 on all 4 modules (`HasseWeilFE`, `ModularityObstruction`, `HasseWeilParity`, `ModularityRat`).
- `lake env lean CheckFE.lean`: exit 0, 26/26 axiom-set checks strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms.
