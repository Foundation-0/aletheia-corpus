# Draft Pull Request: Pure-`Init` Lean 4.36.0 Certificate for Cooper `arXiv:2302.00757` Conjecture 11.2

> **Staging Note:** This PR draft is staged locally for independent review prior to any upstream submission. Because `kolinhuang0427/open-math-results` currently does not declare a repository license, no fork, push, or PR has been opened; submission is contingent on repository licensing clarity and maintainer preference.

---

## Proposed PR Title

`feat(lean): add Pure-Init Lean 4.36.0 Sturm-bound certificate & algebraic proof for Cooper 2302.00757 Conj 11.2`

---

## Summary

This contribution adds a standalone, zero-Mathlib (`Init`-only) Lean `4.36.0` formalization for `targets/cooper-2302.00757-conj11.2` (Shaun Cooper, *Sporadic sequences, modular forms and new series for $1/\pi$*, `arXiv:2302.00757v2`, Section 11.1, Conjecture 11.2 for $T_{11}(n) =$ OEIS A284756), together with an optional exact-integer ellipsoid bound fix for `targets/cooper-2302.00757-conj11.2/verify.py`.

### What Is Kernel-Proved in Lean `4.36.0` (274 public theorems)

All 274 public theorems compile cleanly under `leanprover/lean4:v4.36.0` with **zero Mathlib**, **zero `sorry`**, **zero `axiom` declarations**, **zero `native_decide` / `Lean.ofReduceBool`**, **zero `Classical.choice`** (verified across all 2,040 public and private compiled constants), **zero `grind` / `bv_decide`**, **zero `set_option`**, `-DwarningAsError=true`, and `leanchecker --fresh` (`RC=0`):

1. **Subgroup Indices & Sturm Bounds (`SturmBounds.lean`):**
   - Constructive primality of `3`, `5`, `11`; Dedekind $\psi(11) = 12$, $\psi(33) = 48$, $\psi(55) = 72$; and independent verification against $|\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})|$.
   - Exact Sturm bounds $B(2, 11) = 2$, $B(30, 33) = 120$, $B(10, 55) = 60$, and $B(66, 55) = 396$, weight homogeneity of $G_{3,\text{base}}, G_3, G_{5,\text{luc}}, G_5$, and Newman/Schoeneberg modular conditions at level 11.
   - Universal prime-power Sturm lifting (`sturm_prime_pow_lift` and `sturm_prime_sq_lift`): mod-$p$ Sturm implies mod-$p^e$ Sturm for all $e \ge 1$ on $p$-divisible spaces.
   - Exact integer ellipsoid bounds $11 j^2 \le 12 N$ and $11 k^2 \le 4 N$ for $Q(j, k) = j^2 + j k + 3 k^2 \le N$, complete boxes at $N \in \{30, 80, 130, 405\}$, and the $N = 4621$ counterexample to the heuristic bound $\lfloor \sqrt{N+1} \rfloor + 3$.

2. **Formal Power Series Ring & $p$-adic Toolbox (`FormalSeries.lean`):**
   - Complete Pure-`Init` ring $\mathbb{Z}[[q]]$ and $(\mathbb{Z}/m\mathbb{Z})[[q]]$ with Cauchy product, powers, $V_p$-stretching, formal differentiation (Leibniz rule and vanishing on $V_p$-stretched series mod $p$), composition, unit cancellation, substitution injectivity (`composeFPS_mod_injective`, Lemma 1(3)), Fermat power congruences ($A^3 \equiv V_3 A \pmod 3$ and $A^5 \equiv V_5 A \pmod 5$), and universal $p$-adic Taylor expansion modulo $p^2$.

3. **Kernel-Checked Exact $q$-Series Vanishing Certificates (`KroneckerCert.lean`, `SeriesDefs.lean`, `QSeriesVanishing.lean`):**
   - Provably sound base-$2^{20}$ Kronecker packed-`Nat` polynomial arithmetic (`PackedMod`) verified purely by kernel `rfl` (no `native_decide`).
   - Exact `q`-series vanishing strictly exceeding every Sturm bound:
     - `G3base_vanishes_mod3_upto_30` ($30 > B(2, 11) = 2$) plus `G3base_exact_int_0_to_3` over $\mathbb{Z}$,
     - `G3_vanishes_mod9_upto_130` ($130 > B(30, 33) = 120$),
     - `G5Luc_vanishes_mod5_upto_80` ($80 > B(10, 55) = 60$),
     - `G5_vanishes_mod25_upto_405` ($405 > B(66, 55) = 396$).
   - Exact derivation of $T_{11}(0..24)$ directly from Cooper's four-term recurrence (`cooperT11_first25_exact`).

4. **End-to-End Algebraic Proof of Conjecture 11.2 (`CooperConj112Bridge.lean`):**
   - Proves `cooper_conjecture_11_2_from_sturm_bridge` and `cooper_conjecture_11_2_pos`:
     - $\forall n \in \mathbb{N},\; T_{11}(3n) \equiv T_{11}(n) + 3n \pmod 9$,
     - $\forall n \in \mathbb{N},\; T_{11}(5n) \equiv T_{11}(n) \pmod{25} \iff 5 \mid n$.
   - **Honest Scope Boundary:** Rather than asserting Lean `axiom`s, the two classical analytic inputs outside `Init`—Cooper's Theorem 3.1 modular parametrization ($U_1(q) = T_{11}(X_1(q))$ with $U_1 X_1 = V_1$) and modularity + mod-$p$ Sturm's theorem ($p \in \{3, 5\}$) on $M_2(\Gamma_0(11))$, $M_{30}(\Gamma_0(33))$, $M_{10}(\Gamma_0(55))$, and $M_{66}(\Gamma_0(55))$—are packaged as explicit fields of the hypothesis structure `CooperModularBridgeHyp T X1`. Prime-power lifting ($\bmod 3 \Rightarrow \bmod 9$ and $\bmod 5 \Rightarrow \bmod 25$) is proved inside Lean, not assumed.

---

## Optional Bugfix for `targets/cooper-2302.00757-conj11.2/verify.py`

In `verify.py` (`theta_f`), the lattice summation range is currently:

```python
lim = int((N + 1) ** 0.5) + 3
```

Because $12(j^2 + jk + 3k^2) = 11 j^2 + (6k + j)^2$ and $4(j^2 + jk + 3k^2) = (2j + k)^2 + 11 k^2$, integer solutions to $Q(j, k) \le N$ satisfy $|j| \le \lfloor \sqrt{12 N / 11} \rfloor$ and $|k| \le \lfloor \sqrt{4 N / 11} \rfloor$. At the current `N = 400`, `lim = 23` exceeds `max |j| = 20`, so existing results are completely unaffected. However, at `N = 4621`, `lim = 70` first drops the valid lattice point `(j, k) = (71, -12)` (since $71^2 + 71(-12) + 3(-12)^2 = 4621$ and $|71| > 70$).

Replacing `lim` with exact integer square roots removes both the scaling bug and floating-point dependence:

```python
j_max = math.isqrt((12 * N) // 11)
k_max = math.isqrt((4 * N) // 11)
for j in range(-j_max, j_max + 1):
    for k in range(-k_max, k_max + 1):
        ...
```

---

## Integration Plan for `kolinhuang0427/open-math-results`

Because the Lean formalization uses only Lean `4.36.0` `Init` (matching the existing `lean/lean-toolchain` in `open-math-results`), it can either:
1. Be mounted directly under `lean/OpenMath/Cooper230200757Conj112/` and re-exported from `lean/OpenMath.lean` (renaming namespace `CooperConj112` to `OpenMath.Cooper230200757Conj112`), requiring zero changes to `lakefile.toml` or Mathlib dependencies, or
2. Live as a self-contained proof artifact alongside `targets/cooper-2302.00757-conj11.2/` with `VerifyAxioms.lean` listing `#print axioms` on all 274 public theorems.

---

## Independent Verification Commands

```bash
# 1. Build Pure-Init Lean 4.36.0 library + VerifyAxioms
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 2. Fresh external kernel verification
lake env leanchecker --fresh CooperConj112
lake env leanchecker --fresh VerifyAxioms

# 3. Independent exact-integer Python oracle (2x Sturm bounds: q^60, q^240, q^120, q^800; T_11(0..600))
cd ..
python3 -I -B verify_cooper_conj112.py --check
python3 -I -B test_cooper_conj112.py
```

### Verification Summary

- `lake build` (`leanprover/lean4:v4.36.0`, `packages = []`): `RC=0`
- `-DwarningAsError=true` across all 8 `.lean` files: `RC=0`, `0` warnings
- `VerifyAxioms.lean`: `274/274` public theorems (`78` `[]`, `23` `[propext]`, `173` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`)
- Full-environment `Lean.collectAxioms`: `2040/2040` constants (`1215` public + `825` private; `0` `Classical.choice`, `0` forbidden axioms)
- `leanchecker --fresh CooperConj112` & `leanchecker --fresh VerifyAxioms`: `RC=0`
- Independent exact Python oracle: `G_{3,base} = 0` over $\mathbb{Z}$ through $q^{60}$, $G_3 \equiv 0 \pmod 9$ through $q^{240}$, $G_{5,\text{luc}} \equiv 0 \pmod 5$ through $q^{120}$, $G_5 \equiv 0 \pmod{25}$ through $q^{800}$, $T_{11}(0..600)$ exact congruences verified, $U_1(q) = \sum T_{11}(n) X_1(q)^n$ verified over $\mathbb{Z}$ through $q^{30}$.
