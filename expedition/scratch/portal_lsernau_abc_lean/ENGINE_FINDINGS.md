# ENGINE FINDINGS — LPI-144 Wave 2B (Mistral-5 Flash PRIMARY)

## Q1: Seed Engine
`Seed` constructs a **finite-dimensional `Functional`** on `TensorClass (𝓞 K) (Fin 4)` — NOT a filtration/Hilbert/Banach space. It's a real-valued function `F ≥ 0` on tensor classes, multiplicative under Kronecker product, monotone for Strassen's `≼`. The wire metric `d(p,q)` gives `m^(d(p,q))` on `m×m` identity matrices. **Proof:** Cantor diagonal argument — assume all functionals are tree-like → planar graph vertex counts compress → self-evaluating circuit + `1/4` shift gives contradiction mod 1. **Shellsort** (`Lib/Circuit/Shellsort.lean`): Pratt's sorting network (`≤ t²` passes for `2^t` entries) used to test multiset equality in the node ring.

## Q2: Castelnuovo-Severi → RH
`exists_castelnuovoSeveri` (`New/Zeta/CastelnuovoSeveri.lean:130`): `∑ Λ_σ(m) ∫ f_τ(mμ) f_{στ}(μ) dμ ≤ (∫ f dμ)(∫ f dμ/μ) + C·error`. Analogue of Weil's `D·D ≤ 2d₁d₂`. **Mechanism:** random vector `V` → digit points `y_i` → upper bound `ΣH(y_i) ≤ z∫f dμ` (archimedean) vs lower bound via local gains at `𝔭` (non-archimedean intersection). **Replaces Stepanov multiplicity** with height-based orthogonality of digits coinciding mod `𝔭`. → `hasOneSidedPrimeBound` → Bombieri/Landau → `NumberField.riemannHypothesis`.

## Q3: WittVanishing → abc, `12n+89` origin
`Atlas.exists_vanishingChain` (`New/WittVanishing/Main.lean:155`): Liouville mod `p` — polynomial in Witt coordinates with cleared poles on `T_i` is small on `T_{i+1}` and `π(G)=0`. **Jet duality:** digit filtrations annihilate polynomials as `∂^i δ_w/i!` do. **Chain:** auxiliary poly `P` imitating `dx^D·x^j` (`D=512(l+3)`, `j=2900`) → `(r-2900)h < r(rad+96h/r)` → `r(h-rad) < 3000h` → slope `1+1/(n+1)`. **`12n+89` = `2(l+q)+71`** where `l=6n+9-(n+2)/8`, `q=(n+2)/8` → `l+q=6n+9` → `2(6n+9)+71=12n+89`. The `71=48+6+15+2` from `2^48` base + rounding in `threshold_le`.

## Q4: Law-3 Audit Verdict — CLEAN
- **RH chain:** `NumberField.RiemannHypothesis` (repo, about `dedekindXi`) → `Theorems.Riemann` (Mathlib's `RiemannHypothesis` about `riemannZeta`). Bridge via cyclotomic fields. All definitions standard.
- **abc chain:** `Theorems.abc` uses ONLY Mathlib `radical`, `Nat.Coprime`, `Real.exp`. Custom `logRadical`/`absLogHeight₁` confined to internal proofs.
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound`. Zero `sorry`.
- **No coercion/totalization traps detected.**

## SOP-27 Peel Summary
(a) **Seed:** needed because tree metrics give `ν(t,1)=1+O(|t|)`, lacking `t²` curvature for Gaussian exponents. Diagonal argument proves existence without construction. Bedrock: 4-point tree condition is concrete combinatorics.
(b) **Double-exp:** from crude bounds `2^35` (Witt range) + `512` (counting) + `2900` (aux poly) + `64` (absorption). Each optimizable. Bedrock: `(D-j)h < D(rad+96h/r)` with `D=r=512(l+3)`.
(c) **Witt coords:** `W_2(𝔽_p)` addition mixes `x₀,y₀` multiplicatively in `x₁` — provides "product rule" substituting for `d/dx`. Bedrock: concrete ring `W_n(𝔽_p)`.
(d) **Arakelov height:** filtration cone height `H` satisfies `H≥0`, `H(x∔y)≤H(x)+H(y)`, `H(𝓘(Z))=0` — the product formula for this setting. Bedrock: slope inequality from Hadamard bound.

## Future-Back: 3 Bottlenecks
1. **`2^35` → `2^10`:** cuts `exp(2^(2^(12n+89)))` to `exp(2^(O(n)))`. Target: `WittVanishing/Main.lean` gluing step.
2. **`j=2900` → `j<100`:** cuts `12n+89` to `≈0.4n`. Target: `AuxiliaryPolynomial.lean` tail bounds.
3. **Standalone 500-line WittVanishing:** extract gluing+one-denominator without GaussianModel/FiltrationCone deps.

## Top 5 Astra Frontier Strikes
1. Reduce `2^35` in `InVanishingRange` → single-exponential abc constant. Kill-gate: `H ≥ Y^(2^10·κ)` suffices.
2. Reduce `j=2900` to `<100` in auxiliary polynomial. Kill-gate: sharper `meanDeficit` tail bound.
3. Extract standalone WittVanishing lemma (≤500 lines, Mathlib-only imports).
4. Direct construction of non-tree functional (bypass 30-file Seed diagonalization).
5. Sharpen Castelnuovo-Severi error term `C` to explicit `<100`.

## U-1..U-5 Cross-Pollination
**Exact transfers TO engine:** Moissanite (planar tensor networks, Strassen duality, circuit diagonalization, spectral decomposition, Shellsort) — all EXACT. incentre-lattices (Hadamard bound, Arakelov positivity) — EXACT. math0 (HN filtration = Newton polygon) — partial. **NO transfer from:** LPI-145 (Cohen-Lenstra, L_N[1/3], Erdős-Hajnal).
