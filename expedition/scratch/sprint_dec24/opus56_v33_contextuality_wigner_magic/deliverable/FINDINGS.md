# Findings

All values below are exact. Lean theorem names are given in code font.

## 1. Parity contextuality

**Duality.** For a binary matrix `A` and sign vector `b`, the system `Ax = b` has no solution exactly when some `y` satisfies `yᵀA = 0` and `y·b = 1` (`unsolvable_iff_dual`). A witness also forces at least one violated context for every assignment (`satisfied_lt`).

**Peres-Mermin square.** Two-qubit Pauli multiplication gives signs `+,+,+` for the rows and `+,+,-` for the columns. The witness is the all-ones vector. Every assignment satisfies at most 5 of 6 contexts, and the constant assignment attains 5. Enumeration finds 96 optimal assignments out of 512.

**GHZ paradox.** The vector `e_000 + e_111` has eigenvalues `+1, -1, -1, -1` for `XXX, XYY, YXY, YYX`, so the Mermin value is 4. Each of the 64 deterministic assignments gives exactly `+2` or `-2` and satisfies at most 3 of 4 contexts.

## 2. The CHSH operator identity

Let `A₀, A₁, B₀, B₁` be involutions in any ring, with each `Aᵢ` commuting with each `Bⱼ`. Put `S = A₀(B₀+B₁) + A₁(B₀-B₁)` and `T = A₀(B₀-B₁) + A₁(B₀+B₁)`.

- `S² = 4 - [A₀,A₁][B₀,B₁]` and `T² = 4 + [A₀,A₁][B₀,B₁]`, hence `S² + T² = 8` (`tsirelson_identity`).

- In a rational inner-product space, `‖Sψ‖² + ‖Tψ‖² = 8‖ψ‖²`, and Cauchy-Schwarz gives `⟨ψ,Sψ⟩² ≤ 8‖ψ‖⁴`.

- `‖Sψ‖² = 8‖ψ‖²` holds exactly when `Tψ = 0` (`rigidity`, `rigidity_zero`). The vector `|00⟩ - |11⟩` attains this over the rationals.

- For nonzero rational `ψ` the expectation bound is strict, because 8 is not a rational square (`tsirelson_strict`).

**Rational strategies.** The triple `(3,4,5)` gives `14/5`, with square `196/25 < 8`. Pell pairs `(a,b)` give the exact value `v² = 8 - 4/(a²+b²)²`. Every rational `q` with `q² < 8` is exceeded by a member of this family (`pell_family_dense`).

## 3. Qutrit phase space

The nine phase-point operators are Hermitian, have unit trace, and satisfy `Tr(A_u A_v) = 3δ_{uv}`. The Wigner function of a Hermitian matrix is rational, sums to the trace, and reconstructs the matrix.

**Forward Hudson theorem.** Each of the 12 pure stabiliser states has Wigner function `1/3` on one affine line and `0` elsewhere (`hudson_forward`). The converse for pure states is not proved here.

**Covariance.** The generators `X`, `Z`, `S = diag(1,1,ω)` and `F` act on phase space by affine bijections of determinant one. Their linear parts generate all 24 elements of `SL(2,3)`. The `ℓ¹` norm of the Wigner function is therefore a Clifford invariant for every matrix.

| State | Minimum value | `ℓ¹` norm | Depolarisation at which negativity ends |
| --- | --- | --- | --- |
| Strange, `(0,1,-1)/√2` | `-1/3` | `5/3` | `3/4` |
| Norrell, `(-1,2,-1)/√6` | `-1/6` | `5/3` | `3/5` |
| Sign diagonal, `(1,1,-1)/√3` | `-1/9` | `13/9` | `1/2` |

The Strange and Norrell states have the same norm but different thresholds, so the norm alone does not determine robustness to depolarising noise.

**Sharp boundary.** At `t = 3/4` the noisy Strange state equals the uniform mixture of the eight stabiliser states whose lines miss the origin. On this segment the Wigner criterion and membership in the stabiliser polytope agree (`strange_polytope_sharp`).

## 4. Transversal gates

**Divisibility theorem.** Suppose the generators have weights `0 mod 8`, pair overlaps `0 mod 4` and triple overlaps `0 mod 2`. Every vector of the span then has weight `0 mod 8`. Under matching conditions on `l`, the whole coset `l ⊕ span` has the weight of `l` modulo 8 (`coset_weight_mod8`).

| Property | Steane code | Punctured Reed-Muller code |
| --- | --- | --- |
| Parameters | `n = 7, k = 1` | `n = 15, k = 1` |
| Distances `(d_X, d_Z)` | `(3, 3)` | `(7, 3)` |
| Weights on the zero coset | `0, 4` | `0, 8` |
| Weights on the one coset | `3, 7` | `7, 15` |
| Transversal Hadamard | preserves the stabiliser group | fails |
| Transversal `S` | logical `S†` | not studied |
| Transversal `T` | no uniform phase | logical `T†` |

The Steane failure is explicit: the zero coset contains weights 0 and 4, whose phases are `1` and `-1`. The Reed-Muller failure is also explicit: the `Z`-check on qubits 1, 2, 4, 7 has weight 4, while every `X`-stabiliser has weight 0 or 8.

## 5. The 15-to-1 map

Write `θ = 1 - 2p`. Summing over all accepted error patterns gives

```text
P_accept = (1 + 15 θ⁸) / 16
P_fault  = (1 - 15 θ⁷ + 15 θ⁸ - θ¹⁵) / 32
```

- **Suppression.** `P_fault = 35 p³ P_accept + p⁴ Q(p)`, where `Q` has integer coefficients and `Q(0) = 105`.

- **Fixed points.** With `u = θ²`, the defect is proportional to `θ(1-u)(1 + u + u² - 14u³ + u⁴ + u⁵ + u⁶)`. The sextic is palindromic, and `v = u + 1/u` reduces it to `v³ + v² - 2v - 16 = 0`.

- **Threshold.** There is one crossing in `(0, 1/2)`, inside `(0.141480292656, 0.141480292657)`. The map contracts at every rational rate below this interval and expands at every one above it. No rational fixed point exists in `(0, 1/2)`.

- **Two rounds.** From `p = 1/100` the outputs satisfy `p₁ < 4·10⁻⁵` and `1.6·10⁻¹² < p₂ < 2·10⁻¹²`. From any rate in `[0.141481, 1/2)` the iterates increase strictly and stay below `1/2`.

## 6. The 5-to-1 map

The 16 stabilisers of the five-qubit code all carry sign `+`: one of weight 0 and fifteen of weight 4. Each logical coset has six elements of weight 5 with sign `+` and ten of weight 3 with sign `-`.

For the input `(1 + a(X+Y+Z))/2` the acceptance probability is `(1 + 15a⁴)/16`, and each output component is `(6a⁵ - 10a³)/16` before normalisation. With Bloch length `r = 1 - 2p` and `r² = 3a²` this becomes

```text
1 - 2 p_out = 2 r³ (5 - r²) / (3 + 5 r⁴)
```

- **Suppression.** The leading term is `5p²`, with an exact integer cofactor.

- **Threshold.** The nontrivial fixed point satisfies `7(1-2p)² = 3` and lies in `(0.172673, 0.172674)`. It is irrational.

## 7. Comparison

- The 15-to-1 output is smaller for all `0 < p ≤ 0.118266`, and the 5-to-1 output is smaller for all `0.118267 ≤ p < 1/2`. The crossing rate is irrational (`no_rational_crossover`).

- For every `p` in `[0.142, 0.170]` the 5-to-1 map contracts while the 15-to-1 map expands (`regime_separation`).

- At `p = 1/100` the expected raw input per accepted output is below 18 for 15-to-1 and above 30 for 5-to-1.

The two routines purify different states, which no Clifford gate exchanges. The comparison concerns the scalar error maps only.

## 8. Formula variants that fail

| Variant | Exact status |
| --- | --- |
| `T = A₀(B₀-B₁) - A₁(B₀+B₁)` as the complement of `S` | `T² = S²`, so the sum is `2S²`, not 8 |
| `S² = 8` characterises operators with `T = 0` | Neither can occur unless `8 = 0`; rigidity holds for vectors |
| 5-to-1 threshold equation `7(1-2p)² = 1` | True for the component `a` (`7a² = 1`), false for `1-2p` |
| 15-to-1 threshold inside `(0.141477, 0.141478)` | The map still contracts at `0.141478` |
| Acceptance normalised by `2⁻¹⁰` from the ten `Z`-checks | The four `X`-checks detect phase flips, so the factor is `2⁻⁴` |
| A rational crossover rate | None exists; only rational brackets are possible |
| `1/7` from equating `5p²` with `35p³` | The higher-order terms move the crossing to about `0.1183` |
| Five-qubit code described as the `H`-type routine | It purifies `T`-type states on the `(1,1,1)` axis; the 15-qubit code purifies `H`-type states |

The last row uses the terminology of Bravyi and Kitaev, Physical Review A 71, 022316 (2005). Their `H`-type state is Clifford-equivalent to the state now usually written `|T⟩`.

## 9. What would falsify these results

- An assignment satisfying all six Peres-Mermin contexts, or a ring in which `S² + T² ≠ 8` under the stated hypotheses.

- A stabiliser state with a negative Wigner value.

- A rational mixture of stabiliser states equal to the noisy Strange state with `t < 3/4`.

- A `Z`-type logical operator of weight 1 or 2, or an `X`-type one of weight below 7, on the 15-qubit code.

- An accepted error count of weight 3 different from 35.

## 10. Limits

- The 15-to-1 model assumes ideal Clifford operations and independent phase flips. The step from physical circuits to this model is taken from the literature and is not formalised.

- The 5-to-1 derivation evaluates signed stabiliser sums. The trace rule for each Pauli factor is proved (`pauliExp_trace`); factorisation of the trace over tensor products is a standard fact, confirmed exactly by the dense matrices.

- Thresholds are stated over the rationals. Existence of the real root follows from the sign change and continuity, which `Init` does not provide.

- The formal claims about `transversal T` concern diagonal phases on basis vectors with amplitudes in `Z[ζ₈]`.
