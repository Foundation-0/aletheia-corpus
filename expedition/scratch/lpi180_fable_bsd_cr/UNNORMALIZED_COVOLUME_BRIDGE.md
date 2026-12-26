# The unnormalised covolume bridge: test of FB1, obstruction, and the minimal bridge

## 0. Verdict

**Path 2, with a positive half.** The strong formula for `r ≥ 2` over ℚ is **not proved
here** and is not reduced to anything known.

* FB1 in its literal form ("keep the unnormalised Gram determinant and the ℤ-lattice,
  couple Engine 1 with Engine 2, recover `Reg · |Ш|`") is **false**: `Reg · |Ш|` is not a
  function of the `L`-function at all. It takes different values on isogenous curves,
  which have the same `L`-function (Theorem B3; rank-2 example with ratio exactly 4).
* The hypothesis in the brief that `c_r` sits in the `O(1)` term of the integrated
  explicit formula is also **false**. With the triangular weight, `c_r` appears at no
  order. The `O(1)` term is `Σ γ^{-2} − π²/6` (Theorem A).
* The positive half: `c_r` **is** readable from the same prime data once the weight is
  divided by `log n`. Under RH for `L(E,s)` there is an explicit two-sided enclosure
  (Theorem C). So the obstruction is to the triangular functional `T_L` and to
  normalised Gram data, not to prime sums as such.
* What is recoverable is exactly the isogeny-invariant quotient
  `Q(E) = Ω · Reg · |Ш| · ∏c_p / |tors|²`. The algebra behind this (covolume law,
  regulator law, index law, Cassels' bookkeeping) is proved in Lean.
* The minimal missing statement is one rationality assertion plus its valuations
  (Theorem D).

Status labels used below: **[proved]** = complete argument here, **[Lean]** = also
machine-checked, **[cited]** = classical theorem used as input, **[PR #10]** = claimed in
that PR and not audited here, **[numerical]** = checked by `verify_strong_bsd_cr.py`.

## 1. Notation

`L(E,s) = Σ a_n n^{-s}`, centre `s = 1`, `−(L′/L)(E,s) = Σ_{p,j} A(p^j) log p · p^{-js}`.
`L(E,1+z) = z^r (c_r + c_{r+1} z + c_{r+2} z² + …)` with `c_r ≠ 0`.
`Λ(s) = N^{s/2}(2π)^{-s}Γ(s)L(E,s) = wΛ(2−s)`, and `Λ(1+z) = z^r(λ_r + λ_{r+2}z² + …)`.

    S(T) = − Σ_{p^j < e^T} (A(p^j) log p / p^j) (T − j log p)         (triangular weight)
    G(T) =   Σ_{p^j < e^T} (A(p^j) / (j p^j)) (1 − j log p / T)       (the same, divided by log n and by T)

PR #10's functional is `T_L = 2 S(L) / L²` restricted to good primes
([BSD-Q] l.668, `T_L = r_an + O_E(1/L)`).

    α₁ = c_{r+1}/c_r,   ℓ₁ = 2c_{r+2}/c_r − (c_{r+1}/c_r)²,   Z₂ = 2λ_{r+2}/λ_r.

## 2. Steelman of FB1

FB1 says: only normalised limits were computed in Engine 1, the normalisation was a
choice, so un-normalise. The strongest case for it:

1. **It is true over function fields.** For a constant curve over its own function
   field the Gram determinant of the degree form on `ℤ[π]` is `4q − a²`, and that
   integer is the analytic leading term times `#E₀(𝔽_q)²` [Lean:
   `constant_curve_leading_term`; numerical: 328 curves].
2. **The regulator is a covolume and covolumes obey exact laws.**
   `det(MᵀGM) = (det M)² det G`, `Reg′ · i² = d^r · Reg`, `i · i′ = d^r` [Lean, ranks 1–3].
3. **Descent couples the lattice to `Ш`.** `0 → E(ℚ)/n → Sel^n → Ш[n] → 0` is exactly a
   statement that the saturation defect of a set of points and the size of `Ш` are seen
   together.
4. **The same repository has the leading term over function fields.**

Each point is correct. None of them gives a route from Engine 1 to `c_r`:

* (1) and (4) depend on the Frobenius operator `γ`
  (`DISSECTION_FFBSD_VS_WEAKBSD.md`, §3.2). The degree pairing is integer-valued only
  because heights are multiples of `log q`.
* The "integral coefficients" of `det(I + diag(u)D)^r` are integrality of a polynomial
  in the entries of `D`. `D` is a matrix of real mixed degrees, not an integer matrix,
  so nothing arithmetic is integral there.
* (2) is true and it is the reason the method fails: the covolume changes by `i²` under
  a change of lattice that Engine 1 cannot detect (Theorem B2).
* (3) is true and it is why only the product structure survives (Theorem B3 and §6).

## 3. Theorem A: the triangular explicit formula, exactly

**Theorem A [proved].** For every `T > 0`,

    S(T) = (r/2) T² + α₁ T + ℓ₁ + Σ_{ρ ≠ 1} e^{(ρ−1)T}/(ρ−1)² + Σ_{m ≥ 1} e^{−mT}/m²,

the first sum over nontrivial zeros `ρ ≠ 1` with multiplicity. Moreover

    α₁ = log(2π/√N) + γ_Euler,        ℓ₁ = Z₂ − π²/6,        Z₂ = − Σ_{ρ≠1} (ρ−1)^{-2}.

Under RH for `L(E,s)`, writing `ρ = 1 + iγ`,

    R(T) := S(T) − (r/2)T² − α₁T + Σ_{m≥1} (1 − e^{−mT})/m² = Σ_{γ≠0} (1 − cos γT)/γ²  ∈  [0, 2 Z₂].

*Proof.* `S(T) = (1/2πi) ∫_{(c)} (L′/L)(1+z) e^{Tz} z^{-2} dz` for `c > 1/2` (Perron with
the Riesz kernel; the integral converges absolutely). Move the contour to the left. At
`z = 0`, `(L′/L)(1+z) = r/z + α₁ + ℓ₁ z + …` and `e^{Tz} = 1 + Tz + T²z²/2 + …`, so the
residue of the product with `z^{-2}` is `rT²/2 + α₁T + ℓ₁` [Lean: `riesz_is_residue`].
A nontrivial zero `ρ ≠ 1` gives `e^{(ρ−1)T}/(ρ−1)²`. The trivial zeros of `L(E,s)` are
simple and sit at `s = 0, −1, −2, …` (poles of `Γ`; `Λ(1−m) = ±Λ(1+m) ≠ 0`), giving
`e^{−mT}/m²`. The sum over zeros converges absolutely since `Σ |ρ−1|^{-2} < ∞`.
For the constants, `(Λ′/Λ)(1+z) = log(√N/2π) + ψ(1+z) + (L′/L)(1+z)` is odd in `z` by
the functional equation. Its constant term vanishes, which gives `α₁` with
`ψ(1) = −γ_Euler`. Its linear coefficient is `ψ′(1) + ℓ₁ = π²/6 + ℓ₁` on one side and, from
the Hadamard product `Λ(1+z) = λ_r z^r ∏(1 − z/(ρ−1))` (paired), `−Σ(ρ−1)^{-2} = Z₂` on
the other. The window follows by adding `Σ(1 − e^{−mT})/m² = π²/6 − Σ e^{−mT}/m²` and
pairing `γ` with `−γ`; each term is `(1 − cos γT)/γ² ∈ [0, 2/γ²]` [Lean: `window`]. ∎

**Corollary A1 (what `T_L` sees) [proved].**
`T_L = 2S(L)/L² = r + 2α₁/L + 2ℓ₁/L² + (oscillating)/L²` [Lean: `normalised_deviation`].
The slope is the rank. The `1/L` correction depends only on the conductor. The `1/L²`
correction depends only on `Σ γ^{-2}`. **The leading coefficient `c_r` occurs at no
order.** All three coefficients are invariant under `(c_r, c_{r+1}, c_{r+2}) ↦
κ(c_r, c_{r+1}, c_{r+2})` [Lean: `jet_scale_invariant`, `riesz_scale_invariant`,
`slope_blind_to_leading_coefficient`].

**Corollary A2 (the window pins `r`, not `c_r`) [numerical].** For `11a1, 37a1, 389a1,
5077a1` and all 1280 prime powers below `10⁴`: `0 ≤ R(T) ≤ 2Z₂` holds on the whole
interval, and fails if `r` is replaced by `r ± 1`.

| curve | r | Z₂ | min R | sup R | 2Z₂ | mean R |
|---|---|---|---|---|---|---|
| 11a1 | 0 | 0.25518 | 0.13129 | 0.36377 | 0.51036 | 0.25573 |
| 37a1 | 1 | 0.37922 | 0.18789 | 0.53096 | 0.75844 | 0.38113 |
| 389a1 | 2 | 0.81410 | 0.35543 | 1.20482 | 1.62819 | 0.77539 |
| 5077a1 | 3 | 1.45184 | 0.87083 | 2.27877 | 2.90368 | 1.50598 |

(The mean of `R` is close to `Z₂`, as it must be for `Σ(1 − cos γT)/γ²`.)

## 4. Theorem B: three gauges, one obstruction

A quantity is *invisible* to a method if the method's inputs are unchanged by a
transformation that changes the quantity.

**B1. Scaling gauge [proved, Lean].** Any functional of the form
`Σ_n Λ_E(n) n^{-1} w(log n)` with `w` a polynomial on `[0,T]` equals a sum of residues of
`(L′/L)(1+z)` against a kernel that is meromorphic at `z = 0`. Its polynomial part is a
polynomial in the Laurent coefficients `r, α₁, ℓ₁, …` of `L′/L`, which depend only on
the ratios `c_{r+k}/c_r`. So no such functional determines `c_r`. This covers `T_L`,
every Riesz mean of `−L′/L` of any order, and the radial functional
`x · Re (L′/L)(1+x) → r` of PR #10.

*Scope.* The scaling `L ↦ κL` is formal: `κL` is not an `L`-function. B1 is an
obstruction to a class of functionals, not an information-theoretic impossibility.
Theorem C shows the class is escaped by one division by `log n`.

**B2. Commensurability gauge [proved, Lean].** Engine 1 takes "`m` independent points"
as input and all its controlled quantities are normalised: an orthonormal frame in
`E(ℚ) ⊗ ℝ` ([BSD-Q] l.3407), a Gram matrix that "after normalization … will contribute
the trace `r`" (l.2923), eigenvalue concentration at `1/4`. Replace `P_i` by `k_i P_i`.
The normalised Gram data is unchanged [`correlation_rescale`] and the determinant is
multiplied by `(∏k_i)²` [`det_rescale`, `gram_covolume`]. So nothing in Engine 1 can
distinguish a basis of `E(ℚ)/tors` from a basis of a sublattice of index `i`, and the
covolumes differ by `i²` [numerical: heights recomputed from scratch on sublattices of
index 2, 3, 5 of `37a1, 389a1, 5077a1`].
Keeping the unnormalised determinant therefore needs the index `[E(ℚ) : Γ]`, that is,
saturation. Saturation at `n` is the statement that `Γ/nΓ → Sel^n` has the right image,
and the defect is measured against `Ш[n]`. Engine 1 has no access to it ("Neither proof
uses finiteness of `Ш`").

**B3. Isogeny gauge [proved from cited inputs; Lean; numerical].** This one is not
formal. Isogenous curves have the same `a_p` for all `p`, hence the same `L`-function,
the same `T_L`, the same zeros. So every functional of the Euler product is constant on
isogeny classes. But:

> **Theorem B3.** `Reg(E) · |Ш(E)|` is not constant on isogeny classes. Hence no
> functional of the prime data `{a_p}`, of any kind, equals `Reg · |Ш|`.
> The same holds for each of `Ω, ∏c_p, |tors|, Reg, |Ш|` separately.

*Proof.* Let `φ : E → E′` have degree `d`, and let `i` be the index of `φ(E(ℚ))` in
`E′(ℚ)` on free quotients. Since `ĥ′(φP) = d·ĥ(P)`, the covolume law gives
`Reg′ · i² = d^r · Reg` [Lean: `regulator_law`]. By the Cassels–Tate pairing [cited],
`|Ш|` and `|Ш′|` are squares when finite. So
`Reg′|Ш′| / (Reg|Ш|) = d^r · (square)`. If `d^r` is not a rational square this is not 1:
for a 2-isogeny in odd rank, `Reg · |Ш|` **always** changes [Lean:
`reg_sha_not_invariant`, which includes a proof that `2^(2m+1)` is not a square of a
rational]. For even rank an example suffices; see the table. ∎

Exact data [numerical, with exact isogenies and exact indices]:

| class | rank | curve | Ω/Ω₀ | Reg/Reg₀ | ∏c_p | tors | Ш | Reg·Ш ratio |
|---|---|---|---|---|---|---|---|---|
| 11a | 0 | `[0,-1,1,0,0]` | 1 | – | 1 | 5 | 1 | |
| | | `[0,-1,1,-10,-20]` | 1/5 | – | 5 | 5 | 1 | |
| | | `[0,-1,1,-7820,-263580]` | 1/25 | – | 1 | 1 | 1 | |
| 37b | 0 | `[0,1,1,-3,1]` | 1 | – | 1 | 3 | 1 | |
| | | `[0,1,1,-23,-50]` | 1/3 | – | 3 | 3 | 1 | |
| | | `[0,1,1,-1873,-31833]` | 1/9 | – | 1 | 1 | 1 | |
| 681b | 0 | `[1,1,0,-1154,-15345]` | 1 | – | 4 | 4 | 9 | |
| | | `[1,1,0,-2369,20862]` | 1 | – | 4 | 4 | 9 | |
| | | `[1,1,0,-19,-42812]` | 1/2 | – | 2 | 2 | 9 | |
| | | `[1,1,0,-1149,-15480]` | 1 | – | 1 | 2 | 9 | |
| 777 | 0 | `[1,1,0,-21,0]` | 1 | – | 8 | 4 | 1 | |
| | | `[1,1,0,-16,19]` | 2 | – | 1 | 2 | 1 | |
| | | `[1,1,0,84,105]` | 1/2 | – | 4 | 4 | **4** | |
| | | `[1,1,0,-206,-1221]` | 1/2 | – | 4 | 2 | 1 | |
| 65a | 1 | `[1,0,0,-1,0]` | 1 | 1 | 1 | 2 | 1 | |
| | | `[1,0,0,4,1]` | 1/2 | 1/2 | 4 | 2 | 1 | **1/2** |
| 2454 | 2 | `[1,1,0,-6,0]` | 1 | 1 | 4 | 2 | 1 | |
| | | `[1,1,0,24,30]` | 1/2 | 4 | 2 | 2 | 1 | **4** |

In every class `Ω · Reg · |Ш| · ∏c_p / |tors|²` is the same rational multiple of the first
curve's value [Lean: `class11a_invariant`, …, `class2454_invariant`, by `decide`].
For the two positive-rank classes the Mordell–Weil index is computed exactly from
Vélu's map: `65a`: `φ(P) = −2P′`, index 2, dual index 1; `2454`: `φ(P_i) = −P′_i`, index
1, dual `φ′(P′_i) = −2P_i`, index 4; in both `i · i′ = d^r` [Lean: `dual_index`].
The generators used are saturated at 2, 3, 5, 7 by exact reduction witnesses.
The two regulator ratios do not need the listed points to be full generators: a
2-isogeny identifies the odd parts of the two index defects, and saturation at 2 is
certified, so `Reg′/Reg` is exactly `1/2` and `4`.

*On the `Ш` column.* The values are computed as `c_r |tors|²/(Ω Reg ∏c_p)` and agree
with a perfect-square integer to 30 digits. For rank 2 that is the analytic order only.
The conclusion "`Reg · |Ш|` changes by 4" does not depend on it: Cassels' invariance
with the exact `Ω`, `∏c_p`, `tors` and `Reg` ratios forces `|Ш′| = |Ш|` for the two
curves of conductor 2454 as soon as `Ш` is finite, so the ratio is `4 · 1`.

**Consequence for FB1.** The target of any prime-side method must be isogeny
invariant. Among products of the BSD factors the natural invariant one is the whole
quotient `Q(E)`.

## 5. Cassels' invariance, reduced to its inputs

**Theorem E [Lean: `quotient_isogeny_invariant`; inputs cited].** Let `φ : E → E′` be an
isogeny with dual `φ′`. Put `k, k′` = orders of the kernels on rational points,
`c, c′` = orders of the cokernels on rational points, `s = |Ш(E)[φ]|`, `s′ = |Ш(E′)[φ′]|`,
`P = ∏_v |coker φ_v|/|ker φ_v|`. Assume

    (Sel)  c·s·k′ = c′·s′·k·P          Cassels' Selmer-ratio formula with the descent sequences
    (CT)   |Ш|·s′ = |Ш′|·s             Cassels–Tate duality
    (loc)  Ω′∏c′_p = P · Ω∏c_p         local Euler characteristics
    (MW)   c·t = i·t′·k,  c′·t′ = i′·t·k′,  Reg′·i = Reg·i′

Then `Q(E′) = Q(E)`. The last line of (MW) follows from the regulator and index laws
[`reg_index`]. The proof is the cancellation `P · i′ · s′ · t² = i · s · t′²`
[`index_core`]. The four inputs are classical (Cassels 1965; Tate; Milne) and are
hypotheses of the Lean theorem, not proved in it.

Hand check on `11a3 → 11a1` (kernel `ℤ/5`): `k = 5, k′ = 1, c = 5, c′ = 1, P = (1/5)·5 = 1`,
`s = s′ = 1`; (Sel) reads `5·1·1 = 1·1·5·1`.

## 6. Theorem C: the constant term is readable with a logarithmic weight

**Theorem C [proved; numerical].** Assume RH for `L(E,s)`. For every `T > 0`,

    | G(T) + r(log T + γ_Euler − 1) − α₁/T − log c_r |  ≤  Z₂/T² + 2e^{−T}/T².

In particular `log c_r = lim_{T→∞} [ G(T) + r(log T + γ_Euler − 1) ]`.

*Proof.* For `σ > 0` apply the argument of Theorem A to `L(E, s+σ)`:

    −Σ_{n<e^T} Λ_E(n) n^{-1-σ}(T − log n) = T·(L′/L)(1+σ) + (L′/L)′(1+σ) + Σ_ρ m_ρ e^{(ρ−1−σ)T}/(ρ−1−σ)²,

the sum now over **all** zeros, including `ρ = 1` (multiplicity `r`) and the trivial
ones. Integrate over `σ ∈ (ε, ∞)`. The left side tends to `−T·G(T)` as `ε → 0`. On the
right, `∫ T(L′/L)(1+σ)dσ = −T log L(1+ε)`, `∫ (L′/L)′(1+σ)dσ = −(L′/L)(1+ε)`, and the
central zero gives `r∫_ε^∞ e^{−σT}σ^{-2}dσ = r[e^{−εT}/ε − T·E₁(εT)]`. With
`log L(1+ε) = r log ε + log c_r + O(ε)`, `(L′/L)(1+ε) = r/ε + α₁ + O(ε)` and
`E₁(x) = −γ_Euler − log x + O(x)`, the divergent terms cancel and the three pieces sum to
`−T log c_r − α₁ + rT(log T + γ_Euler − 1)`. Each zero `ρ = 1 + iγ`, `γ ≠ 0`, contributes
`J_γ = ∫_0^∞ e^{(iγ−σ)T}(iγ−σ)^{-2}dσ` with `|J_γ| ≤ ∫ e^{−σT}γ^{-2}dσ = 1/(γ²T)`, and
each trivial zero at most `e^{−mT}/(m²T)`. Divide by `T`; `Σ_m e^{−mT}/m² ≤ 2e^{−T}`. ∎

Remarks.

1. This is Goldfeld's observation about `∏_{p ≤ x} N_p/p` in a smoothed form. Goldfeld's
   unsmoothed asymptotic `∏ N_p/p ~ C(log x)^r` (with `c_r = √2·e^{rγ}/C`) is known to
   need more than RH; the Cesàro smoothing above needs only RH. I expect the smoothed
   statement to be known in essence. The explicit constants and the proof are written
   out here because the verifier tests them. No novelty is claimed.
2. Where does the normalisation come from? The weight `1/log n` is integration of
   `L′/L` from `s = 1` to `s = +∞`, where `L → 1`. That fixes the scaling gauge of B1.
3. The enclosure is isogeny invariant, as it must be by B3: it encloses `log Q(E)` for
   every curve in the class at once.

Numerical test [numerical], all prime powers `n ≤ 10⁴`, enclosure checked at each of the
1280 breakpoints, against `log c_r` and separately against `log Q(E)`:

| curve | r | `exp Ĝ` at `n = 9973` | half-width | `c_r` | `Q(E)` | worst dev / half-width |
|---|---|---|---|---|---|---|
| 11a1 | 0 | 0.25375 | 0.00076 | 0.253841860856 | 0.253841860856 | 0.481 |
| 37a1 | 1 | 0.30600 | 0.00137 | 0.305999773834 | 0.305999773834 | 0.497 |
| 389a1 | 2 | 0.75891 | 0.00729 | 0.759316500288 | 0.759316500288 | 0.529 |
| 5077a1 | 3 | 1.74163 | 0.02983 | 1.731849900119 | 1.731849900119 | 0.546 |

So prime data up to `10⁴` already pins `c₂(389a1)` to within 1% and `c₃(5077a1)` to
within 2%, with a proved (under RH) error bar, while `T_L` at the same height reads
`1.859` and `2.582` for ranks 2 and 3: the slope has not converged and never contains
`c_r`.

## 7. Theorem D: the minimal bridge

**Theorem D [proved, given the inputs named].** Let `E/ℚ` have rank `r`. Assume
`ord_{s=1}L = r` and RH for `L(E,s)` [PR #10], and `Ш(E/ℚ)` finite [PR #10]. The
following are equivalent.

1. Strong BSD for `E`: `c_r = Q(E)`.
2. Strong BSD for one curve isogenous to `E`; equivalently for all of them.
   [Theorem E]
3. `lim_{T→∞} [G(T) + r(log T + γ_Euler − 1)] = log Q(E)`. [Theorem C]
4. For one, equivalently every, subgroup `Γ ⊆ E(ℚ)` of finite index `m` modulo torsion
   generated by `r` points with Gram matrix `H`:
   `c_r = Ω · det H · |Ш| · ∏c_p / (m² · |tors|²)`. [covolume law]
5. **(R)** `c_r / (Ω · Reg) ∈ ℚ^×`, and **(V)** for every prime `p`,
   `v_p(c_r/(Ω Reg)) = v_p(|Ш| ∏c_ℓ / |tors|²)`.

*Proof.* (1)⇔(2) is Theorem E since `L` is an isogeny invariant. (1)⇔(3) is Theorem C.
(1)⇔(4) is `det H = m² · Reg`. (1)⇔(5): a positive rational is determined by its
valuations, and both sides are positive. ∎

What (5) isolates:

* **(R) is the whole analytic difficulty, and it is open for every single curve of
  rank ≥ 2.** As far as I know there is no curve of rank ≥ 2 for which
  `L^(r)(E,1)/(Ω · Reg)` is known to be rational. For `r = 0` it is the theory of modular
  symbols, for `r = 1` it is Gross–Zagier. A proof of (R) for `r ≥ 2` is what "higher
  Gross–Zagier over ℚ" means.
* **(V) is where `Ш` enters**, prime by prime. The known route is the Iwasawa main
  conjecture plus a `p`-adic leading-term formula, and the latter again needs a
  comparison of `p`-adic and complex leading terms, i.e. (R) in `p`-adic form. Finiteness
  of `Ш` alone (Engine 2) gives that the right side of (V) is finite for all `p` and
  zero for almost all `p`. It gives no equality.
* In Weil-étale language (R)+(V) is the statement that the leading coefficient is the
  Euler characteristic of a perfect complex with a real trivialisation by the height
  pairing and the period, which over ℚ is the conjectural framework of Lichtenbaum and
  Flach–Morin, and for a regular model of `E` is known to be equivalent to BSD
  (Flach–Siebel). I cite these from memory and did not re-read them. Over a function
  field this complex exists and the trivialisation is cup product with `e`
  (`DISSECTION_FFBSD_VS_WEAKBSD.md`, §1.2), which is why (R) is automatic there.

**Fusion with rank ≤ 1 [PR #10 + Family 002].** For `min(rank, r_an) ≤ 1` the formula
is claimed by Family 002 once the Selmer corank is ≤ 1, which follows from finiteness
of `Ш`. So under PR #10 and Family 002, strong BSD over ℚ is equivalent to (R)+(V) for
curves of rank ≥ 2, and by (2) it is enough to treat one curve in each isogeny class.

## 8. The Tunnell gate

PR #10 states Tunnell's criterion unconditionally as a corollary of weak BSD
([BSD-Q] Cor. `cor:tunnell`, l.62078). This is a refutation gate: a squarefree `n` with
`L(E_n,1) = 0` and 2-Selmer rank 0 would give `r_an > 0 = rank`.

[numerical, exact integers] For all 1215 squarefree `n ≤ 2000`, with
`R_8, R_32` Tunnell's two ternary representation numbers and `s(n)` Monsky's 2-Selmer
rank:

* `n ≡ 5, 6, 7 (mod 8)` forces `R_8 = 2R_32`;
* `s(n)` has the parity of the root number for every `n`;
* **no** `n` has `R_8 = 2R_32` and `s(n) = 0` (719 values of `n` with vanishing; all have
  `s(n) ≥ 1`);
* the 106 values `n ≡ 1, 2, 3 (mod 8)` with `R_8 = 2R_32` (34, 41, 65, 137, …) all have
  `s(n) ≥ 2`;
* for `L(E_n,1) ≠ 0`, `(R_32 − R_8/2)/2^{ω(n)}` is an integer and its square is the
  analytic `|Ш|`, with distribution `1:240, 4:117, 9:67, 16:33, 25:21, 36:10, 49:5, 64:2,
  81:1`; it is odd exactly when `s(n) = 0`;
* 208 of the 719 vanishing `n` have an explicit rational right triangle with small
  parameters.

The gate does not fire. This is a consistency check on the weak conjecture and on the
strong formula in rank 0. It says nothing about `r ≥ 2`.

## 9. Why-peeling of FB1 (T1–T4)

* **T1, prototype / capacity / bug.** Not a bug in Engine 1 and not a capacity limit of
  prime sums. It is a property of the specific weight: the triangular weight reads
  residues of `L′/L`, and `L′/L` does not contain `c_r` (Theorem A, B1). FB1's premise
  "the normalisation is a choice made after the exact quantities exist" is half right:
  the exact quantity that exists before normalisation is `S(T)`, and it is already
  blind.
* **T2, basis / metric / representation swap.** The proposed swap (normalised limit →
  unnormalised ℤ-lattice covolume) is the right swap for the *arithmetic* side and
  it is exact there (covolume and regulator laws). On the *analytic* side the matching
  swap is `L′/L → log L`, i.e. weight `Λ(n)/n → Λ(n)/(n log n)` (Theorem C). FB1 named
  only the first.
* **T3, dual / quotient / inversion.** Pass to the quotient by the symmetries the
  prime side cannot see: isogeny and finite index. What survives is `Q(E)`, not
  `Reg · |Ш|` (Theorem B3, Theorem E). The wall "recover `Reg · |Ш|`" was the wrong wall.
* **T4, certificate vs open boundary.** Certificate: B1–B3, C, E and the laws in Lean.
  Open boundary: (R)+(V) of Theorem D. The boundary is one identity of real numbers,
  `lim [G(T) + r(log T + γ − 1)] = log Q(E)`, with both sides now explicit and
  numerically equal on rank-2 and rank-3 curves to within a proved-under-RH error bar.
  Nothing in this study moves the boundary.

## 10. Honest scope

* **Not proved:** strong BSD for any curve of rank ≥ 2; (R); (V); any new case of the
  conjecture.
* **Proved here, unconditional:** Theorem A (identity), B1, B2, the algebra of B3 and
  E, the equivalences of D given their inputs.
* **Proved here under RH for `L(E,s)`:** the window in Theorem A, Theorem C.
* **Used as classical input:** Cassels' Selmer-ratio formula, Cassels–Tate, the local
  Euler characteristic formula, Faltings' isogeny theorem (only for the remark that
  equal `L` means isogenous), Tunnell, Monsky.
* **Taken from PR #10 / Family 002 without audit:** weak BSD, RH for `L(E,s)`,
  finiteness of `Ш`, function-field BSD, the rank ≤ 1 formula.
* **Numerical only:** every statement about `c_r`, `Ω`, `Reg` to 30 digits; the analytic
  order of `Ш`. Heights and periods are computed in 256-bit fixed point with integer
  arithmetic and re-computed at 320 bits. The identification of period and regulator
  ratios with small rationals is by 80-bit closeness, not by proof, except for the
  Mordell–Weil indices, which are exact.
* **Lean scope:** the modules formalise the algebra (determinant identities over any
  commutative ring for ranks 1–3, the rational cancellations, the jet invariance, the
  finite window inequality, the class tables). They do not formalise elliptic curves,
  `L`-functions, heights or `Ш`.
