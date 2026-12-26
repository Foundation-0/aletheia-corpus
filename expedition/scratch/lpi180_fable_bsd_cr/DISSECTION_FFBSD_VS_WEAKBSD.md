# Dissection: how `FunctionFieldBSD` gets the leading coefficient, and why `WeakBSD` cannot

Scope of this file. It compares two proofs in `openai/math` PR #10 (Family 386) and the
rank ≤ 1 route through Family 002. Line numbers refer to the local read-only copies in
`scratch/portals/openai_math_pr10/raw/`:

| short name | file |
|---|---|
| [BSD-Q] | `On-the-Birch-and-Swinnerton-Dy_main.tex` (weak BSD over ℚ, "Engine 1") |
| [Tate-FF] | `The-Tate-conjecture-for-diviso_main.tex` (Tate for surfaces, BSD over function fields) |
| [Sha] | `Finiteness-of-Tate-Shafarevich_main.tex` (finiteness of Ш, "Engine 2") |
| [FF-Lean] | `lean_ComparatorChallenges_FunctionFieldBSD.lean` |

**What was and was not checked.** I read the statements and the leading-term sections of
these manuscripts. I did not audit their proofs. Everything below that says "PR #10 proves"
means "PR #10 states and gives an argument for"; the correctness of those arguments is an
input here, not a conclusion. The new mathematics of this study is in
`UNNORMALIZED_COVOLUME_BRIDGE.md`, the verifier and the Lean modules.

Notation: `r` is the rank, `c_r = L^(r)(E,1)/r!`, and

    Q(E) = Ω_E · Reg(E/ℚ) · |Ш(E/ℚ)| · ∏_p c_p / |E(ℚ)_tors|²

is the right-hand side of the strong conjecture ("the BSD quotient").

---

## 1. `FunctionFieldBSD`: the exact mechanism for the leading coefficient

### 1.1 The statement

[Tate-FF] l.272–283 (Theorem `thm:bsd`): for an abelian variety `A` over `K = 𝔽_q(B)`,
`Ш(A/K)` is finite, `ord_{s=1} L(A,s) = r`, and

    lim_{s→1} L(A,s)/(s−1)^r = #Ш · Reg / (#A(K)_tors · #A^∨(K)_tors) · q^{χ(B, Lie 𝒜)} · ∏_v c_v.

[FF-Lean] l.712 defines `formula` as exactly this product and l.748 states
`c ≠ 0 ∧ Tendsto (fun s => f s / (s − 1)^A.rank) (𝓝[≠] 1) (𝓝 c)`.

### 1.2 The chain, link by link

| # | Step | Where | Object that carries it |
|---|---|---|---|
| 1 | `L(A,s)` is a rational function of `t = q^{-s}`, a ratio of characteristic polynomials of Frobenius on curve cohomology | l.244–252, Lemma `lem:geomfrob` (l.5770) | `Φ` acting on a finite-dimensional `ℚ_ℓ`-space |
| 2 | Tate for the surface `Y → B` gives `Br(Y)` finite, hence `Ш(Jac/K)` finite, hence `Ш(A/K)` finite including the `p`-part | l.170–190, l.5040–5160 | cycle map on a surface over `𝔽_q` |
| 3 | Two candidate values for the leading coefficient divided by `(log q)^r` | l.5288–5293 | `q^{χ+d} R·#D^γ / #T(k₀)²` (arithmetic) and `q^b R·N(1/q) / #T(k₀)²` (analytic) |
| 4 | The comparison that has to be proved | eq. `eq:comparison`, l.5295 | `N(1/q) = q^{χ+d−b} · #D^γ`, with `N(t) = det(1 − q t Φ | V_ℓ D)` (Def. `def:frobpolys`, l.5273) |
| 5 | Arithmetic side as an Euler characteristic | Def. `def:weilcomplex` (l.5303), Lemma `lem:arithvalue` (l.5324) | `W^i(𝒰) = H^i(⟨γ⟩, RΓ_et(B̄, 𝒰))` with differential "cup product with `e : ⟨γ⟩ → ℤ`" |
| 6 | The value is `q^χ` times the inverse Euler characteristic of `(W^*(𝒜), e)` | l.5447–5450, citing Geisser–Suzuki Prop. 8.3 | `∏_i (#H^i(W^*, e))^{(-1)^{i+1}}` |
| 7 | Torsion part of that alternating product | l.5457–5462 | `#Ш · ∏c_v / (I · #A_tors · #A^∨_tors)`, `I` = index on free quotients |
| 8 | Free part: the degree discriminant | l.5468–5471 | `Reg/(log q)^r` on full groups, times `I` on connected sections |
| 9 | The index cancels | l.5451–5471 | `[Y′:Y′₀] = I · #Y′_tors / #(Y′₀)_tors` |
| 10 | The cohomology of `(W^*, e)` in degree `i` is an extension of `ker c_i` by `coker c_{i−1}`, where `c_i : (H^i)^γ → (H^i)_γ` | l.5473–5484 | kernel and cokernel of `1 − γ` |
| 11 | On the Mordell–Weil part, "torsion cancels, leaving `R` by the index on the free quotient" | l.5493–5500 | `R = [free quotient : (1−γ)]` on `M/M^γ` |

Three features do all the work.

**(a) The height pairing is an integer.** l.5358–5363: the Poincaré biextension pairs
`W¹(𝒰)` with `W⁰` of the dual model **into ℤ**, and on the image of `e` it is the degree
pairing `δ(x,y) = deg (x,y)^*𝒫`. l.5376–5380: `δ(x,y)·log q` is the canonical height.
So `Reg/(log q)^r` is the absolute determinant of an integer matrix. The regulator is a
lattice index.

**(b) The regulator is a determinant of `1 − γ`.** Step 10–11: the differential `e` is
"project to invariants, map to coinvariants", so its Euler characteristic is a product of
`#coker(1−γ)/#ker(1−γ)` over the geometric cohomology groups. Finite groups contribute 1.
The Mordell–Weil group contributes the index `R`; the divisible group `D` contributes
`#D^γ`, which is `|det(1 − γ | T_ℓ D)|` prime by prime (l.5392–5398).

**(c) The analytic side is the same determinant.** `L` is a polynomial in `t`, so its
leading coefficient at `t = 1/q` is the value of the cofactor polynomial there:
`N(1/q) = det(1 − Φ | V_ℓ D)`. Equation `eq:comparison` then compares two expressions for
the determinant of one operator on one finite-rank module, up to the explicit power of
`q` coming from `Lie 𝒜`.

The leading term is therefore obtained by **finite-dimensional linear algebra over ℤ**:
`ord = rank` is semisimplicity of `γ` at eigenvalue 1, and `c_r` is `det(1−γ)` on the
complement, read once as an Euler characteristic of finite groups and once as a value of
a polynomial.

### 1.3 A model where every term is elementary

For a constant curve `E₀/𝔽_q` over its own function field `K = 𝔽_q(E₀)`, with
`N₁ = #E₀(𝔽_q) = q + 1 − a`:

    L(E₀/K, s) = ∏_{i,j} (1 − α_i α_j q^{-s}) / ∏_i (1 − α_i q^{-s})(1 − α_i q^{1−s}),    {α₁, α₂} = {α, ᾱ}.

The two factors with `α_iα_j = q` vanish at `s = 1`, so the rank is 2 and

    L^*(1)/(log q)² = (1 − α²/q)(1 − ᾱ²/q) · q / N₁² = (4q − a²)/N₁².

On the arithmetic side `E₀(K) = E₀(𝔽_q) ⊕ End_{𝔽_q}(E₀)`, the torsion has order `N₁`,
`χ = 0`, all `c_v = 1`, and the degree form `⟨f,g⟩ = deg(f+g) − deg f − deg g` on
`ℤ[π] ⊆ End` has Gram matrix `[[2, N₁−1−q],[N₁−1−q, 2q]]` in the basis `1, −π`, of
determinant `4q − a²`. So `Reg(ℤ[π])/(log q)²` equals the analytic numerator exactly, and
`|Ш| = [End(E₀) : ℤ[π]]²` absorbs the index. The verifier checks this for 328 curves over
`𝔽₅, 𝔽₇, 𝔽₁₁, 𝔽₁₃` (section S3) and the Lean module `ExplicitFormulaSeparation` proves the
two polynomial identities (`constant_curve_leading_term`) and that the analytic leading
term is a polynomial in the two point counts `N₁, N₂` (`leading_from_power_sums₂`).
In this model the "unnormalised Gram determinant" **is** the leading coefficient. That
is the true core of the FB1 intuition. Section 3 shows why it does not survive over ℚ.

---

## 2. Rank ≤ 1 over ℚ: Family 002 plus PR #10

Family 002 (`CONTENTS.md` l.32–41): the full leading-term formula for every `E/ℚ` whose
`q^∞`-Selmer group has corank 0 or 1 for some prime `q`, with `Ш` finite and all primes
included.

The fusion with PR #10 is one line in each direction:

* `r_an ≤ 1` ⟹ (Gross–Zagier, Kolyvagin) `rank = r_an` and `Ш` finite ⟹ Selmer corank
  `= r_an ≤ 1` at every prime ⟹ Family 002 applies. This direction does not need PR #10.
* `rank ≤ 1` ⟹ ([Sha], `Ш` finite) Selmer corank `= rank ≤ 1` ⟹ Family 002 applies and
  returns `r_an = rank`. [BSD-Q] gives `r_an = rank` independently.

So strong BSD is claimed for every `E/ℚ` with `min(rank, r_an) ≤ 1`.

**Why this stops at 1.** Every proof of the formula in corank ≤ 1 has the same analytic
anchor: a formula that expresses the leading coefficient as a height of **one explicit
point** times a period.

| rank | anchor | what it gives |
|---|---|---|
| 0 | modular symbols (Manin, Drinfeld) | `L(E,1)/Ω ∈ ℚ`, with controlled denominator |
| 1 | Gross–Zagier, and its `p`-adic forms | `L′(E,1)/(Ω · ĥ(y_K)) ∈ ℚ^×` for a Heegner point `y_K` |
| ≥ 2 | none over ℚ | the Heegner point is torsion; no cycle is known whose height pairing matrix has determinant `L^(r)(E,1)/Ω` |

The `p`-part is then pinned by the Iwasawa main conjecture, which needs the anchor to
relate the `p`-adic `L`-function's leading term to the complex one. With corank ≥ 2
there is no anchor and Family 002's method has no starting point. This is the same wall
as in Section 3, seen from the other side.

---

## 3. What breaks from `𝔽_q(C)` to ℚ for `r ≥ 2`

### 3.1 Side by side

| | `FunctionFieldBSD` | `WeakBSD` over ℚ (Engine 1) |
|---|---|---|
| analytic object | `L(A,s) = P(q^{-s})`, a polynomial ratio; finitely many zeros in `t` | entire function of order 1, infinitely many zeros, no period in `Im s` |
| how the order is read | multiplicity of the root `t = 1/q` of a characteristic polynomial | `T_L = −(2/L²) Σ (L − j log p) A(p^j) log p / p^j → r_an` ([BSD-Q] l.668), a limit |
| what the prime data is used for | finitely many point counts fix `P` exactly | a Riesz mean of `−L′/L`; only the slope of a quadratic polynomial in `L` is used |
| height pairing | integer-valued degree pairing `δ`, `ĥ = δ · log q` | real-valued; "we can orthonormalize the chosen basis" ([BSD-Q] l.3407), "after normalization its Gram matrix will contribute the trace `r`" (l.2923–2925) |
| lattice | `A(K)/tors` with its ℤ-structure; index `I` tracked and cancelled | any `m` independent points; statements invariant under finite-index change |
| `Ш` | enters as `H¹_et(B, 𝒜)`, the torsion of `W¹` | "Neither proof uses finiteness of `Ш`"; `Ш` never appears |
| regulator | `det` of `1 − γ` on a free quotient = a lattice index | never formed |
| leading coefficient | `q^χ ·` inverse Euler characteristic of `(W^*, e)` | "We do not determine `c_r` in general" ([BSD-Q] l.269) |

### 3.2 The exact object that is missing

**The broken lemma is `eq:comparison` together with Definition `def:frobpolys`, and the
object they need is the operator `γ`.**

Precisely, the function-field engine uses `γ` three times:

1. as the generator of the Weil group `⟨γ⟩ ≅ ℤ`, whose character `e` is the differential
   of the complex `(W^*(𝒜), e)` (Def. `def:weilcomplex`);
2. as the operator whose `1 − γ` has finite kernel and cokernel on each geometric
   cohomology group, so that the Euler characteristic is a product of indices (l.5473–5500);
3. as `Φ = γ^{-1}` in `N(t) = det(1 − qtΦ | V_ℓ D)`, which makes the analytic leading
   coefficient the value of a polynomial (l.5273–5296).

Over ℚ each use fails for a concrete reason.

* **No (1).** `Spec ℤ` has no constant-field extension, so there is no ℤ-cover whose
  group cohomology computes arithmetic cohomology from geometric cohomology. The
  short exact sequences `0 → (H^{i−1})_γ → W^i → (H^i)^γ → 0` (l.5336–5340) have no
  analogue; there is no "geometric" `Ē` over `ℤ̄` on which a single operator acts.
* **No (2).** Without `γ` the regulator is not an index. Over ℚ the Néron–Tate pairing
  takes values in ℝ, not in `ℤ · log q`, so `Reg` is the covolume of a lattice in a real
  vector space with no rational structure on the target. (Corollary 2 in the bridge
  file: the covolume alone is not even an invariant of the `L`-function.)
* **No (3).** `L(E,s)` is not `det(1 − q^{-s}Φ | V)` for any finite-dimensional `V`:
  it has infinitely many zeros and they are not periodic in `Im s`. So there is no
  polynomial `N(t)` whose value is the leading coefficient, and no finite set of `a_p`
  determines `c_r`. The finite Newton extraction of Section 1.3 has no analogue; it is
  replaced by a limit (Theorem C of the bridge file).

For `r ≤ 1` the missing determinant is replaced by one Heegner point (Section 2). For
`r ≥ 2` a replacement would need a height **matrix** of `r` explicit points or cycles
with determinant `L^(r)(E,1)/Ω`. Over function fields such a statement exists for
derivatives of every order (Yun–Zhang, via moduli of shtukas with `r` legs), and it uses
exactly the structure that is absent over ℚ: a product of `r` copies of the curve over
the constant field. I cite this from memory and have not re-read the source.

### 3.3 What does transport

| component | transports to ℚ? | status |
|---|---|---|
| index cancellation `(#Ш ∏c/(I·t·t′)) · (Reg·I)` | yes, pure algebra | Lean: `weil_etale_index_cancel` |
| regulator under finite-index change, `det(MᵀGM) = (det M)² det G` | yes | Lean: `gram_covolume` (ranks 2, 3 over any commutative ring) |
| regulator under isogeny, `Reg′·i² = d^r·Reg`, `i·i′ = d^r` | yes | Lean: `regulator_law`, `dual_index`; verifier S5 with exact indices |
| invariance of the whole quotient under isogeny | yes (Cassels) | Lean: `quotient_isogeny_invariant`, from the four classical inputs |
| leading coefficient as a determinant of one operator | **no** | Section 3.2 |
| leading coefficient from finitely many point counts | **no** | Section 3.2, item 3 |

### 3.4 Why-peeling of the break (T1–T4)

* **T1, vocabulary.** "Weil-étale", "Artin–Tate", "inverse Euler characteristic" are
  names for one computation: the alternating product of `#coker/#ker` of `1 − γ`.
* **T2, mechanism.** `L^*(1) = det(1 − γ | complement of the 1-eigenspace)`, computed
  twice. The equality of the two computations is `eq:comparison`.
* **T3, principle.** A finitely generated ℤ-module with an automorphism has a
  determinant; the determinant is multiplicative in exact sequences; finite modules
  contribute 1. Nothing analytic is used after rationality of `L`.
* **T4, bare operator.** `M ↦ #coker(1−γ|M)/#ker(1−γ|M)`, a Herbrand quotient for the
  group ℤ. Over ℚ there is no ℤ acting. What is left is the part of the bookkeeping
  that never mentioned `γ`: indices, covolumes and their behaviour under isogeny. That
  part is proved in Lean here, and it is exactly the part that cannot produce a number
  equal to `c_r`, because `c_r` enters only through the determinant.
