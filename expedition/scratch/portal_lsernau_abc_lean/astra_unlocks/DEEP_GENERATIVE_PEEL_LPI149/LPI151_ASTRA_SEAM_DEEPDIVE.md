# LPI-151 Astra | Four seams in the Lean proof

**Main findings.** The positive square comes from a second, independent crossing calculation involving partial transpose. The lift in (A) works with a single vector even when the two profiles differ. A genuine strong-subadditivity inequality is already in the Gaussian construction. S6's 72 passes on the staged sources. Retaining the rational chart error gives **70** with the same counting argument. A separate necessary inequality shows why even varying the Gibbs scale cannot change the asymptotic order of this particular certificate.

**Evidence and paths.** The workspace has no top-level `src/New`. Unprefixed paths are relative to `repo/src/New/` at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, and `Lib/` means `repo/src/Lib/`. Prefix `P/` means `abc_lean_pr_stage/src/New/` at `d8e7713d153babf820a48c67cbfa913f7136ce13`. These are the two trees distinguished in [S6](S6_FIVE_PATH_CONVERGENCE_BRAID.md#L9). The plane and edge files live under `Model` and the Gibbs file under `Vojta/AuxiliaryPolynomial`. I use [S2](S2_SEED_METATHEOREM_FABLE.md), [S4](S4_NOCALCULUS_MISTRAL5.md), S6 and [S6B](S6B_ADVERSARIAL_CONVERGENCE_MISTRAL5.md) as claims to test. Source citations identify existing declarations. “Deduction” means a proof here. The appendices give reproducible Lean checks using cached imports, with the remaining hypotheses visible. No priority claim or whole-project rebuild is implied.

## 1. Where the two powers of length enter

### 1.1 The discrete contradiction supplies a strict inequality

In `Seed/Tensor/Functional.lean:171–176,228–230,355–357` the distance is the base-two logarithm of a two-leg GHZ value. For nonempty finite alphabet \(A\),
\(F(\mathrm{wire}_{ij}(A))=\exp(d_{ij}\log\#A)\). The target reads

```lean
def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3
```

Write \(H=d_{01}+d_{23}, V=d_{03}+d_{12}, D_*=d_{02}+d_{13}\). Comapping by a relabelling pulls back distances (same file, 152–180). The *negation* thus bounds the diagonal by the larger side pairing for every functional. Under this temporary hypothesis `h : ¬HasNonTreeFunctional K`, `Seed/Uncrossing/ThinCycles.lean:67–104` proves

```lean
theorem diagonals_isAsympRestriction_sides {ε : ℝ} (hε : 0 < ε) : (wires (𝓞 K) diagonals, 1 + ε) ≼
    AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
```

Why the closure and the slack? Both generators cost one. Together their four sides cover a connected ring, giving a finite implied price for every class (81–86). If \(F\) obeys those prices then \(2^{D_*}\le\max(2^H,2^V)\le e<e^{1+\epsilon}\). The strict final bound activates `rel_of_forall_lt` in `Seed/Tensor/Duality.lean:217–245`. Its Hahn–Banach-type extension machinery (92–104,158–215) separates bounds. This step gives no second derivative.

* `Seed/Uncrossing/ThinCycles.lean:62–63,207–226,237–257` converts the price into \(k_0+k_1\le n+r\). For fixed \(C\), eventually in \(r\), if \(n+r\le k,\ k+b\le Cr\) and there are at most \(2^k\) input families, every integer multiple satisfies
  \[
  \mu U=X+\sum_i\mu'_iY_i+2^b Z,\qquad \#\iota<2^r,\quad |X(x)|\le 2^{3k+1}.
  \]
  Short orthogonality relations transfer first. Lattice transference and coefficient rounding supply the error independent of \(b\). Exact routing is unnecessary.
* `Seed/Uncrossing/PatchLemma.lean:406–461` and `Seed/VertexReduction/Main.lean:83–99` turn this into an iterated reduction. The previous approximation is used at \(gV\) sites, leaving half the tolerance at \(V\). `Seed/Main.lean:95–109` gives `∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t)` for **each** \(g\ge2\).
* The test for a consistent list must fit the smaller model. `Lib/Circuit/Shellsort.lean:121–127,138–157,193–215` uses the pass \(\max(y_{u-h},\min(y_u,y_{u+h}))\) with padded ends. The \(2h,3h\) order conditions give \(h\)-order and the passes preserve entries under the specified hypotheses. For \(bJ\le2^t\) a single list of length \(\le t^2\) satisfies `l.foldr pass x = l.foldr pass y ↔ entries x = entries y`. `Lib/Circuit/Sort.lean:59–83` and `Seed/Diagonalization/Listing.lean:202–238,248–260` use this to compare the two multisets of port letters, including boundary data, in tables of \(3a\) lines.
* `Seed/Diagonalization/Defs.lean:315–321,344–350` puts the quarter on a distinguished guess. `Seed/Diagonalization/Evaluator.lean:229–234` gives, under the size and fit guards, `Φ α = α.valueModOne cap α + (1 / 4 : ℝ)` on valid surfaces. `Seed/Diagonalization/NodeSurface.lean:367–389` shrinks local values, and `Seed/Diagonalization/PatchEvaluation.lean:381–399` evaluates the intervening surface with short words. The two different size budgets matter (`Seed/Diagonalization/NoVertexReduction.lean:136–177`).
* At the second surface's own code, \(x_1,x_2\in\mathbb R/\mathbb Z\) obey \(\|x_1-x_2-1/4\|,\|x_2-x_1-1/4\|\le1/8\). Adding gives \(1/2=\|-1/2\|\le1/4\). Two quarter shifts work because their sum is far from an integer. Two half shifts would fail. Lines 96–105,186–216 of that file produce `∃ g ≥ 2, ¬∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t)`. `Seed/Main.lean:116–119` discharges the contrary hypothesis.

The contradiction selects no numerical \(D_*-\max(H,V)\). Even its scale is free by `Functional.scale` (`Seed/Tensor/Functional.lean:314–333`). The square in the sorting budget and the quarter in the circle disappear from the geometry.

### 1.2 A second crossing calculation supplies the quantitative modulus

**This is where a real variational argument occurs.** Write \(S(m)=\log\#\mathrm{lowEnergyStates}(M,N,m)\). `Lib/Combinatorics/Fermion.lean:211–235,242–254` proves a Chernoff bound and takes a finite maximum of \(S(k)-\beta k\) for \(k\le D\). The mode energies give \(\sum_k e^{-\beta|k-M|}\le1+2/\beta\), hence
\[
 S(k)\le\beta k+2N(1+2/\beta),\quad
 \beta m\le S(m)\le24N/\beta,\quad S(k)\le S(m)+\beta(k-m).
\]
The last two bounds use the maximizing \(m\), comparison with zero and Chernoff at \(\beta/2\), for \(0<\beta\le1\). This is a supporting line to a discrete entropy graph. No concavity assumption is needed.

`Lib/Combinatorics/FermionSplit.lean:176–206` takes \(M=N^2\), cutoff \(2M+N\), and complementary energies \(e+e'=2m+N\). The linear terms leave exactly \(\beta N\). For all sufficiently large \(N\) there are \((N+1)^4\) integer matrices on \(A\times\{0,1\}^N\) with
\[
 \sum_iT_i=1,\qquad \alpha=\log\#A\le24N/\beta,\qquad
 \log\operatorname{rank}T_i+\log\operatorname{rank}T_i^\Gamma\le2\alpha+\beta N .
\]
Here \(1\) is the identity matrix and \(\Gamma\) is partial transpose. This decomposition is independent of the temporary tree hypothesis.

For \(0\le r\le1,\ d(p,c)\le rL,\ d(c,q)\le(1-r)L\), take the mean extension (`Model/Geodesic/RandomPoint.lean:186`), \(m_r=\mathrm{along}(p,q,r)\), and \(a=d_G(\mathrm{of}\ c,m_r)\). In `Model/Geodesic/Convexity.lean:164–225` the two placements \([p,p,c,c]\), \([c,q,q,c]\) give ordinary and transposed ranks, each with coefficient \(r(1-r)L\). If the large wire has length \(\ell\), its shortfall \(2r(1-r)L-\ell\le L-d(p,q)=\Delta\). The entrywise sum costs only \(4\,\mathrm{ghzRate}(y)\log(N+1)\). Thus
\[
 \ell\alpha+Na\log2\le r(1-r)L(2\alpha+\beta N)+O(\log N)
 \quad\Longrightarrow\quad a\log2\le24\Delta/\beta+\beta L .
\]
For two such points \(c,c'\), put \(\delta=d(c,c')\le L\). At \(\delta>0\) take \(\beta=\delta/(4L)\). The triangle via \(m_r\) gives
\[
 \delta\log2\le192L\Delta/\delta+\delta/2,\qquad
 \boxed{\delta^2\le32^2 L(L-d(p,q))}.
\]
This is `uniform_convexity` at 232–260. At zero detour the true intermediate points agree metrically with the random ones, yielding log-convexity and Busemann convexity (268–314). The reciprocal cost \(1/\beta\) balanced against \(\beta\) explains the square in the **lower curvature bound**. A hypothetical cost \(\beta^{-a}\) instead gives \(\delta^{1+a}\lesssim L^a\Delta\) by the same absorption. This changes a bound only. It supplies no matching expansion.

### 1.3 Why the selected axis has a finite, strictly positive coefficient

1. `Model/Geodesic/NormedPlane/Existence.lean:303–309` rewrites the witness as `F.gromovProduct 3 0 2 < min (F.gromovProduct 3 0 1) (F.gromovProduct 3 2 1)`. At an intermediate radius the rays to 0 and 2 are separated by at least twice the excess over the smaller product. One must be apart from the ray to 1. Mean extension and polar coordinates give a strip with distinct endpoints (211–221,256–296).
2. A widest strip has axis speed \(\sigma>0\). Magnify a subinterval to see \(d(u,w)\le(w-u)\sigma\). Applying this to the three pieces forces equality by the triangle inequality. Magnification at \(1/2\) with scale \(e^s,\ s\to-\infty\), and a compact cluster point give the whole axis (149–190). Sliding in both directions gives translation invariance. Convex shrinking and subdivision give homogeneity (61–105). The result is `Nonempty (GeodesicFunctional (𝓞 K))` with `norm : Seminorm ℝ Plane`, `norm_pos : ∀ p ≠ 0, 0 < norm p` and `dist_eq_norm_sub (p q) : toFunctional.dist p q = norm (q - p)` (`Model/Geodesic/Basic.lean:84–88`).
3. `Lib/Convex/SecondOrder.lean:25–43,50–65` invokes `ν.convexOn.ae_exists_isLittleO volume`. At a good \(z\ne0\), take a supporting \(g\), \(e\ne0\) in its kernel, \(u=z/\nu(z)\), \(\kappa=\nu(z)B(e,e)/2\). Alexandrov's expansion gives
   \[
   \forall x,\quad y[\nu(xe+yu)-y]\longrightarrow\kappa x^2.
   \]
   This supplies finiteness and order two, allowing \(\kappa=0\) for an arbitrary norm.
4. Put \(k_y=\max_\pm y[\nu(yu\pm e)-y]\), \(d_y=y+k_y/y\). Apply the boxed estimate at \(r=1/2\), \(L=2d_y\), endpoints \(\pm yu\), candidates \(\pm e\). `Model/Geodesic/Basic.lean:151–176` gives
   \[
   4\nu(e)^2\le64^2[k_y+(k_y/y)^2]\longrightarrow64^2\kappa .
   \]
   In particular **\(\kappa\ge\nu(e)^2/1024>0\)**. This explicit consequence is stronger than the exported sign.
5. `Model/Geodesic/NormedPlane/Minimal.lean:36–47,86–108` changes axes by \(A(x,y)=x e/\sqrt\kappa+yu\), then chooses a pointwise minimal functional with those distances. `IsMinimal : Prop := MinimalFor (·.dist = f.dist) (⇑) f`. `IsCurved.tendsto_mul_norm_sub` (`Model/Geodesic/Basic.lean:184–188`) is literally
   `(x) : Tendsto (fun y => y * (F.norm (x, y) - y)) atTop (𝓝 (x ^ 2))`.
   Use \(x=\pm1,y=1/|t|\) to get \(\nu(t,1)=1+t^2+o(t^2)\) on both sides. No higher Taylor coefficients are assumed.
6. Minimality makes the rescaled competitor below \(F\) equal to \(F\) (`Minimal.lean:54–81`), so `F.comap (t • y) a = F.comap y a ^ t` for \(t>0\). The adelic competitor with the same distances satisfies \(H(a)^n\le F(a)^n e^{\lambda h}\) at fixed mass bound, hence \(H\le F\). `Model/Geodesic/Main.lean:91–92,100–126,133–136` concludes
   `∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsHomogeneous ∧ F.ObeysLiouville`, the last field meaning `∀ 𝒱 : WeightedValuedPoints K, F.adelicLogBounds 𝒱 ≤ F.logBounds`. Minimality preserves already chosen curvature.

**Power-law test, a deduction correcting S2 lines 60–65 and 119.** For \(1<p<\infty\), \(\nu_p(t,1)=(1+|t|^p)^{1/p}=1+|t|^p/p+o(|t|^p)\). Its unit square has \(D_*=2\cdot2^{1/p}>2=H=V\). Thus the strict four-point condition alone allows every such exponent. At the vertical axis \(y[\nu_p(1,y)-y]\sim y^{2-p}/p\). For \(p>2\) the midpoint bound fails even before selecting axes. For \(1<p<2\) the infinite limit disqualifies this axis from the finite expansion. At \(u=2^{-1/p}(1,1)\), \(e=2^{-1/p}(1,-1)\), the same norm gives \(1+(p-1)t^2/2+o(t^2)\) along \(u+te\). No realization of an arbitrary \(\ell_p\) norm as a Seed functional follows. Changing only the initial four-point test while still obtaining a geodesic functional cannot remove the quadratic selection. The proof classifies one normalized germ, not the global norm. A CLT plays no role.

### 1.4 The coefficient \(1/2\) comes from subtracting the self-rates

Write \(V\) here for the two-edge GHZ rate. `Model/Gaussian/Rank/Edge.lean:87–132` gives the exact formula
\[
 V=d(a,b)+(a|b)_0-((1-s')a|(1-t')b)_0 .
\]
The upper bound glues triangles using submodularity (§3), and the lower fills a parallelogram using Minkowski additivity. `Stage.netRate` (265–267) is \(M[V(s,t)-(V(s,s)+V(t,t))/2]\). Put \(\phi=2/(\epsilon^2\sqrt M)\), \(a=-(\phi,1/2), b=(0,1/2)\) (179–197). For fixed small \(\epsilon>0\), \(x,y>0\),
\[
 M(xa|yb)_0=\tfrac M2[\nu(x\phi,x/2)+y/2-\nu(x\phi,(x+y)/2)]
 \to C(x,y)=\frac{4xy}{(x+y)\epsilon^4}.
\]
Indeed \(M[\nu(x\phi,h)-h]\to(2x/\epsilon^2)^2/h\) by the tall-vector limit (292–318). With \(x=1-\epsilon-\epsilon^2s,\ y=1-\epsilon-\epsilon^2t\) the common triangle cancels, leaving
\[
 \frac{C(x,x)+C(y,y)}2-C(y,x)
 =\frac{(y-x)^2}{(x+y)\epsilon^4}=\frac{(s-t)^2}{x+y}\to\frac{(s-t)^2}{2}.
\]
`tendsto_netRate [F.IsHomogeneous] (s t : ℝ) : Tendsto (·.netRate F s t) lateStages (𝓝 ((s - t) ^ 2 / 2))` also has ambient `[F.IsCurved]` (243–248,286,325–359). The order is \(M\to\infty\) then \(\epsilon\downarrow0\). The sign is positive. This is a **net rate**, zero on the diagonal. `Model/Gaussian/ProductFormula/Rank.lean:401–409` uses Liouville for the weighted loss. `Model/Gaussian/Main.lean:134–145` builds local log volumes via generalized mean slopes, then `Model/Adelic/Main.lean:83–91` supplies an adelic model. The rate is not itself the entire log volume.

## 2. Equation (A) with its types restored

### 2.1 Which pairing is actually proved?

Fix `{F : Type} [Field F] [NumberField F] {X : FiltrationCone F}`, `{κ : Type} [Fintype κ]`, `a b c : κ → DigitProfile` and `V : SampleSpace → κ → 𝓞 F` (`Lift/FullNorm/Rules.lean:62–65`). Write \(\tau_a=X.\mathrm{limitDigitFiltration}\ a\ V\), \(\zeta_a=X.\mathrm{digitPoint}\ a\ V\). They live in different spaces.

| Source | Exact role in the equality |
|---|---|
| `Lib/CatZero/Basic.lean:80–91,113–128,339` | `⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2`. Only nonnegative scaling is assumed. `⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫` may be strict. Cauchy–Schwarz already exists. |
| `Lib/Analysis/Integral/Profile.lean:28,45,57` | `Real.mulHaar : Measure ℝ := volume.map exp`, supported on positive reals. On \((a,b]\), \(0<a\le b\), mass is \(\log(b/a)\). |
| `ModP/DigitProfile/Basic.lean:51–61,175–179` | Bounded measurable nonnegative profiles are antitone in digit index. `Interlaced A C` means `C ≤ A` and `∀ i μ, A (i + 1) μ ≤ C i μ`. |
| `ModP/DigitProfile/Integral.lean:35,39,161–167,186–194` | `def logInner (a b : DigitProfile) : ℝ := ∫ μ, ∑' i, (a i μ * b i μ : ℝ) ∂Real.mulHaar` and `def profileInner (a b : κ → DigitProfile) : ℝ := ∑ k, logInner (a k) (b k)`. Compact support gives finite sums and integrable products. |
| `Lift/DigitPoint/DigitFiltration.lean:228–247,389–423` | If `DependsOnFinite V` fails, \(\tau_a=0\) by definition. Otherwise a pattern representation feeds a projected family into an ultralimit. With compact support, \(\|\tau_a\|^2\le I(a,a)\), where \(I=\mathrm{profileInner}\). |
| `Lift/DigitPoint/Basic.lean:69–73,181–191` | `A.nearestLift (A.limitDigitFiltration a V)` defines a centered point with \(\|\zeta_a\|^2\le\|\tau_a\|^2\). Equality needs proof. |

`Lift/DigitPoint/DigitFiltration.lean:328–334` says exactly

```lean
structure HasFullNorm (ε : ℝ≥0 := 0) : Prop where
  isCompactlySupported : IsCompactlySupported a
  dependsOnFinite : DependsOnFinite V
  le_norm_sq_add : profileInner a a ≤ ‖A.limitDigitFiltration a V‖ ^ 2 + ε ^ 2
```

The default error is **zero**. The loss bound is \(0\le I(a,a)-\|\tau_a\|^2\le\epsilon^2\). With zero loss the exchange with noise has vanishing error (same file, 747–762). For coordinate restrictions, the two exchanged filtrations and zero preserve the limiting pairing. The finite-stage Gram identity at 394–396 then gives `inner_limitDigitFiltration_comp` at 772–790, its identity-coordinate case at 793–795, and inheritance `h.of_le` at 804. This is substantially stronger than a comparison of lengths. `Lift/FullNorm/Main.lean:476–479` proves `HasFullNorm.reduce_digitPoint (h : A.HasFullNorm a V) : A.reduce (ζ a V) = τ a V`. The entire last step is `Lift/FullNorm/Rules.lean:71–74`

```lean
theorem inner_digitPoint_of_le (h : HasFullNorm X a V) {c} (le : b ≤ a) (le' : c ≤ a) :
    ⟪X.digitPoint b V, X.digitPoint c V⟫ = profileInner b c := by
  rw [← X.isConeEmbedding_reduce.map_inner, (h.of_le le).reduce_digitPoint,
    (h.of_le le').reduce_digitPoint, h.inner_limitDigitFiltration le le']
```

First move the pairing through the cone embedding, then lift each smaller profile using the **same** full-norm hypothesis, then evaluate the limiting pairing. No ordering between \(b,c\) is required. No uniform \(Y\) is required here.

In contrast, `Lift/DigitPoint/Basic.lean:279–289` proves a different identity

```lean
theorem HasFullNorm.inner_digitPoint_info (h : A.HasFullNorm a V) {γ : Type} {Y : SampleSpace → γ}
    (hY : Uniform Y) (factors : V.FactorsThrough Y) :
    ⟪A.digitPoint a V, info _ Y⟫ = profileMass a
```

Opposite information gives the upper bound and translation absorption gives the lower. To identify \(\zeta_a\) itself with information of a residue vector use the additional period, uniformity and factorization hypotheses of `Lift/FullNorm/Rules.lean:95–103`. Smaller quantile stacks need not be period sums. S6B lines 51–68 correctly distinguish the ambient structures but overlook the exact two-profile theorem.

**Entropy correction to S4 lines 289–309.** `ModP/Family/Entropy.lean:290` gives `‖info X Z‖ ^ 2 = entropy Z` for `DependsOnFinite Z`. For the uniform determining variable above the actual inequality is
\[
 \mathrm{profileMass}(a)^2\le I(a,a)H(Y).
\]
This follows by cone Cauchy–Schwarz and `h.norm_sq_eq`. For binary \(a\) it implies \(I(a,a)\le H(Y)\). Arbitrary full-norm weights scale by \(c>0\) (`Lift/DigitPoint/DigitFiltration.lean:808–812`), multiplying \(I\) by \(c^2\) at fixed \(V\). A nonzero full window scaled sufficiently high disproves S4's unqualified entropy bound. Even the half-scaled window with uniform least representatives has full norm and strictly smaller squared norm than their entropy.

### 2.2 Explicit simultaneous construction and evaluation

For `p : ℕ` with `[NeZero p]`, `m : ℕ`, `β : ℝ` with \(0<\beta\), use `Vojta/AuxiliaryPolynomial/Gibbs.lean:69–83,95–115,144,161–166`. In arithmetic applications \(p\) is prime. For \(i=1,\dots,m\), let \(\alpha_i\in\mathbb N\) have independent geometric laws with ratios \(e^{-\beta i p^i}\). Set
\[
 S=\sum_i i p^i\alpha_i,\quad U=\sum_i p^i\alpha_i,\quad
 E(z)=(\mathrm{JetCount.meanDeficit}\ p\ m\ \beta\ z).\mathrm{toReal}
      =\mathbb E[(z-U)_+].
\]
The definition is `gibbsMean p m β fun n ↦ (c - n : ℕ)` in `ℝ≥0∞`. Natural subtraction truncates, and `meanDeficit_le_self` justifies conversion. For \(m>0\) the sample set `Fin m → ℕ` is countably infinite, correcting S6B lines 80–93. Only the capped pushforward below has finite support.

Fix any prime \(q\) and \(W\in\mathbb N\). Use `κ := Unit` and \(a(*)=\mathrm{window}(W,1,q)\). `ModP/DigitProfile/Window.lean:298–299` with \(w=1\) gives `IsPeriodSum q W (window W 1 q)`. Choose uniform `E₀ : SampleSpace → Unit → ZMod (q ^ W)` by `Lib/Probability/Independent.lean:209–214` applied to a constant. Put \(V(o,k)=\mathrm{val}(E_0(o,k))\) cast to \(\mathcal O_F\). `FiltrationCone.IsPeriodSum.hasFullNorm_val` (`Lift/FullNorm/Rules.lean:412–420`) gives `X.HasFullNorm a V` directly. Appendix A checks this construction for **any** \(X\) and every pair of ordered counts simultaneously. S6's lattice route (`Lib/Probability/LatticeBox.lean:287–291`, `Lift/FullNorm/Rules.lean:394–400`) also works with splitting data.

Here is a finite-step proof avoiding any interchange of infinite signed sums. Define \(P_{-1}=0,\ P_j=\Pr(\min(U,W)\le j)\) for \(0\le j\le W\). Thus \(P_W=1\). Partition \((1,q]\) into \(J_j=(q^{P_{j-1}},q^{P_j}]\), allowing empty cells. Define \(f_z=(z-j)_+\) on \(J_j\) and zero elsewhere, \(0\le z\le W\) integral. This is S6's quantile up to an irrelevant endpoint (S6 lines 107–112). Each \(f_z:\mathbb R\to\mathbb N\) is measurable. Write \(b_z=\mathrm{ofCount}(f_z,h_z)\) and \(\bar b_z=(\_\mapsto b_z)\).

1. `ModP/DigitProfile/Window.lean:54–57,65–67,191–193` gives \(b_z(i,\mu)=1_{i<f_z(\mu)}\), hence \(\bar b_z\le a\) everywhere. For \(z<W,\ f_z\le f_{z+1}\le f_z+1\), giving `Interlaced b_(z+1) b_z` in that order.
2. Apply `h.inner_digitPoint_of_le` twice-dominated as above. The singleton sum reduces \(I(\bar b_s,\bar b_z)\) to `logInner b_s b_z`. The bars matter for typing.
3. Pointwise \(b_s b_z=b_{\min(s,z)}\), and `ModP/DigitProfile/Integral.lean:103` sums the digits to \(f_{\min(s,z)}\). The product uses **one common partition**. Independent rearrangements preserving each marginal can change the overlap.
4. \(\mathrm{mulHaar}(J_j)=(P_j-P_{j-1})\log q\). For \(k=\min(s,z)\le W\), \((k-\min(U,W))_+=(k-U)_+\) exactly. Consequently
   \[
   \boxed{\langle\zeta_{\bar b_s}(V),\zeta_{\bar b_z}(V)\rangle
    =\mathrm{logInner}(b_s,b_z)
    =(\log q)\sum_{j=0}^W(k-j)_+(P_j-P_{j-1})
    =(\log q)E(\min(s,z)).}\tag{A}
   \]
   At \(q=2\) this is S6 lines 114–122. The base \(q\) can differ from \(p\). For \(W=0\) all entries vanish.

**Verdict.** Exact under those quantifiers. The Lean core of S6 checks the left equality and integral for ordered counts. The step distribution and finite evaluation above are deductions. S6B's objection rules out an invertible identification of the measures, while a many-to-one pushforward realizes the whole matrix. Neither `Zeta/CastelnuovoSeveri.lean:111–133` (a cone chosen at 122 and two window bounds) nor `WittVanishing/DigitHeight/Scales.lean:82–83` (another model choice) imports this quantile argument as an intermediate theorem.

### 2.3 Standalone deduction | Determinant and inverse of the prime-power Gram matrix

The common mechanism is nesting. For fixed \(U\), \((z-U)_+=\sum_{j=0}^{z-1}1_{U\le j}\). Thus \(\Delta E(j)=\Pr(U\le j)\). The lifted profiles are indicators of nested subsets of digit index times Haar space. Inner product measures their intersection. This gives the Brownian kernel **at the clock** \(t_z=(\log q)E(z)\), since \(t_{\min(s,z)}=\min(t_s,t_z)\). Nothing asserts Gaussian randomness of the lifts. The same construction works for any law on \(\mathbb N\), including laws with gaps.

**Theorem.** Fix the single prime-power vector above. For any chain \(0=f_0\le f_1\le\cdots\le f_n\le W1_{(1,q]}\) of measurable natural counts, let \(Z_i=\zeta_{\overline{\mathrm{ofCount}(f_i)}}(V)\), \(t_i=\int f_i\,d\mathrm{mulHaar}\), \(\delta_i=t_i-t_{i-1}\). For \(1\le i,j\le n\) let \(G_{ij}=\langle Z_i,Z_j\rangle\). Then
\[
 d(Z_i,Z_j)^2=|t_i-t_j|,\quad
 \det G=\prod_{i=1}^n\delta_i,\quad
 v^\top G^{-1}v=\sum_{i=1}^n\frac{(v_i-v_{i-1})^2}{\delta_i}
 \quad(v_0=0,\ \delta_i>0).
\]
For (A) on \(1,\dots,W\), this gives
\[
 \det G=(\log q)^W\prod_{j=0}^{W-1}\Pr(U\le j)
 \ \ge\ \left[(\log q)\prod_{i=1}^m(1-e^{-\beta i p^i})\right]^W>0.
\]
For \(W\ge1\) the lower bound is attained if there is no mass at \(1,\dots,W-1\), in particular \(W\le p\). Consecutive squared distances recover the CDF through \(W-1\), and differences recover the masses with the last bin censored.

**Proof and kill gate.** Appendix A gives \(G_{ij}=t_{\min(i,j)}\). Apply cone polarization. Factor \(G=L\operatorname{diag}(\delta)L^\top\), \(L_{ij}=1_{j\le i}\). Its inverse factor \(L^{-1}\) takes first differences. This proves the identities and positive definiteness iff every added region has positive measure. The Gibbs atom at zero is the displayed product by `Lib/Analysis/Integral/Tonelli.lean:79–83`. A repeated layer of zero measure kills invertibility even for distinct pointwise counts. Dropping common full norm can kill the whole matrix, e.g. constant \(V\) (`Lift/DigitPoint/DigitFiltration.lean:237,325–326`). Using weights \(b=1/2,c=1/2\) on a common cell gives product \(1/4\), so the nesting rule for arbitrary real weights fails.

The inverse form is the minimum energy \(\int_0^{t_n}|h'|^2\) of an absolutely continuous interpolant \(h(t_i)=v_i,\ h(0)=0\), by Cauchy–Schwarz on each interval with equality for linear interpolation. In the continuous model the reproducer is \(h_s(t)=\min(s,t)\), since \(\int h'h_s'=h(s)\). Only the left endpoint is pinned. With both endpoints zero on \([0,T]\) the reproducer is \(\min(s,t)-st/T\). The Hilbert realization and signed differences are external to the ambient cone. The source already proves pairings and conditional cone addition (`Lift/FullNorm/Rules.lean:202–211`). I found no declaration in `src/New` extracting this determinant, inverse and CDF recovery. The extra arithmetic content is their realization with one common uniform residue vector.


## Rescued Tail from lpi151_astra.log

**Provenance note (rescue audit, 2026-12-19).** The JSONL log shows the report was written in two heredoc chunks (section 1, then section 2) and the session ended mid-investigation: no section 3 or section 4 prose was ever written to this file, and the only Astra-authored messages in the log are four short commentary notes. The fragments below are the Seam 3 / Seam 4 material that exists in `lpi151_astra.log` but is missing from the report above. They are rescued notes, not a completed Seam 3/Seam 4 writeup.

### Seam 3 fragments (Crossing vs Noncrossing; `F -> -log F` vs SSA)
- Commentary (log item_55): "Lean checked a stronger version of S6's stack lemma... I also found an explicit submodularity theorem for intersecting GHZ supports, which changes the SSA verdict."
- Report main findings (already in section 0 above): "A genuine strong-subadditivity inequality is already in the Gaussian construction."
- The log's final activity shows Seam 3 source inspection still in progress at session end (`Seed/Tensor/Functional.lean:52-66`, `Lib/AsymptoticSpectrum/Tensor/Image.lean:210-222`, `Model/Gaussian/Layout/GHZRate.lean` declarations, `Vojta/AuxiliaryPolynomial/Poles.lean:75-86`). **No Crossing-vs-Noncrossing or `-log F`-vs-SSA verdict was delivered**; the SSA-related text visible in the log (`map_add_eq_mul'` multiplicativity vs entropy subadditivity, RT/HaPPY/MMI obstruction) is quoted from `S2_SEED_METATHEOREM_FABLE.md`, not Astra's own deduction.

### Seam 4 fragments (72 audit; conditional 70 Lean check; `log_2 m = D/512 + O(1)` wall)
- Commentary (log item_78): "The 72 arithmetic passes. I also checked a conditional 70 bound in Lean by keeping the smaller chart error available over ℚ. The remaining hypothesis is the strict Gibbs count for every prime above 1800."
- Lean-checked conditional 70 bound (`/tmp/lpi151/chart.lean`, namespace `Abc.LPI151`, compiled in `abc_lean_pr_stage`; final `#print axioms at70` output: `[propext, Classical.choice, Quot.sound]` — no `sorryAx`):
  ```lean
  theorem at70 (count : ∀ (p : ℕ) [Fact p.Prime], 1800 < p → Few p)
      (x : ℚ) (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
      absLogHeight₁ x ≤ 2 * logRadical x + (2 : ℝ) ^ (2 ^ 70 : ℕ)
  ```
  with helper `theorem budget {r n : ℕ} ... : (params r hr).threshold ℚ ≤ (2 : ℝ) ^ (2 ^ n : ℕ)` and the `tighter`/`forms` chain; required a associativity fix in `budget` and `set_option exponentiation.threshold 300`. The bound is **conditional** on `Few p` (the strict Gibbs count) for every prime `> 1800`.
- Strengthened stack lemma `window_gram` (one uniform residue vector `E : SampleSpace → Unit → ZMod (q ^ W)` serving every ordered pair of bounded measurable counts in the window) compiles clean: `#print axioms window_gram` = `[propext, Classical.choice, Quot.sound]`.
- Arithmetic parameter scan over `(r, j, D, n) ∈ {(6400,2730,5632,20), (1800,2730,5632,20), (20480,2532,5120,21)}` confirms the 72-step inequality `j + 96D/r = 2814.48 < D/2 = 2816` for the `m=128, D=5632, r=6400` configuration, with 70 and 74 variants also scanned.
- The `log_2 m = D/512 + O(1)` wall is quoted from S6 §2.2 (lines 131-135): for bounded `j`, `H_m ≤ 1 + log m` forces `log_2 m ≥ D/512 - O(1)`, and `8Bτ < w - z < jA` forces the reverse up to `O(1)` — "a bottleneck for **this sufficient count with this scale**", not a bound on all possible jet constructions.
