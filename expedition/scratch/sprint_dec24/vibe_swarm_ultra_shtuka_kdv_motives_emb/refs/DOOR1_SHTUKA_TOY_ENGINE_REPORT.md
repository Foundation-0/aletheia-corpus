# Door 1 · Exact finite tests for sites, saturation and shtuka legs

**Result.** The finite tests pass in all three Python modes. Lean 4.24.0 and 4.36.0 checked the same pure `Init` file. The strongest positive result is a general finite two-stage mean-rigidity theorem plus a separate cap-saturation theorem. The strongest obstruction is that a single fixed finite model cannot satisfy the requested source interfaces. A monotonicity-only counterexample to the source squeeze is also impossible.

| Question | What this run establishes |
|---|---|
| Can a fixed finite-dimensional rank model be a full `World`? | Packing forces every rank $1/n$. A fixed grid fails at $n=N+1$ for denominator $N$. |
| What makes the volume modular? | The sharp total, additive upper bounds and the complement inequality force equality on every subset. The two extreme choices control averages of coordinates. |
| Is there a literal modification at finitely many legs? | Yes. A rank-two jet filtration over $\mathbb Q$ has three nonzero relative positions, with degree changes $(1,0,-1)$. The source definition belongs to a separate module. |
| Does the finite positivity test have content? | 1,026 valid slacks, of which 456 are positive. Keeping the same observer and cap gives $-27,-99,-9$ on three damaged graphs. |
| Does moving a leg always remove the obstruction? | One ordered collision kills the test class at all three general points. A regular chain with zero final section survives at each of them. |

[Oracle](verify_shtuka_legs_toy_engine.py) · [Lean proofs](ShtukaLegsToy.lean) · [Verbatim source appendix](SOURCE_EXTRACTS.md) · [Replay](replay.sh) · [Lean audit](check_lean.sh) · [Output](evidence/normal.txt)

## 1. Provenance and scope of the extraction

All `Challenge.lean` numbers below refer to [the 37,779-line MIT snapshot](../../raw/mit_gln_challenge.lean), SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. Its statement placeholders are preserved in the appendix. No challenge theorem was imported to prove a toy result. I used [NEON §2.1](../../NEON_ROUND1B_GLN_WHYPEEL_REPORT.md) as a guide to the modules and [OPUS56 §§7–9](../../OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md) for the distinction between custom existence statements and their possible interpretations.

[The appendix](SOURCE_EXTRACTS.md) contains 54 verbatim ranges from 16 files, with original line numbers and per-file digests. [The extraction script](extract_sources.py) checks the challenge digest and Git blob identifiers using the local `astra_round2_oracle` inventories. Module links use the [recorded repository revision](../../raw/gh_constantterm_gln_branches.json) `9924a353b78b2920c20fdf585ae0e302d6206451`. Source reconstruction uses those workspace inputs. Both the Python test suite and the Lean proof file run independently of them.

### 1.1 The sited object and the packing obstruction

`Lin` at L10215–10228 has an additive carrier and a predicate on additive subgroups of finite powers closed under top, intersection, map and comap. L10285–10298 defines the left and right restrictions. The actual tensor is

```lean
def tens (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι × κ) := X.left κ ⊓ Y.right ι
```

`RankLattice` and its metric are at L10329–10358. The rank, exactness and completion fields are at L10387–10423. For the definition of support and the disjoint-rank law see L10565–10588. The support test in `On` is

```lean
def On [Sited L] (S : Set Site) : Class L where
  Mem X := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → perm g X = X
```

`Site` is $\mathbb R$. A countable set of sites must suffice to determine each object under site permutations. `Degrees` at L10603–10621 includes density, closed height sublevels, continuity, product and diagonal identities, translation of volumes and an exactness inequality for integral maps. L10633 defines `deg` by subtracting `ht` from `vol`. The terminal fields at L10644–10663 are

```lean
structure IsPacking (Φ : L.Sub (ι ⊕ Unit)) : Prop where
  source : ∃ Q : L.Sub Unit, Φ.map .fst = Q.pow ι
  target : Φ.map .snd = ⊤
  functional : Φ ⊓ ker .fst = ⊥
  injective : Φ ⊓ ker .snd = ⊥

class Invariant (L : Lin) [Sited L] [Degrees L] : Prop where
  bdl_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → Bdl (perm g X)
  ht_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → ht (perm g X) = ht X
  vol_perm {ι : Type} [Finite ι] (g D) (X : L.Sub ι) : vol D (perm g X) = vol D X

class World (L : Lin) extends Tensor L, Complete L, Degrees L, Invariant L where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b, SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)
```

**Proof of impossibility.** Fix $n>0$ and take $\iota=\mathrm{Fin}\,n$. Both projections of $\Phi$ have zero kernel on $\Phi$. Rank exactness makes their images equiranked. The first is $Q^n$, the second is top of rank 1. Iterating the product formula at L10402, or projecting one coordinate at a time, gives $n\,\mathrm{rk}(Q)=1$. Hence every $1/n$ must occur in the same unit lattice. A finite lattice has only finitely many rank values. A fixed normalized vector-space dimension $N$ would require $n k=N$ at $n=N+1$, which is impossible. Even for a finite additive carrier the two bijections give $|Q|^n=|M|$ for every $n$ and the trivial carrier violates rank normalization. The Lean theorem `no_uniform_grid` proves the arithmetic obstruction.

Three other obstructions are independent of that calculation.

* `Theta` L11768–11775 requires a uniformly continuous **nonconstant** $A:\mathbb R\to L.\mathrm{Sub}(\mathrm{Unit})$. A fixed finite rank grid makes the rank metric discrete. Connectedness forces $A$ to be constant. `Above` and `Cover` at L11779–11787 add the translation, faithfulness and fixed-field conditions.
* `ShtukaTheory.Index` L27732–27737 requires `𝒰 : Ultrafilter carrier` and `tendsto : Tendsto U 𝒰 atTop`. A finite domain bounds $U$. A principal ultrafilter on any domain fails for the same reason at its point. The source `Fibre` cannot literally use a finite index. `System.events` L27890–27893 also demands every Gaussian event probability as a rank. A single nontrivial equality chart on two points gives positive variance $\log 2$ and continuously varying half-line probabilities.
* `Cube.HasVolumes` quantifies over ultrafilters and scale functions. `RiemannRoch/Main.lean` L93 uses `HasLimits.out (hyperfilter ℕ)` with rescaling, and `ForMathlib/CatZeroCone/Ultralimit.lean` L13–15,231 constructs a cone from bounded families. A rational inner-product calculation supplies exact identities but gives neither real metric completeness nor those limiting constructions.

These arguments rule out the proposed simultaneous finite realization. Other infinite constructions of `World` remain possible in principle.

### 1.2 Cover points, fibres and three distinct uses of legs

**Cover points.** `Maass.Legs` is a namespace. Its two blocks are L13673–13692 and L14047–14061. The intervening material includes idèles and probes. L12270–12277 supplies the `PPoint` fields. L13678–13685 gives

```lean
abbrev CoverPoint (N : Cover Θ Z) (Ω : Lin) [Tensor Ω] := GaussianFoundations.PPoint Neutral N.field.toClass Ω

namespace CoverPoint

variable (x : CoverPoint N Ω)

def periods : Subgroup Z where
  carrier := {u | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → x (N.act u X) = x X}
```

The other block constructs `primesAbove` from an ideal-membership criterion. In `LanglandsGroupTheory`, L13709–13711 also requires the logarithmic length and a period witness. L14087–14109 encodes coset cycles indexed by primes above $p$, the prime classes and a unitary representation. The deck transformation in this study models finite orbits only. In other files, [`Grand.Sht.leg₁` and `leg₂`](sources/GaussianModel/AllRanks/ShtukaField/Legs.lean) L13–29 are partial field embeddings with constant and Frobenius-translated values.

**Arithmetic fibres.** The [full source appendix](SOURCE_EXTRACTS.md) includes `Spaces.Exact` L27874–27875, `System.Hom` L27906–27914, `Formula` L27922–27930, `Preworld` and `HeightedPlaceSystem` L27960–28044. The exact `Fibre` fields at L28088–28098 are

```lean
structure Fibre (I : Index) (S : I → System) where
  base (i : I) : (S i).Exact
  R : ℝ → I → System
  red (c : ℝ) (i : I) : (S i).Hom (R c i)
  antitone (i : I) {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : (S i).L Ω) :
    AntitoneOn (fun c => GaussianFoundations.rk ((red c i).sub X ⊓ (red c i).sub Y)) (.Ioi 0)
  exact {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
      (p : Formula (∀ i, (S i).L (Ω i))) (q : Formula (∀ i, (S i).L (Ω' i))) : ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰,
    let X := p.eval fun X => (red c i).sub (X i)
    let Y := q.eval fun Y => (red c i).sub (Y i)
    |GaussianFoundations.rk ((R c i).inl (Ω' i) X ⊓ (R c i).inr (Ω i) Y) - GaussianFoundations.rk X * GaussianFoundations.rk Y| ≤ ε
```

L28100–28108 gives the identity reduction. `Same`, `pairing` and the shear-based `Mor` are at L28118–28125. The pairing is the iterated limit of reduced flag pairings divided by `I.U i`. `State`, `Box`, `Bdd`, `Vec` and `IsLattice` follow at L28127–28157. The place reduction at L28169–28172 is

```lean
def fibre (ω : I → W.Place) (Δ : I → ℝ) : W.Fibre I where
  base _ := W.exact
  R c i := W.R (ω i) (c * Δ i)
  red c i := W.red (ω i) (c * Δ i)
```

L28272–28283 constructs `GalRep.shtuka` by marking, spreading, tensoring and moving flags. L28304–28312 supplies the good-place constraints. The seven fields of `Statement.ShtukaOf` at L28665–28682 are `low`, `scale`, `value`, `frobenius`, `short`, `unique` and `algebra`. Frobenius uses both directions of bounded conjugation between scales $s_i$ and $p_i^{j_i}s_i$. The complete target is L37222–37223 and L37755.

**Dilation at legs.** The literal jet modification is in [`Results/Clauses/Shtukas/Defs.lean`](sources/Results/Clauses/Shtukas/Defs.lean) L221–230. It is absent from the MIT challenge text. The unrelated `IsModification` at challenge L26139 concerns a map of schemes. Here is the separate condition in full.

```lean
structure ShtukaCondition {K : Type*} [Field K] [CharZero K] {n m : ℕ} (𝒯 : Subgroup PositiveReals)
    (T : PositiveReals → JetFiltration K n) (a : Fin m → PositiveReals) (l : Fin m → Multiset ℤ) : Prop where
  dense : Dense (𝒯 : Set PositiveReals)
  compact : ∃ x y : PositiveReals, ∀ μ, μ ∉ Set.Icc x y → T μ = 0
  left_const : ∀ μ, ∃ ν, ν < μ ∧ ∀ ξ ∈ Set.Ioc ν μ, T ξ = T μ
  strictMono : StrictMono a
  type_ne : ∀ i, l i ≠ Multiset.replicate n 0
  modification : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ 𝒯, 1 < t.1 → t.1 < 1 + ε →
    (∀ μ, (∀ i, μ ∉ Set.Ioc (a i) (t * a i)) → T (μ / t) = T μ) ∧
      ∀ i, ∀ μ ∈ Set.Ioc (a i) (t * a i), (T (μ / t)).pos (T μ) = l i
```

This distinction matters. A further [Witt lattice construction, `Linear.move` L90–99](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/ArthurParameters/AmbientVariety/LinearShtukas/LatticeModification.lean#L90-L99) composes a cut on one side and its Frobenius image on the other. None of these names identifies jet filtrations with arithmetic fibres. The map from jet degrees to graph shifts below is an explicit modeling choice.

## 2. What the finite sites realize

For two independent nonconstant binary events with uniform marginals, four atoms are minimal. Independence gives positive mass $1/4$ to every joint outcome. The Lean model uses these four atoms. Python uses three active bits to exercise associativity. The finite lattice is the Boolean lattice of coordinate subspaces in $\mathbb Q^{\Omega\times I}$, with $\Omega=\{0,1\}^3$. A column $X_i$ is a subset of $\Omega$. Union and intersection yield a modular valuation by inclusion-exclusion. The definitions are

$$
r(X)=\frac{\sum_i |X_i|}{8},\qquad d_D(X)=\frac{\sum_i D_i|X_i|}{8},\qquad
(X\otimes Y)_{ij}=X_i\cap Y_j.
$$

The finite support test requires dependence only on the chosen coordinates. For comparison with the source stabilizer test, extend events by ignoring two additional bits. Put one unused bit on each side of every cut. Swapping an excluded active bit with an unused bit on its side detects any forbidden dependence. The oracle checks both stabilizers for every active event and every cut. Omitting the spare sites in a literal two-site permutation model makes both singleton stabilizers trivial, so even the same half-event would pass both tests. That breaks rank multiplication.

For complementary supports, counting independent strings gives $r(X\otimes Y)=r(X)r(Y)$ and
$d_{D_i+E_j}(X\otimes Y)=r(Y)d_D(X)+r(X)d_E(Y)$. Above $X'\otimes Y\vee X\otimes Y'$ the new coordinates come from the two differences. Their weights are bounded by the sum of the two maximal new weights. This proves the slope inequality in this fragment. Python checks 65,536 valuations, 1,408 supported pairs, 470 nonempty tested quotient slopes and 64 three-factor associators. The coordinate lattice need not be closed under arbitrary linear images. For instance, the diagonal in a two-coordinate space is generally absent.

**Ring comparison.** For $R=\mathbb Q\times\mathbb Q$, $e_0R\otimes_R e_1R=0$ since $e_0\otimes e_1=e_0\otimes e_0e_1$. Exact elimination of the balancing relations gives quotient dimension zero, versus one for two copies of $e_0R$. Placing the alternatives on independent sites gives intersection mass $1/4$. Reusing the same half-event gives $1/2$. This demonstrates a specific failure of balancing over the shared ring to give the independent product. Ordinary external tensor products over a field work.

**Reduction fragment.** On three labels use normalized subset rank and permutations as reductions for three indices and three positive scales. Meet rank is constant, hence antitone. Every lattice formula evaluates to one of the enumerated subsets. All 576 pairs of reduced events have zero product error under the two independent lifts to a Cartesian product. The dot product of the two test flags divided by three is 1 and is invariant under simultaneous rotation. This checks a common-coordinate pairing without taking limits. The source requirements on Gaussian charts, naturality for all finite sets, tame states and bounded maps remain outside this fragment.

## 3. Extreme choices and the complement squeeze

`Cube.hasVolumes` is absent from the MIT snapshot. Its proof is in [`GaussianModel/Foundations/Cube/Volumes/Main.lean` L107–153](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Cube/Volumes/Main.lean#L107-L153). The [appendix](SOURCE_EXTRACTS.md) includes all of `Volumes` and `HasVolumes` from `Defs.lean` L35–56, the two calls and the wrapper. `SwapDisplacement.lean` L86 defines

```lean
def δ (w : MatFun (Lam A s)) (Z : Finset s) : ℝ := ∫ a in Ioi 0, w (mergeRow A Z a)
```

**Selection.** The source first restricts to the compact set with $\delta(U)\ge D|U|$, where $D$ is a supremum of ratios. `exists_long` L173–175 uses $|U|=4^\ell$. `ConvexDuality.lean` L145–148 states

```lean
theorem exists_extreme {E I : Type*} [TopologicalSpace E] [T2Space E] (P : Type*) [Fintype P]
    {V : Set E} (hV : IsCompact V) (hne : V.Nonempty) (f : I → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ x ∈ V, ∀ y : P → E, (∀ p, y p ∈ V) → (∀ i, Fintype.card P * f i x ≤ ∑ p, f i (y p)) →
      ∀ p i, f i (y p) = f i x := by
```

At `Main.lean` L114–120, the first choice controls all full matrices with short entries. The second fixes those coordinates, then uses all full matrices. The mean comparison extends to the initial pool using the bound on the total and the short merge rows. This is stronger than selecting a maximizer of a single scalar. The two choices feed `exists_volAt`, including short agreement and a limiting statement at the places.

In the finite version, maximize a first coordinate, restrict to its maximizers and recurse. If an average dominates the chosen coordinates, every summand must equal the first maximum. Induction on the remaining coordinates gives equality throughout. Run this argument on the short list, then the full list in the frozen fibre. Domination on the full list implies domination on the short sublist. In Lean `exists_extreme` and `two_stage` prove this for any nonempty finite list of candidates and any finite family of summands, with common denominators cleared. No convex closure is assumed.

**Saturation.** `δ_le` and `δ_symmDiff` at `SwapDisplacement.lean` L158–165 bound $\delta(Z)$ by $D|Z|$ and $\delta(A\triangle B)$ by $\delta(A)+\delta(B)$. The final lines of `exists_volumes`, L137–140, are

```lean
  · have := δ_symmDiff hx Z Zᶜ
    rw [symmDiff_compl_self, Finset.top_eq_univ] at this
    rw [← Z.card_add_card_compl, Nat.cast_add] at long
    linarith [δ_le hU hN hx Z, δ_le hU hN hx Zᶜ]
```

For $C=U\setminus Z$ these hypotheses give
$$
D|U|\le \delta(U)\le\delta(Z)+\delta(C)\le D|Z|+D|C|=D|U|.
$$
Both cap deficits are nonnegative and sum to zero. Thus $\delta(Z)=D|Z|$ for every $Z$, which proves the full modular identity as well. **Every member of the sharp-total set already satisfies the squeeze.** A normalized submodular function supplies the complementary inequality by taking the meet to be empty. Monotonicity plays no role. The proof also works with any complementary additive cap.

**Finite input family.** For $n=3,4,5$, set $D=3/2$ and
$$
\delta_k(Z)=\tfrac34\big(|Z|+\min(k,|Z|)\big),\qquad 1\le k\le n.
$$
The marginal increments decrease from $3/2$ to $3/4$. For each subset split the value into two unit-interval integrals in proportions $j/4$ and $1-j/4$, $j=1,2,3$. These are the short coordinates. Add two full coordinates $b/3,1-b/3$ for $b=0,1,2$. Their tradeoff forces a genuine second choice. The oracle tests the domination implications against every multiset of two or three candidates from the entire pool. It checks every complement of every long candidate and all ordered pairs for the selected modular identity. The input family supplies the sharp examples explicitly. It does not construct volumes from a complexity measure.

| $n$ | Pool → long → short fibre → final | Families per stage | Dominating short / full | Top | Largest absolute complement gap |
|---|---|---:|---:|---:|---:|
| 3 | 27 → 9 → 3 → 1 | 4,032 | 16 / 2 | 9/2 | 0 |
| 4 | 36 → 9 → 3 → 1 | 9,102 | 16 / 2 | 6 | 0 |
| 5 | 45 → 9 → 3 → 1 | 17,250 | 16 / 2 | 15/2 | 0 |

Only $n=4$ meets the repository cardinality condition in this table. Sizes 3 and 5 test the finite lemma.

### Sharp negative controls

Write $G(Z)=\delta(Z)+\delta(Z^c)-\delta(U)$.

1. **Lose the sharp total.** A singleton candidate set containing $\delta_{n-1}$ is automatically extreme, monotone, normalized and submodular. Its singleton gap is $+3/4$.
2. **Lose the complementary lower bound.** Start at $D|Z|$ and lower the value at exactly $\{0\}$ by $\eta=1/7$. The result stays normalized, monotone, capped and sharp at the top. Its singleton gap is $-\eta$, directly violating submodularity and the symmetric-difference triangle. This works for arbitrarily small positive $\eta<1$.
3. **Lose monotonicity alone.** An example breaking the same squeeze cannot exist. Retaining normalized submodularity, the caps and the long total forces the modular function itself. In particular it is monotone for $D\ge0$.

For an independent test where both hypotheses matter, use chain increments $w_i=f(S_i)-f(S_{i-1})$ and project their subset sums into $[0,f(A)]$ set by set. For normalized monotone submodular $f$, diminishing returns bounds each subset sum by $f(A)$, and monotonicity makes the increments nonnegative. Projection is idle. This was checked on 714 input/order pairs. Without submodularity the lowered-singleton example ordered with 0 last has projected gap $-1/7$. Without monotonicity take $f(\varnothing)=0$, $f(A)=1$ on proper nonempty sets and $f(U)=1-1/7$. The decreasing increments prove submodularity. The final increment is $-1/7$, so clipping its singleton to zero produces gap $+1/7$. The signed greedy sum before projection is modular even here. This second experiment is specific to the projection.

## 4. Jet modifications and their graph intersections

### An exact finite-dimensional example of the dilation condition

The jet definitions are L12–18,49,60–67 and the band legs are L139–144 of [the jet module](sources/Results/Clauses/Shtukas/Defs.lean). Here are the relative positions.

```lean
def d (A B : JetFiltration K n) (i j : ℕ) : ℕ :=
  Module.finrank K (A.W i ⊓ B.W j : Submodule K (Forms K n))

def m (A B : JetFiltration K n) (i j : ℕ) : ℤ :=
  (d A B i j : ℤ) - d A B (i + 1) j - d A B i (j + 1) + d A B (i + 1) (j + 1)

def pos (A B : JetFiltration K n) : Multiset ℤ :=
  ∑ᶠ p : ℕ × ℕ, Multiset.replicate (m A B p.1 p.2).toNat ((p.2 : ℤ) - (p.1 : ℤ))
```

Take $K=\mathbb Q$, $n=2$, $D=(K^2)^\vee$, and $W^0=D$, $W^{j\ge2}=0$. Define $W^1(\mu)$ by

| Range | $W^1$ | Type on crossing the lower endpoint from left to right | Sum |
|---|---|---|---:|
| $0<\mu\le1$ | $0$ | — | — |
| $1<\mu\le2$ | $\langle(1,0)\rangle$ | $(0,1)$ | 1 |
| $2<\mu\le4$ | $\langle(1,1)\rangle$ | $(-1,1)$ | 0 |
| $4<\mu$ | $0$ | $(-1,0)$ | −1 |

For the dense subgroup take all positive reals, and take $\varepsilon=1$. The function is trivial off $[1,4]$, constant from the left, and the legs are strictly ordered. If $1<t<2$, then $1<t<2<2t<4<4t$. Thus $\mu/t$ and $\mu$ straddle precisely the leg $a$ when $a<\mu\le ta$, and otherwise lie in the same band. The two lines have zero intersection, giving the middle type above. This proves the condition for **all** allowed real dilations by order alone. The oracle checks every singleton endpoint and one representative of each intervening open cell at $t=101/100,3/2,199/100$. It also detects the false closed-left convention and a collision at $t=5/2,\mu=9/4$.

For any two such finite filtrations $A,B$, the integer $m_{ij}$ is the dimension of $(A^i\cap B^j)/((A^{i+1}\cap B^j)+(A^i\cap B^{j+1}))$. Summing the differences telescopes. In particular
$$
\sum_{i,j} m_{ij}=n,\qquad
\sum_{i,j}(j-i)m_{ij}=c(B)-c(A),\qquad c(A)=\sum_{j\ge1}\dim A^j.
$$
Consequently the total degree change along a chain returning to zero vanishes. The oracle computes intersection dimensions by rational elimination on stacked row bases for 36 ordered pairs, including order-two jets. A zero **sum** can hide a nonzero **type**. The degree map to the graph deliberately loses this information.

### A finite cover with a sharp square-root term

The arithmetic target is [`Hecke/Defs.lean` L12–15](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Hecke/Defs.lean#L12-L15). It requires a localized, continuous, nonzero nonnegative compactly supported test for each character and tolerance, with an eventual upper bound. [`Hecke/WeilInequality.lean` L9–11,21,29–30](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Hecke/WeilInequality.lean#L9-L30) defines the slack and supplies the stronger all-$z$ bounds formulation.

```lean
def primeSum (z : Class K) : ℝ := ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)

def slack (z : Class K) : ℝ := Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2) - primeSum f z
```

The finite observer below counts intersections of correspondences on a set. It uses a directed graph cover, the graph option in the brief. It supplies no prime sums, idele characters, geometric intersection multiplicities on a surface or theorem about zeta zeros.

Let the base be an oriented triangle with nine distinct parallel labels on each step. Over every vertex put $k=3$ sheets indexed by $\mathbb Z/3$. Write $F(i)=i+1$ and $P_a$ for the permutation matrix supported on $(i,F^a i)$. The baseline offsets of the nine labels are $(0,1,2,0,1,2,0,0,0)$. A leg of integer weight $a$ adds $a$ to each offset. The lift of each label is bijective and commutes with $F$. The prescribed cyclic orbits have lengths 3 or 1. In the balanced example every label's three displacements from baseline sum to zero, so the cumulative relabeling returns to its initial sheet after one lap.

Write $J$ for the all-ones matrix and $E=J/3$. For $h$ steps with total shift $A$ the transfer and its graph intersection are
$$
B_a=2J+3P_a=9E+3(P_a-E),\qquad
M_h=9^h E+3^h(P_A-E),
$$
$$
I_h(z)=\sum_i M_h(i,F^z i)=9^h+3^h(3\,\mathbf{1}_{A=z\bmod 3}-1).
$$
These identities follow from $P_aE=EP_a=E$ and $E^2=E$. In particular $3^h$ is exactly the square root of the degree $9^h$. This spectral scale is a feature of the chosen label multiset. It is not a consequence of degree and balance for arbitrary covers.

The centered pairing $\langle M_h-9^h E,P_z-E\rangle$ equals $I_h(z)-9^h$. The squared norms are $2\cdot 9^h$ and 2. The Gram determinant yields the pointwise bound $I_h(z)\le9^h+2\cdot3^h$. The 342 pairing tests also check polarization, rational scaling and the squared midpoint identity
$$
4d^2(w,(x+y)/2)=2d^2(w,x)+2d^2(w,y)-d^2(x,y).
$$
This is the flat case of `CatZeroCone.dist_midpoint_sq_le` at `ForMathlib/CatZeroCone/Basic.lean` L21–26.

For any nonnegative test vector $f$ take $m=\sum f$, $C=3\max f-m$ **before** observing counts. The weighted slack has an exact formula.
$$
s_h(f,z)=9^h m+C\,3^h-\sum_u f(u)I_h(z+u)
=3^{h+1}(\max f-f(A-z))\ge0.
$$
The oracle uses all 19 zero-sum triples from $\{-2,-1,0,1,2\}^3$, $h=1,\ldots,6$, all three shifts and $f=(1,0,0),(1/2,1/3,0),(1,1,1)$. One-lap counts are independently recomputed by enumerating labelled paths. At $(1,0,-1)$ they are $(783,702,702)$.

### Faults with a fixed observer

Fix $z=0$, $h=3$, $f=(1,0,0)$ and the nominal cap $729+54=783$. The graph validator checks the integer leg marks for common local displacement and closure per label, multiplicity one per label, and equivariance under $F$. These are three distinct checks. Each fault changes one first-layer label and fails exactly one check.

| Input | Change on first step | Count | Slack |
|---|---|---:|---:|
| Valid | none | 783 | 0 |
| Balance | change one $P_2$ to $P_1$, with its mark | 810 | −27 |
| Degree | give one $P_1$ multiplicity two | 882 | −99 |
| Twist | replace one $P_2$ by $P_1$ applied after swapping sheets 0 and 1, preserving its image at 0 | 792 | −9 |

The calculation uses the same slack formula on the damaged transfers without any error penalty. The degree fault changes the actual degree, so its comparison is to the original specification. The balance fault also destroys the common local displacement. Changing all labels uniformly to the globally unbalanced triple $(1,0,0)$ gives slacks $(81,0,81)$. Thus global imbalance alone need not cause negativity. The failures refute extending this **fixed** bound indiscriminately to the faulty inputs. They do not violate Cauchy–Schwarz with recomputed norms.

## 5. Moving a Hecke leg

[Jihao Liu, liuxiv 2612.0205v2](https://jihaoliu.org/abs/2612.0205/) is used through the [local full text](../../../portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt). L9833–9845 and L10015–10024 describe three logically distinct steps. Lemma 10.10 restricts support to chains where the Higgs field stays regular. Lemma 10.11 uses a nowhere-vanishing Borel-annihilating section on that locus. Lemma 10.12, starting at L10104, supplies a nonzero diagonal endomorphism. Theorem 10.13 at L10428–10454 adds Hecke and irrational-Borel hypotheses. §11 treats a different isolated-modification case, and §12 uses the remaining orbit and cohomological degree constraints (L11156,13497,13884,13957–13971).

**Chosen finite obstruction.** Work over $\mathbb Q$ on a formal disc $u=t-x$, with Higgs matrix $\phi=t^3E_{12}$ in the chosen trivialization. A step replaces the lattice basis by a diagonal one with a factor of $u$ on the second vector ($+$) or first vector ($-$). After a prefix with exponent difference $b-a$, the upper-right entry is $u^{b-a}(x+u)^3$. Record every negative Laurent coefficient at every prefix as a list $p$. The chain is regular iff all entries of $p$ vanish. Record the final constant coefficient $s$ separately.

Let $R=\mathbb Q[h_1,h_2]/(h_1^2,h_2^2)$ and $c=(h_1+h_2)(-h_1-h_2)=-2h_1h_2$. In the degree-zero homology of the Koszul complex on $(p,s)$, test the class of $c$ by adjoining its vector to the span of the boundary vectors. The support test first uses $p$ alone. Any nonzero scalar among the coefficients is a unit, so the class survives precisely for regular chains with zero final section. The nonzero coefficient $-2$ is computed by multiplication in this ring. Replacing the product by $h_1^2$ kills the diagnostic even at the special point.

| Centre | Irregular | Regular, nonzero section | Regular, zero section | Surviving classes |
|---|---:|---:|---:|---:|
| 0 | 0 | 0 | 4 | 4 |
| Each of $1,2,-1$ | 2 | 1 | 1 | 1 |

Fix a $+$ at a nonzero $x_0$ and move the $-$ from 0 to $x_0$. Away from collision the other site's factors are units and the final section at $x_0$ vanishes. At collision the ordered chain $(+,-)$ has no pole and final value $x_0^3\ne0$. The class dies in 3/3 tests. The reversed order $(-,+)$ already has an intermediate pole even though its final lattice is the same. The chain $(+,+)$ is regular and retains a zero section. The example has a rational invariant flag. It lacks the irrational-Borel and eigensheaf hypotheses. Our Koszul quotient and multiplication in $R$ test the support and nonvanishing logic only. They cannot certify the specialization cofiber, the dual-group endomorphism, or the arguments of §§11–12.

## 6. Verification record

Working directory `shtuka_legs_door/door1_shtuka_engine/`. CPU only, Python 3.14.8, integers and `fractions.Fraction`, no numerical libraries. `replay.sh` parses the oracle AST to reject bare assertions, float and complex literals and direct uses of the corresponding types. It runs all three commands, compares bytes with `cmp` and checks SHA-256. The [manifest](evidence/R4.sha256) records three identical 1,818-byte files. To replay from this directory, use `./replay.sh`. The executed modes were

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_shtuka_legs_toy_engine.py
python3 -I -O -B verify_shtuka_legs_toy_engine.py
python3 -I -B -W error verify_shtuka_legs_toy_engine.py
```

**R4 3/3, all exit 0.** Full standard output follows.

```text
Door1 exact-Q finite witnesses
world events=256 valuations=65536 cuts=8 disjoint=1408 nonempty_slopes=470 associators=64 grid8_pack=[1, 2, 4, 8]
ring balanced_dim(0,1)=0 separate_rank=1/4 reused_rank=1/2
fibre reductions=9 formula_pairs=576 product_error=0 flag_pair=1
cube n=3 pool=27 long=9 short=3 full=1 means/stage=4032 dominating=16/2 top=9/2 complements=8 max_abs_gap=0 chains=18
controls n=3 no_long=+3/4 no_triangle=-1/7 projected_chain(no_submod,no_mono)=(-1/7,+1/7)
cube n=4 pool=36 long=9 short=3 full=1 means/stage=9102 dominating=16/2 top=6 complements=16 max_abs_gap=0 chains=96
controls n=4 no_long=+3/4 no_triangle=-1/7 projected_chain(no_submod,no_mono)=(-1/7,+1/7)
cube n=5 pool=45 long=9 short=3 full=1 means/stage=17250 dominating=16/2 top=15/2 complements=32 max_abs_gap=0 chains=600
controls n=5 no_long=+3/4 no_triangle=-1/7 projected_chain(no_submod,no_mono)=(-1/7,+1/7)
jets pairs=36 cells=39 types=((0, 1), (-1, 1), (-1, 0)) shifts=(1, 0, -1) sum=0 endpoint_and_overlap_faults=detected
cover sheets=3 degree=9 models=19 centered_pairs=342 slacks=1026 zero=570 positive=456 max=2187
one_lap legs=(1,0,-1) intersections=(783,702,702) cap=783 slacks=(0,81,81)
fault balance observed=810 cap=783 slack=-27
fault degree observed=882 cap=783 slack=-99
fault twist observed=792 cap=783 slack=-9
uniform_unbalanced legs=(1,0,0) slacks=(81,0,81)
move x0=0 irregular=0 regular_nonzero=0 regular_zero=4 survivors=4/4
move x0=1 irregular=2 regular_nonzero=1 regular_zero=1 survivors=1/4
move x0=2 irregular=2 regular_nonzero=1 regular_zero=1 survivors=1/4
move x0=-1 irregular=2 regular_nonzero=1 regular_zero=1 survivors=1/4
fixed + at x0, moving - from 0 to x0: separate=survives collision=killed (3/3)
diagonal=-2 (+,-) killed_on_regular (-,+) excluded_by_pole (+,+) survives
PASS finite models only
```

```text
af595d31d5463719cc3fa90c3f6637ae4f12a4df25ca6a9c41fdc8b32a5c0e82  evidence/normal.txt
af595d31d5463719cc3fa90c3f6637ae4f12a4df25ca6a9c41fdc8b32a5c0e82  evidence/optimized.txt
af595d31d5463719cc3fa90c3f6637ae4f12a4df25ca6a9c41fdc8b32a5c0e82  evidence/warnings.txt
```

**Lean status — `verified_lean`.** [4.24.0 receipt](evidence/lean-4.24.0.txt) and [4.36.0 receipt](evidence/lean-4.36.0.txt). The command `lean -DwarningAsError=true -j1 ShtukaLegsToy.lean` returned 0 on each compiler. `check_lean.sh` also prints dependencies for 18 public theorems, all contained in `{propext, Classical.choice, Quot.sound}`. No `sorry`, `sorryAx`, custom axioms, native decision procedure or Mathlib imports occur in the proofs. `#print axioms` audits logical dependencies within Lean. An independent external kernel replay was outside this run.

The installed toolchains initially lacked 4.24.0. For this check I temporarily unpacked only the runtime and `Init` files needed from the official [Lean 4.24.0 release](https://github.com/leanprover/lean4/releases/tag/v4.24.0), after verifying the Linux archive SHA-256 `b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec`. I used the existing 4.36.0 installation for the second check. Set `LEAN` to the desired compiler path for `./check_lean.sh`. No `lake build` or repository clone was run. The initial `nvidia-smi` showed 0% utilization and 2 MiB used. The direct compiler used one CPU worker.

| File | SHA-256 |
|---|---|
| `verify_shtuka_legs_toy_engine.py` | `816b33741eec9d1b88609c8109410ecb531d6083093510dfc28de9562b453bd8` |
| `ShtukaLegsToy.lean` | `23698e71c17403d6c0602f3c50e50af0c2d17e403375744df83632a7da00c139` |
| `SOURCE_EXTRACTS.md` | `a911395988cc92b3d3d948c69b61aa2152f5bc8b266797feed3367aef9cb7100` |

## 7. Standalone targets for Foundation-0/math0

The local `math0` checkout at `bb2f250` documents pure-`Init` packages and verification receipts. Its `packages/strassen-spectrum-dsi/lean-toolchain` pins Lean 4.36.0, which motivated the second compiler check. These are candidate contributions, with no upstream edits or submissions.

1. **Finite mean rigidity.** Extract `exists_extreme` and `two_stage` with their two helper lemmas. The statements quantify over arbitrary finite candidate lists and finite sample lists. Include the two- and three-place dominance counts as regression tests. The axiom receipt includes `Classical.choice` for these proofs.
2. **Complement saturation and the grid obstruction.** Package `submodular_extreme_modular_step`, `finite_cap_saturation` and `no_uniform_grid`. Preserve the minimal cap, total and split hypotheses. A useful next corollary would bound each individual deficit by the total deficit plus a split error.
3. **Jet degree identity.** `LegMod.window`, `closed_balance` and `line_change` already handle the order-one arithmetic. The next theorem is the general finite double-difference telescoping identity for $m_{ij}$. Keep the nonzero type with zero sum as a regression witness.
4. **Weighted graph intersection bound.** The two concrete Lean certificates already compute the valid and damaged counts. A general theorem should prove the projector product formula for commuting permutations and derive the weighted slack, with the lift multiplicities as explicit hypotheses.

The finite core and witnesses are verified at the stated levels. The obstruction concerns the demand for one finite realization of the entire source theory and a monotonicity-only failure of its final implication.

# VERDICT: DOOR1_PARTIAL_WITH_OBSTRUCTION
