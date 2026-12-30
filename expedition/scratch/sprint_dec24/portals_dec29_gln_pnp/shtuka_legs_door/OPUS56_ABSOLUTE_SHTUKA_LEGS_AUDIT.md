# Absolute shtukas and "modifications at legs": audit of `constantterm/gln` against Jihao Liu, arXiv 2612.0205

**Scope.** Pure mathematics and the meaning of the Lean 4 statements. No ML content.

**Date.** 2026-12-29.

**Sources read.**
- `raw/mit_gln_challenge.lean`. Its SHA-1 git blob hash is `5fce8854…`, which equals the live repo's `Challenge.lean`.
- 21 source files from `constantterm/gln` at commit `9924a353b7`, fetched with `gh api` and saved in `fetched_gln/`.
- From the MIT page: `patch.diff` and both build logs, streamed and grepped, with extracts in `fetched_mit/`.
- From Liu's paper: §10–12 of `2612.0205_fulltext.txt`, read verbatim at the lines cited.

**What was not done.** No Lean was run. I did not read the proof bodies of `base_exists`, `Shtuka.theoremD`, `Lang.theoremE` or `Positive.isPositive_of`. I did not read Liu's proofs of Lemmas 10.10 and 10.12 in full.

**Status of the third-party checks.** The MIT page, re-read at the end of this audit, still carries the stamp 06:34 UTC:
- 4 of 8 checks passed;
- `comparator` and Lean paranoid are still running;
- `con-ron` gave no verdict because the export is too large;
- nothing has been rejected.

Everything below about the theorems being *proved* depends on those checks.

---

## 0. Answer

1. **Inside the comparator challenge there is no notion of a leg or of a modification.**
   - The strings "leg" and "modif" do not occur in the 37,779-line `Challenge.lean`, except as the namespace name `Maass.Legs` and the Lean command `modifyEnv` (lines 15–18).
   - `Maass.Legs` (lines 13673–13692 and 14047–14061) contains only `CoverPoint`, `CoverPoint.periods`, `exists_pnorm_eq_pow` and `primesAbove`. That is the data of points, decomposition groups and primes above p. It contains no modification operator.
2. **The checked statement `Results.shtukas_definition` is an existence theorem for the author's `HeightedPlaceSystem`.** It asserts five things:
   - (a) Frobenius-scaling equivariance (`Scaling.TheoremC`);
   - (b) every semisimple ℓ-adic Galois representation with polynomially bounded Frobenius traces has a "shtuka" (`RepresentationHasShtuka`). Here a shtuka is a family `Z(s)` of ℓ-adic lattice objects. Conjugation by ρ(Frob_p)^j carries `Z(p^j s)` to `Z(s)`;
   - (c) a Lang-type finiteness theorem;
   - (d) a Rosati-type positivity;
   - (e) anti-junk guards.

   This is **not** a Drinfeld, Lafforgue or Varshavsky shtuka. There is no curve over 𝔽_q, no Bun_G, no legs and no modification bounded by a coweight. In the classical theory, Frobenius pulls a bundle back along id × Frob. Here it is a rescaling s ↦ p s, with the Galois Frobenius matched to it.
3. **Legs and modifications do exist in the repository, outside the challenge.** There are two independent layers.
   - **L-A, `Grand.Sht.leg₁` and `leg₂`** (`GaussianModel/AllRanks/ShtukaField/Legs.lean`). These are two embeddings of a base field into a "shtuka field" that GL_n(𝔸) acts on. Hecke translation by g fixes `leg₁` and moves `leg₂` by Frobenius flow log|det g| (`act_leg₂`, line 47). This has the shape of Drinfeld's two-legged GL_n shtukas, where a Hecke modification shifts one leg by the degree of det g.
   - **L-B, `MainClauses.ShtukasOverIntegers`** (`Results/Clauses/Shtukas/Defs.lean`). Here `BandFunction.legs` are the jump scales c ∈ ℝ_{>0} of a piecewise-constant map from scales to filtrations. The `type` of a leg is the relative position of the two filtrations. I checked numerically, in 40 of 40 random trials, that this equals the elementary-divisor position of the two Rees lattices. `moveLeg` moves one jump. `ShtukaCondition.modification` is the condition "dilation by t → 1⁺ fixes T except across the legs".
   - **Neither layer is a comparator target.** I did not find either used by the proof of a `Results.*` theorem. The one shtuka-type object I found in a proof chain is a third object, `Grand.Shtukas n`. It feeds the GL_n Riemann hypothesis in `FormsOfAllRanks`, and that statement is not itself a challenge target.
4. **Cross-weave with Liu §10–12.** The operator Liu uses has no counterpart in gln: the cup product with the top Chern class c_{|Φ|}(g_{E(x₀)}) of the adjoint bundle on chains of Hecke modifications fused at x₀.
   - **Verdict:** `VOCABULARY_ONLY_NO_BRIDGE` at the level of Theorem 10.13, Lemma 10.12, Proposition 12.8 and Theorem 12.9.
   - There is one exact *local* dictionary entry, for GL_n only. The relative position of two lattices (one "modification type") is the same object on both sides.
5. **Liu's flag G3 (fulltext lines 10561–10562) is not a gap.** The characteristic-0 case is vacuous for Theorem 10.13. Theorem 12.9 covers it by Lemma 12.7(3), and the case split is exhaustive.
   - The constant e = m!·∏2ht(β) lives in ℚ_ℓ, so a small residue characteristic p cannot kill it.
   - The open items are G1 (an external "similar to [Hu26c]") and G2/G4 (moving the characteristic-0 identity (10.3) to S through ULA full faithfulness). I found no fatal gap in what I read.
6. **The 𝔽₁ question.** What gets around Spec ℤ ×_{𝔽₁} Spec ℤ is **probabilistic independence inside one continuous-rank ambient object**: rank is multiplicative on objects with disjoint site support, and ranks are realised as Gaussian probabilities. Legs play no part in it. The claim that "leg modifications sidestep 𝔽₁" is class **T1** and is false as worded.

---

## 1. The definitions, verbatim, with plain-language meaning

### 1.1 Three different things are called "shtuka"

| Layer | Where | In the challenge? | What it is |
|---|---|---|---|
| S1 `ShtukaTheory` / `AbelianMotives.Shtukas` | Challenge 27598–29262, 37222. Proof: `Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean:10` | **Yes**, through `Results.shtukas_definition` (37755) | A place system W over Q̄. For each Galois representation ρ it carries a family of ℓ-adic lattice objects, equivariant under Frobenius scaling |
| S2 `Grand.Shtukas n` | `GaussianModel/AllRanks/Defs/Shtukas.lean:27`; used in `HodgeSign/Main.lean:14` and `AllRanks/Main.lean` | **No** (`FormsOfAllRanks.Statement.RiemannHypothesis` is not a target) | Signed "shtuka intersection numbers" on `Exponent n`, with GL_n(𝔸) acting by \|det\|^{frank n}. Their Hodge sign gives GL_n RH |
| S3 legs and modifications: L-A `Grand.Sht.leg₁/₂`, L-B `ShtukasOverIntegers.BandFunction` | `ShtukaField/Legs.lean`, `ShtukaField/Cone/ShtukaLeg.lean`, `Results/Clauses/Shtukas/Defs.lean` | **No.** L-B is imported by `Results/Definitions.lean:17` but no target mentions it | Two-leg field embeddings; jump-scale "legs" with relative-position "types" |

The brief's phrase "absolute shtukas via modifications at legs" fits **S3**. The kernel-checked headline is **S1**.

### 1.2 The base: `Lin`, `Site := ℝ`, `World`

- **`Lin` (10215).** An abelian group `M` with, for each finite ι, a class `IsSub` of subgroups of M^ι. The class contains ⊤ and is closed under ⊓, under images by integer matrices and under preimages by integer matrices.

  An object L.Sub ι is a "linear subspace of an ι-fold power". It is the subobject lattice of an abelian-type category, given directly with no ring.
- **`Ranked` (10387).** A real rank function on subobjects with:
  - `rank ⊤ = 1` on `Unit`;
  - exactness, `rank(X ⊓ ker f) + rank(f X) = rank X`;
  - strict monotonicity.

  This is a dimension function with values in ℝ. Compare von Neumann continuous geometries, or normalised rank in ultraproducts of matrix algebras.
- **`Site := ℝ` (10565) and `Sited` (10569).** `Perm(ℝ)` acts by rank-preserving embeddings. Every subobject is fixed by the permutations that fix some countable set of sites (`exists_fixed`).
- **`On S` (10579).** The class of subobjects supported in S.
- **`Tensor` (10587):**
  ```lean
  rk_tens … : On S X → On Sᶜ Y → rk (X.tens Y) = rk X * rk Y
  ```
  On disjoint supports, rank is multiplicative. This is the "independent product" that the whole programme uses in place of a ring tensor product.
- **`Degrees` and `World` (10655).** These add divisors with degrees, heights `ht`, volumes `vol` and an inequality `exact` of Riemann–Roch type. They also require degrees and slopes to be compatible with `tens` on disjoint supports, which is a Harder–Narasimhan tensor-slope additivity.
- **`Neutral` (11184).** `Bdl X ∧ ht X = 0`: the "constants".

### 1.3 The "true integers", the flow, and Frobenius as translation by log p

- **`Theta L` (11768).** A path A : ℝ → L.Sub Unit with:
  - height ≤ C·e^t;
  - uniform continuity;
  - a congruence: for almost all p, A(t + j·log p) is within C·h of A(t) at the prime divisor p (`distAt`);
  - non-constancy.

  `Theta.field` is the subfield generated by A and the constants. This plays the role of the function field of "Spec ℤ over the constants". The parameter t is a log-degree, and **log p plays the role of the degree of the prime p**, as log N(𝔭) = deg 𝔭 · log q does for function fields.
- **`Flow` (10684).** A proper metric group Z with a homomorphism `pos : Z → ℝ`, a compact kernel and a section `real : ℝ → Z`. This is the **Weil group with real degree**: 1 → (compact "geometric" part) → Z → ℝ → 0, the analogue of 1 → Gal(F̄/F𝔽̄_q) → W_F → ℤ → 0.
- **`Above` and `Cover` (11779, 11785).** Z acts on a field N ⊇ Θ.field with
  ```lean
  act_theta (u t) : act u (Θ.A t) = Θ.A (t + Z.pos u)
  ```
  The action is faithful on the kernel of pos, and the fixed field of that kernel is Θ.field. So **Frobenius-type elements act on the base by t ↦ t + pos(u)**.
- **`IsAbsolute N` (13707).** `IsClosure Θ.field N.field`: N is the maximal Galois "closure" (11725).
- **`LanglandsGroupTheory.IsFrobenius N p z` (13709):**
  ```lean
  pos : Z.pos z = Real.log p
  point : ∃ Ω _ (x : CoverPoint N Ω), z ∈ x.periods ∧ Z.HasLength x.periods (Real.log p)
  ```
  In words: **Frob_p is an element of length log p in the decomposition group of a point of the cover, where that decomposition group has length exactly log p.** This matches Deninger's dictionary (prime ↔ closed orbit of length log p), stated inside the author's model.

### 1.4 `Maass.Legs`, line by line, and how it feeds `cusp_forms_are_covers`

| Declaration | Line | Content |
|---|---|---|
| `CoverPoint N Ω` | 13678 | `PPoint Neutral N.field.toClass Ω`. `PPoint` (12270) is a map from N-field subobjects to Ω-subobjects. It preserves rank, it is monotone (`le_comap`), it is equivariant for `Perm(Site)`, and it commutes with images on constants. It is a geometric point of the cover with values in another World Ω |
| `CoverPoint.periods` | 13684 | The subgroup of u ∈ Z with x ∘ act u = x on N.field. This is the **stabiliser, or decomposition group, of the point** |
| `exists_pnorm_eq_pow` | 14054 | `sorry` target: if p ∈ 𝔭 then N𝔭 = p^f with 0 < f ≤ [F:ℚ]. Classical |
| `primesAbove F p` | 14057 | The finite set of primes 𝔭 of 𝓞_F containing p |

What uses them:
- **`Labels N E` (14087).** An open subgroup of Z of index [E:ℚ] with a continuous map to C_E/U¹. For almost all p and every Frobenius θ, the θ-orbits on Z/group match **bijectively** the pairs (𝔭 | p, i < f(𝔭)). Moreover g⁻¹θ^{f(𝔭)}g lies in the group and maps to the prime idele class of 𝔭.

  This is the classical Frobenius cycle type on W_ℚ/W_E (splitting of p in E) together with the Artin map. `IsFrob` (14099) uses `primesAbove`.
- **`IsCover f` (15347).** For every model (L, Θ, Z, N) that is `Equipped` and `IsAbsolute`:
  - labels exist;
  - for every labelling Λ there is an **irreducible unitary** ρ : Λ.group → U(n) with charpoly(ρ(Frob_v)) roots = Satake parameters of f at almost all v.

**Conclusion.** `Maass.Legs` supplies points, decomposition groups and primes above p, and from them Frobenius classes. It does not touch `ShtukaTheory`: no declaration of `ShtukaTheory` uses `CoverPoint` or `primesAbove`. `ShtukaTheory` has its own Frobenius, `AlgebraicPrime.frob` (27636).

### 1.5 `ShtukaTheory` in the challenge (S1)

**Galois-side primitives.**
- `AlgebraicPrime` (27608): an absolute value on Q̄ coming from an embedding into ℂ or ℂ_p.
- `IsFrob v σ` (27632): v(σx − x^p) < 1 for all integral x.
- `frob v := Classical.epsilon v.IsFrob` (27636). This is the **genuine Frobenius in Gal(Q̄/Q)**.
- Haar measure on G_ℚ, and the counting measure on primes.

**Asymptotics.**
- `Index` (27732): an ultrafilter on a type, with a scale U → ∞.
- `Adic` (27775): an ℓ-adic ring such as ℤ_ℓ.
- `Res R M n = M/ℓⁿM` (27798).

**Rank-lattice "spaces".**
- `Spaces` (27847) and `System` (27879): for each finite set Ω, a complete rank lattice L Ω.
- `events` (27890): for every chart there are events ev(A) with rk(ev A) equal to the **Gaussian measure of A**.
- `Exact` (27874): rk(inl X ⊓ inr Y) = rk X · rk Y. **This is independence of events.**

**Places.**
- `Preworld` (27960) and `HeightedPlaceSystem` (27988). A place ω has a characteristic and an anchor in G_ℚ, with frob ω = anchor · Frob · anchor⁻¹ (27978).
- Reductions `red ω Δ` at depth Δ.
- A Harder–Narasimhan averaging operator `hn` over AlgebraicPrimes, with about a dozen axioms (move, mono, shift, oplus, chart, height and distance bounds).
- `law` (27998): (char, anchor) pushes the measure forward to counting × Haar, so W has places over every prime in Haar-proportion.
- `liouville` (28007): ∫ Δ·(meet − rk(X⊓Y)) ≤ ht X + ht Y. This is a product-formula, Liouville-type inequality.

**`Fibre` (28088), `Fibre.self` (28100), `W.fibre ω Δ` (28169), and `HeightedPlaceSystem.Fibre := ShtukaTheory.Fibre I fun _ => W.toSystem` (28165).**
- A fibre is a family, indexed along the ultrafilter, of reductions at places ω(i) with depth c·Δ(i), and a limit c → 0⁺. `generic` is the identity reduction.
- `Same`, `Mor`, `State`, `Box` and `IsLattice` are "asymptotically after reduction" analogues of "equal", "morphism" and "lattice".
- `Vec Y x a` (28149) says x is a vector of size a: the map 1 ↦ x is bounded from the ℓ-adic unit chart β (28083) into Y.

**The shtuka of a Galois representation (28240–28290):**
```lean
def mark (z : O) y := W.along (Res.map n (TensorProduct.mk R O M z)) y
def spread (A) (x s) y := (s⁻¹) • (W.hn fun v => (s * (V.raw A x v / ∫ u, V.raw A x u)) • ((finrank R O) • mark W (V.ρ v.frob) y))
def shtuka (s : ℝ) : W.Boxes R O := fun n t => W.move (Shtuka.resEquiv n (rid R O)) (V.tensor W s (W.β R) n t)
```
In words: **average, over primes v in the window [x, e^{1/2}x] (x = e^{(log n)²}) weighted by log v.p/v.p, the graph of multiplication by ρ(Frob_v)**, and apply this to the ℓ-adic base flag β. Call the result `Z(s)`.

**`ShtukaOf` (28665)**, the defining properties:
- `low`: a low-height lattice.
- `scale`: Z(m·s) ≈ Z(s) for m of size e^{o(U)}.
- `value`: a lattice in every Frobenius fibre.
- **`frobenius` (28671):** in the fibre at ω over p, conjugation by ρ(F)^j is a bounded morphism Z(p^j s) → Z(s) in both directions. **This is the Frobenius structure: "Frob^* Z ≅ Z" becomes "Z at scale p^j s ≅ conj_{ρ(F)^j} Z at scale s".**
- `short`: ρ(Frob) is a vector of size θ·a.
- `unique`: any low lattice with short Frobenius vectors is `Same` as Z. This is a rigidity clause.
- `algebra`: the vectors form a filtered ring, and Vec x a ↔ boundedness of tr(·x).

**The rest of the cluster.**
- `RepresentationHasShtuka` (28684): ∀ ℓ, K, V, ρ geometric and semisimple with |tr ρ(Frob_u)| ≤ C·N(u)^θ, ∃ tr = trace and Z with `ShtukaOf` for every index and scale.
- `Scaling.TheoremC` (28577): after reduction at ω over p, the horizontal average at scale p·s twisted by frob(ω)⁻¹ equals the one at scale s.
- `LangTheoremOverIntegers` (28702), an analogue of Lang's theorem and of "Frobenius-fixed vectors form a lattice": if a quotient is stable for s ∈ [1, char ω], then its kernel is spanned by finitely many vectors of controlled size.
- `Positive.Motive` (28596) and `IsPositive` (28625):
  - a 2-adic Galois representation into a ℤ₂-algebra O;
  - an involution d with ρ(g)d(ρ(g)) scalar and ρ(F)d(ρ(F)) = p² (weight 2);
  - traces at most C·p;
  - for every x of size 0 that commutes with Frobenius (`Motive.Fixed`, 28615), with q ≡ tr(d(x)x), the conclusion **q ≥ 0**. This is Rosati or Weil positivity, the step that in Weil's proof for curves comes from positivity of the Rosati trace on End(J).

**`ModelOverPrimes` and `Base`.**
- `Zones`, `Sites`, `Mx` and `Base` (28792–28930) tie W to a World.
- **`Tied.frob` (28896–28905)** is the **bridge between the two Frobenii**: γ : Z ↠ G_ℚ is surjective, and every z in the stabiliser of v with pos z = log p maps to a Galois Frobenius modulo inertia.
- `HeightedPlaceSystem.In` (29249): sub-objects of W embed into L.Sub Unit; places are Site × G_ℚ, measure-preserving and surjective; the characteristic and the prime come from the site; reductions agree with the World's `redAt`.

**`AbelianMotives.Shtukas` (37222):**
```lean
def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
  Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W
```
**`Results.shtukas_definition` (37755):** `Shtukas ∧ ∀ B : Base, κ_spec B.R.curve ∧ B.R.curve.square.thin.NeBot`. Here `κ_spec` (17008) is the anti-junk guard for the `Classical.epsilon` defining κ (16978), the measure of local intersections of graph and diagonal. `thin` (16293) is the filter of "diagonals".

**Proof in the repo** (`MainTheorems/Shtukas.lean:10–14`):
```lean
theorem shtukas : Shtukas := by
  obtain ⟨B⟩ := base_exists
  obtain ⟨S, W, I, -, _, c, -⟩ := B.exists_placeSystem_scaling_counts (P := fun _ => True) (.of_forall fun _ => trivial)
  exact ⟨inferInstance, B, S, W, ⟨I⟩, c, Shtuka.theoremD W, Lang.theoremE Count.countTheorem,
    fun m => Positive.isPositive_of (Positive.periodsExist W Count.countTheorem) (Positive.Cover.covered B I m)⟩
```
`Results/Definitions.lean:62–63` packages it.

**Downstream use in a headline proof.** `Results/Main.lean:217`, inside `weights_zero_one_iff_abelian_varieties`:
```lean
have b := MainClauses.AbelianCuspForms.twoAdic_hypothesis_of_shtuka_formulation AbelianMotives.ClassicalResults₂.MainTheorems₄.abelian_main_theorem_ell_two
```
So the S1 engine is used to prove the weight-{0,1} Fontaine–Mazur-type correspondence with abelian varieties.

### 1.6 Repository-only legs (S3), and S2

**L-A: `Grand.Sht` (`ShtukaField/Defs.lean`).**
- `Sht W n` (108) is the subfield of invariants in an ultralimit of "far models" at generic points of GL_n(𝔸) × forms.
- `flow ξ` (221) is induced by `FarModel.scale ξ`: T(w,l) ↦ T(e^ξ w, e^ξ l) (`FarPoints.lean:42`).
- `act g` (225) is induced by `FarModel.act g`: T(|det g|·w, l.move g) (`FarPoints.lean:44`).
- `act_multGL` (282): F-rational scalars act trivially.

So Sht is an analogue of the function field of a GL_n(F)\GL_n(𝔸) moduli object with a Hecke action and an ℝ-flow. In `Legs.lean`:
```lean
def leg₁ : PartialFieldEmb (legField L n) (Sht (matrices L) n)   -- values: Z         (line 21)
def leg₂ : PartialFieldEmb (legField L n) (Sht (matrices L) n)   -- values: frob L (log density g) Z (line 23)
theorem act_leg₁ (g) : act _ g (leg₁ L n Z) = leg₁ L n Z                                   -- line 43
theorem act_leg₂ (m : g ∈ linearGL n) : act _ g (leg₂ L n Z) = leg₂ L n (frob L (absDet g).log Z)  -- line 47
```
**A leg is an embedding of the base field into the shtuka field.** Hecke action by g moves the second leg by Frobenius flow log|det g|.

In Drinfeld's GL_n shtukas with legs at a zero and a pole, the characteristic map goes to X × X, so the function field of X embeds twice, once per projection. Hecke modifications change deg E by deg(det g). This is the closest exact formal analogue in the repo.

**L-B: `MainClauses.ShtukasOverIntegers` (`Results/Clauses/Shtukas/Defs.lean`).**
- `JetFiltration` (14): a decreasing filtration of (Q̄ⁿ)* that ends at 0.
- `BandFunction` (109): T : ℝ_{>0} → JetFiltration, piecewise constant with finitely many cuts.
- `legs` (142): {c | T c ≠ T(c⁺)}.
- `type c := pos(T c, T c⁺)` (144). `pos` (66) is the second difference of dim(A_i ∩ B_j), with value j − i.
- `CanMove` and `moveLeg` (180, 183): move the jump at c to c′ when no other leg lies between.
- `ShtukaCondition` (221–230):
  ```lean
  modification : ∃ ε > 0, ∀ t ∈ 𝒯, 1 < t < 1 + ε →
    (∀ μ, (∀ i, μ ∉ Set.Ioc (a i) (t * a i)) → T (μ / t) = T μ) ∧
    ∀ i, ∀ μ ∈ Set.Ioc (a i) (t * a i), (T (μ / t)).pos (T μ) = l i
  ```
  Here 𝒯 is a dense subgroup of ℝ_{>0}, the a_i increase strictly, and l_i ≠ 0.
- `FramedDatum` (280) = (g ∈ GL_n(𝔸_ℚ), T). Its degree is `deg = log density(g) − rk T` (296), with density(g) = |det g|⁻¹ (274).
- `FramedDatumOrbit` (310) quotients by GL_n(ℚ) and the standard maximal compact. That double coset is the classical analogue of Bun_n.
- `IsInv` (92) states the elementary-divisor relative position of two lattices over a DVR. `reesLattice` (56) passes from filtrations to lattices.

**S2: `Grand.Shtukas n` (`AllRanks/Defs/Shtukas.lean:27`).** It has signed "numbers" on polytope test functions, Hecke equivariance |det h|^{frank n}, and an exceptional fixed chain.
- `nonempty_shtukas` (`ModeratePlaces/Main.lean:12`) builds one. It uses a field named `𝓖.leg` (line 18). That is a different use of the word.
- `riemannHypothesis_of_shtukas` (`HodgeSign/Main.lean:14`) then gives `FormsOfAllRanks.Statement.RiemannHypothesis`: no zeros with Re s > 1/2 for cuspidal GL_{n≥2} eigenforms.

**The word "leg" means at least five things in the repo:**
1. the namespace `Maass.Legs`;
2. `Sht.leg₁/₂`;
3. `BandFunction.legs`;
4. `Setting.leg`;
5. `Chain.leg`, which is a prime (`AllRanks/Chain/SharpLeg.lean:93`).

Inferring meaning from the name is unsafe.

### 1.7 Plain answers to the four questions in the brief

| Question | Answer |
|---|---|
| What is the base curve? | Three nested objects. (i) Θ: an ℝ-indexed path of subobjects with log-degree t, whose field is the "function field of Spec ℤ". (ii) `Curve L Z` (12681): a Z-indexed injective family with sections and generic points, where `stab v` (13561) is the decomposition group of a place. (iii) `Square` (16152): its "square", carrying translations `tr u` (graphs of Frobenius^u) and the diagonal filter `thin`. The ambient object is a World: a real-rank subobject lattice with `Perm(ℝ)`-sites. There is no scheme |
| What is a leg? | **In the challenge: nothing.** In the repo: (L-A) an embedding legField ↪ Sht, two of them, with the second moved by Hecke via Frobenius log\|det g\|; (L-B) a jump scale a_i ∈ ℝ_{>0} of a filtration-valued band function |
| What is a modification at a leg? | (L-B) the pair (T(a_i), T(a_i⁺)). Its type l_i is their relative position. For GL_n this equals the elementary divisors of the Rees lattices (`scripts/check_pos_rees.py`, 40/40). `ShtukaCondition.modification` says that dilation by t ∈ 𝒯, t → 1⁺, changes T only across the legs, and there by type l_i |
| What plays Frobenius? | (i) Flow translation t ↦ t + log p (`act_theta`, 11779). (ii) The genuine Gal(Q̄/Q) Frobenius `AlgebraicPrime.frob` (27636), acting on shtukas through the rescaling s ↦ p s intertwined by conj ρ(F) (`ShtukaOf.frobenius`, 28671). (iii) `Tied.frob` (28896) identifies the two. (iv) In the repo, `Sht.flow` = `FarModel.scale` |

**An observation (my interpretation, T2).** In L-B, if 𝒯 is the group generated by the primes, which is ℚ_{>0} and dense in ℝ_{>0}, then "Frobenius near the identity" means a ratio p/q → 1. In function fields the Frobenius degrees form the discrete group ℤ, so this has no counterpart there. It is why legs can sit at real positions a_i and why the modification condition can be infinitesimal. The file does not say what 𝒯 is meant to be. This is a reading, not a stated fact.

---

## 2. Traps A–D: steelman first, then attack

**Key:** A = vacuous hypotheses or quantifiers; B = conclusion baked into a definition; C = degenerate witness; D = custom wrapper drifts from the classical object.

### 2.1 `Results.shtukas_definition`

**Steelman.**
- W cannot be degenerate.
  - `System.events` forces each L Ω to contain elements of every Gaussian-measure rank.
  - `law` forces places over every prime with Haar-distributed anchors.
  - `W.In S` pins W to the World's places and reductions.
- The universal clause ∀ B is guarded by the ∃ B in the first conjunct.
- `RepresentationHasShtuka` applies to the trivial representation, so it is not vacuous.
- `ShtukaOf.unique` together with the iff-clause `algebra` rules out an arbitrary Z.
- `IsPositive` is a real constraint. Here is a witness I checked by hand:
  - The **2-adic cyclotomic character** χ on O = ℤ₂ with d = id satisfies every `Motive` field: χ² is scalar, χ(Frob_p)² = p², the trace is p ≤ C·p, the representation is unramified outside {2}, and S ⊇ {2, 3}. So Motives exist.
  - Positivity then forbids, for example, a "size-0" x with x² ≡ −7 (mod 2ⁿ). Such x exist in ℤ₂ because −7 ≡ 1 (mod 8).
  - So the "size 0" condition must carry real archimedean content.
  - This is a hand analysis, not a Lean check.

**Attack.**
- **D, decisive.** The object is not a classical shtuka. Over C/𝔽_q, a Drinfeld shtuka is (E, φ : (id×Frob)^*E|_{C∖legs} ≅ E|_{C∖legs}), with the modification at each leg bounded by a coweight. S1 has none of this: no curve, no bundle, no legs, no bound.

  S1 does share the abstract pattern "an object with Frobenius structure, built from Galois data, characterised uniquely, with a Lang theorem and a positivity". **Specialising to function fields is undefined.** `ShtukaTheory` hard-codes G_ℚ = Gal(Q̄/Q) (27603–27604) and ℚ-primes, so there is no function-field instance to compare.
- **A, partial.** `LangTheoremOverIntegers` has heavy hypotheses (`Closed` and stability of `partMod`). I did not exhibit a W, V, g, ω that satisfies them. If none exists, that conjunct is vacuous.

  **The statement contains no anti-vacuity clause for it.**
- **B.** None seen. Frobenius equivariance, uniqueness and positivity are outputs, not built into `HeightedPlaceSystem`. However, `HeightedPlaceSystem` carries about 30 axioms, including `liouville` and the Harder–Narasimhan bounds `distOne_*` and `size_*`. These are *inputs* that W must satisfy. The existence of such a W is the content.
- **Instance in the proof.** `NoisesExist` is a class (28377), and the proof discharges it with `inferInstance`. So a global instance exists in the repo. It is checked by the kernel like everything else, but I did not read it.

### 2.2 `Results.cusp_forms_are_covers`

- **C, degenerate eigenform: ruled out.** One might fear φ = 0 could be an `Eigenform` with arbitrary α, since `HasSatake` (7847) is a linear Hecke identity. If that were allowed, `IsCover` would demand unitary ρ with arbitrary eigenvalues, which is false. The guard is `IsCuspForm.ne_zero : φ ≠ 0` (7814–7815).
- **A, quantifier over models.** `IsCover` is ∀(L, Θ, Z, N) with `Equipped` and `IsAbsolute`. It would be vacuous if no model existed. The guard is `OneGroup` (23274), which asserts such a model, and Round 1A says `OneGroup` sits inside a conjunct of a headline theorem. Without that guard the clause would be vacuously true.
- **D.** The conclusion is classical in content: unitary ρ with charpoly = Satake parameters, and irreducibility. This contains Ramanujan. The *group* Λ.group is custom: an open subgroup of the author's flow Z.

### 2.3 `Results.points_are_zeros_definition`

- `H1.eigen s` (18967) is the dimension of the span of v with √(e^{pos z})·U_z v = e^{s·pos z} v for all z. Here `U : Z → H ≃ₗᵢ[ℂ] H` is a **linear isometry** (18890s).
- So any eigenvector forces |e^{s·pos z}| = e^{pos z/2}, which gives Re s = 1/2.
- `ZerosArePoints₂.zeta` (19008ff) asserts `eigen s = analyticOrderNatAt completedRiemannZeta s`.
- So "zeros = spectrum of a unitary flow" is a genuine Hilbert–Pólya-type multiplicity statement. It is not built in, because ξ's zeros come from Mathlib.
- **A.** ∀ h : H1 is guarded by `RationalPointsTheorem.exists_H1` (18901).
- **D.** H1 is the "absolute Mordell–Weil space" of y² = x³ − x:
  - `height` is the Néron–Tate parallelogram;
  - `turn` is complex multiplication by i;
  - `translate` is the action of the flow.

  It is custom, with no textbook counterpart.

### 2.4 `Chevalley.InSpectrum` (37463) and the last clause of `Results.arthurForm`

- `InSpectrum` asserts: a σ-finite, G(𝔸)-invariant measure m on G(𝔸)/G(E); a plane wave f with parameter g; and, for every finite set of Hecke operators and every ε, a unit-norm K_v-invariant ψ ∈ L²(m) that is an ε-approximate Hecke eigenvector with eigenvalue `hecke x f`.
- That is the **Weyl-sequence (approximate point) spectrum**. It includes the continuous spectrum. It is legitimate.
- **C.** m = 0 is excluded because ‖ψ‖₂ = 1 is impossible for m = 0.
- **Content of "every unitary g is in the spectrum".**
  - It is plausible through Eisenstein series from the Borel. The v-components of unitary Hecke characters of T, unramified at v, are dense in the unitary unramified dual. For example, p^{−it} sweeps the circle.
  - So this is a weak and correct-looking statement, not Arthur's conjecture itself. The conjecture is the `Arthur` predicate in the same file.
- No trap.

### 2.5 `Results.words`

`words` is not affected by the shtuka question. Round 1A's reading stands: it is the anti-junk dictionary that pins `Classical.epsilon` choices (`rec'`, LLC, Deligne constants, period rings). I did not re-trace its 21 clauses.

### 2.6 The trust boundary

- **`patch.diff`**, fetched in full (`fetched_mit/patch.diff`). It deletes 5 lines: 1 `add_decl_doc SemialgHom.toRingHom` and 4 `#guard_msgs in #print axioms …`. The 4 are in `DefiniteUnitaryGroup.lean`, `RationalPoints/Theorems.lean`, `RationalPoints/Main.lean` and `WhittakerMeasureStatement.lean`. None of the 5 is a declaration.
  - **Side effect to note.** Two of the deleted `#print axioms` guards were on `GaussianFoundations.Points.first` and `GaussianFoundations.Points.main`, which feed `points_are_zeros_definition`. Their removal loses only the *author's* axiom self-check. The comparator re-checks axioms independently (allowed set: `propext`, `Quot.sound`, `Classical.choice`). So nothing is lost for soundness.
- **`new_file` (lines 14–18).** It only renames the main module and clears three elaborator caches. It is out of the kernel path. This agrees with Round 1A §3.1.
- **The 942 simproc panics.** Both MIT build logs were streamed and grepped (`fetched_mit/build_panic_lines.txt`). **Pass 2 holds all 942, and they come from exactly 4 modules:**

  | Module | PANIC lines |
  |---|---|
  | `GaussianModel/RankTwo/TameSystems/GeneralSubspaces/Submodularity.lean` | 96 |
  | `GaussianModel/AbcAndZeta/ModuloPrime/SpectralMeasure/Orbit/Lines.lean` | 360 |
  | `GaussianModel/FormsAsCovers/MainTheorem/ExactTests/Purity/HessianBound.lean` | 216 |
  | `GaussianModel/RankTwo/HybridCorrelationCriterion/Tower/Balls/SectionCounting/RoofFrameProduct.lean` | 270 |

  - Total 942. All are `PANIC at Lean.Expr.appArg! … application expected`.
  - **None is in `ShtukaTheory`, `ShtukaField` or `Maass/Legs`.** `HessianBound` is on the `cusp_forms_are_covers` side.
  - A tactic panic can only make elaboration fail or produce a term. Every resulting term is in the export and was re-checked by `con-leche` and `nanoda` (passed), and is being re-checked by `comparator` and Lean paranoid.
  - **Kernel soundness is unaffected**, on the same argument as the MIT page.
  - Pass 1 (`build.log`) has only 3 PANIC lines, each followed by "Lean exited with code 134", which is the abort under `LEAN_ABORT_ON_PANIC=1`.

---

## 3. Exact-operator cross-weave with Liu, 2612.0205 §10–12 (Law 5)

### 3.1 Stage A: remove the labels

| | Liu §10–12, verbatim objects | gln, best candidate |
|---|---|---|
| Space | Bun_G(C/S): G-torsors on a smooth projective curve over a strictly henselian trait S. Generic fibre has characteristic 0, special fibre has characteristic p (Set-up 10.1, 10.3) | (L-B) GL_n(ℚ)\(GL_n(𝔸) × BandFunctions)/K. (L-A) the field Sht with a GL_n(𝔸) action. (S1) none: W is a place system, not a moduli space |
| Leg | A point x_i of C carrying a Hecke step with kernel Sat_V (V of highest weight 2ϱ∨), Lemma 10.12(2) | A scale a_i ∈ ℝ_{>0} (L-B), or an embedding (L-A) |
| Modification | E_{i−1} ⇢ E_i at x_i, glued by Beauville–Laszlo (fulltext l. 9887) | (T(a_i), T(a_i⁺)); type = `pos`; `IsInv` gives elementary divisors over a DVR |
| Moving or fusing legs | Chains with one step at each x_i and none at x₀, then restriction to X_diag = C̃♭ (all x_i = x₀); fold operators fold*_i (Lemma 10.12(1)) | `moveLeg c c′`: translate a jump along ℝ_{>0}, forbidden to cross another leg (`CanMove`). There is no fusion: legs never collide |
| Key operator | A = direct image of ∪c_{\|Φ\|}(g_{E(x₀)}), with ∏(1 − fold*_i)A = gys(e) and e = m!∏2ht(β) ≠ 0 on the 2mϱ∨ constituent ((10.3), Lemma 10.12(3)) | **None.** No étale cohomology, no Chern classes, no Satake sheaves, no Higgs field φ, no Borel reduction |
| Mechanism | φ annihilates a non-rational Borel ⇒ c_{\|Φ\|} = 0 on Reg_φ (Lemma 10.11(2), Borel fixed point) ⇒ A_s = 0 ⇒ gys(e_ρ) = 0, which contradicts e ≠ 0 ⇒ van_f = 0 (Thm 10.13, Steps 4–5) | Positivity and Hodge sign (S1 `IsPositive`, S2 `Signed`), which is a different mechanism (Weil, Castelnuovo) |
| Frobenius | Used only through the residue characteristic p and inseparability (Lemma 10.4(2), Step 3: normalisation in k(C)^{1/p^j}) | Rescaling s ↦ p s and the flow t ↦ t + log p |

### 3.2 Stage B: transfer map or obstruction

- **Exact local entry, GL_n only.** Liu's "type of a modification at x" for GL_n is the relative position of two O-lattices in Kⁿ (the affine Grassmannian Gr_{GL_n}(x)). gln's `type` is `JetFiltration.pos`, and `IsInv` states the same lattice relative position.
  - These agree. Two filtrations of a vector space always admit a common splitting basis e_k with weights a_k and b_k. Then pos = {b_k − a_k}, which is the elementary-divisor position of ⊕t^{a_k}Oe_k against ⊕t^{b_k}Oe_k.
  - `scripts/check_pos_rees.py` confirms this in 40 of 40 random trials with n ∈ {2, 3}, computing both sides independently without assuming a common basis.
  - **Transfer map:** Rees: (filtration pair) ↦ (lattice pair), which preserves type.
- **Obstruction for everything else.** Liu's theorems need four things that gln does not have:
  1. A **family of curves over a mixed-characteristic trait** with ULA sheaves on Bun_G(C/S). gln's `Fibre` with Δ → 0 (28088, 28169) is a formal "degeneration at a place", but it carries no sheaf theory, no nearby cycles and no ULA notion.
  2. **Characteristic classes of the adjoint bundle at x₀.** gln has no cohomology of its moduli objects at all.
  3. **A Higgs field φ ∈ H⁰(g∨_E ⊗ ω)** together with its Borel subalgebra. gln has nothing comparable, and its `Square.tr` maps are rank embeddings, not Lie-algebra sections.
  4. **Fusion of legs.** gln's legs move but never collide, so there is no X_diag and no fold operator.

**Verdict for §3:**
- **`VOCABULARY_ONLY_NO_BRIDGE`** for Theorem 10.13, Lemma 10.12, Proposition 12.8 and Theorem 12.9.
- The one exact overlap is a single local invariant, the GL_n relative-position type, with the Rees transfer map. It does not carry any of Liu's mechanism, so it does not justify `PARTIAL_STRUCTURAL_TRANSFER` at the theorem level.

### 3.3 Liu's gap flags, read verbatim

| Flag | Lines | Finding | Status |
|---|---|---|---|
| **G3** char-p forcing | 10561–10562 | *"By (b) and Lemma 10.4(1), Bϕ is invariant under Aut(k(Cs)‾/k(Cs)) … If k(s) is of characteristic 0, then k(Cs) is perfect and Bϕ is defined over k(Cs), which contradicts (c). So k(s) is of characteristic p > 0."* (1) Lemma 10.4(1) (9390ff) says a form φ that annihilates b and is non-zero on every simple root line of g/b annihilates no other Borel. I re-derived the proof (Bruhat: B′ = bwBw⁻¹b⁻¹, a simple α with w⁻¹α < 0, Ad(b)g_{−α} ≡ g_{−α} mod b). It uses no characteristic assumption. (2) A K̄-point of the proper flag variety that is fixed by Aut(K̄/K) is defined over K^{perf}. In characteristic 0, K^{perf} = K. (3) **Coverage:** the proof of Theorem 12.9 (13925–13974) splits into: φ annihilates no Borel (Lemmas 11.2(1), 11.3(3)); or φ annihilates one and φ ∉ orb(U_s), so Bφ is not rational (Lemma 12.7(2)). Lemma 12.7(3) (13131ff) says that in residue characteristic 0 every such φ lies in orb(U_s), so the non-rational branch forces the vertical, characteristic-p case. The split is exhaustive | **Not a gap** |
| Small p | n/a | e = m!·∏_{β∈Φ}2ht(β) acts on the **ℚ_ℓ**-space V^{⊗m}. Lemma 10.11 is stated in H^{2\|Φ\|}(X, ℚ_ℓ(\|Φ\|)). So e ≠ 0 whatever p is. Computed values: SL₂ −8; SL₃ −184,320; Sp₄ 371,589,120; G₂ ≈ 2.83·10¹⁶. The step would fail only with 𝔽_ℓ or ℤ_ℓ coefficients and ℓ \| e, which the paper does not use. The characteristic-p-sensitive steps are Lemma 10.4(2) and Corollary 10.5 (inseparable Borel, curves C_j of the same genus); they are written for p > 0 | No small-p failure found |
| Non-split D | 9440ff | Lemma 10.4(2), Step 1, passes to the normalisation in a finite étale splitting cover C̃. k(C̃)/k(C) is separable, so it is linearly disjoint from the purely inseparable field of definition of Bφ, which therefore stays non-rational | Sound as read |
| Hitchin regular locus | 9835ff | Reg_φ (Lemma 10.10) is closed and decided locally at each x, by Beauville–Laszlo on discs. The statement is coherent. I did not read its 4-step proof in full | Not audited in full |
| G1 | 9202 | The step from one modification to l modifications rests on "similar to [Hu26c, §9.4]" | **Open**: external appeal |
| G2/G4 | 10104–10155, 10579–10642 | Identity (10.3) is proved over an algebraically closed field of characteristic 0. It is moved to S in Step 3 by "maps between ULA complexes are determined by their restrictions to η". For ULA, relatively perverse objects this is Hansen–Scholze-type full faithfulness, and the paper cites [HS23] in §12. Whether (10.9) involves only objects in that fully faithful range must be checked line by line | **Open**: the main item left to verify |
| G5 | 10643–10699 | ℓ-adic Chern classes of vector bundles on non-separated algebraic spaces of finite type exist through classifying maps. The argument of Lemma 10.11(2) (supports of c₁(L_β) lie in Z_β = ∅) is local | Low risk |

**Overall:** no fatal gap in the parts of §10–12 I read. The parts still to verify are G1 and G2/G4.

---

## 4. Long-closed problems the framework might reach: SOP-22 U-1 to U-5

**The premise, granted for this section only:** World L, the S1 shtukas, `CatZeroCone`, `RiemannRoch` and `WeilBound` all hold as mathematics. That is T4-open (§5).

I searched `Challenge.lean` for: Birch, BSD, Stark, Brumer, abc, Vojta, Siegel, pair correlation, Montgomery, Chowla. **None occurs**, so every door below lies outside the challenge.

| # | Problem | Missing lemma, stated exactly | Why it has been closed | What the gln artifact changes | Sub-theorem provable now, without the repo |
|---|---|---|---|---|---|
| **U-1** | Fine structure of zeta zeros: simplicity, linear independence of ordinates, pair correlation | (i) **Simple spectrum:** dim E_s ≤ 1 for the unitary flow U on H1. (ii) **LI:** the frequencies Im s of the joint eigenvalues of U are ℚ-linearly independent | No operator had zeros as its spectrum. LI is open even assuming RH | `ZerosArePoints₂.zeta` (19008ff): dim E_s = ord_s ξ for a unitary flow U. Simplicity becomes multiplicity one in a unitary representation of Z. With `TheoremB.order/le`, that means mult π ≤ m with HasOrder π m | **Kramers parity lemma.** Let J be antiunitary with J² = −1 and J U_z = U_z J (`star` 19004 with `quaternions` 19011). Then J maps E_s onto E_{s̄}. So E_{1/2} is quaternionic and dim E_{1/2} is even or infinite. Hence ord_{s=1/2} ξ is even. This is elementary, consistent with ζ(1/2) ≈ −1.46 ≠ 0, and falsifiable for any twisted version |
| **U-2** | BSD (rank = order) | A **specialisation map** H1 → E(K) ⊗ ℂ for a classical curve E/K. It must intertwine U with the Hecke/Frobenius action and carry Néron–Tate to `H1.height`. Then eigen_{s=1}(H1_E) = ord_{s=1} L(E,s) would be BSD's rank part | Gross–Zagier and Kolyvagin give rank ≤ 1 only. No mechanism is known for rank ≥ 2 | H1 *is* a Mordell–Weil-type space (parallelogram `height`, CM `turn`), and its spectral identity is stated for ζ. **No relative version H1_E for E/ℚ is in the challenge** | **Hermitian reconstruction.** If cls is additive, satisfies the parallelogram identity with `R.canonical = P + Q + 2Re⟨cls P, cls Q⟩`, and has `turn` (cls Q = i·cls P), then the canonical height is the Hermitian norm of a ℤ[i]-lattice map. This is the Jordan–von Neumann argument: linear algebra, as a check on the H1 axioms |
| **U-3** | Effective abc and Vojta | An **explicit constant** in the height inequality | Baker's method gives exponential bounds; the known effective results are weak | **Negative finding.** S1 is built from ultrafilters (`Index.𝒰`), `Classical.epsilon` (`frob`, `complete`) and `hyperfilter` limits. **Those steps are ineffective by construction.** `HeightedPlaceSystem.liouville` (28007) is the right shape (a sum of local excess ≤ heights) but has no constants. The repo's `AbcConjecture/` (Foundations, NumberFields, Preliminaries, SerreUniformity) is outside the challenge and unaudited. **This door is not opened for effective bounds** | The classical shadow of `liouville`: for α ≠ β in a number field, the product formula Σ_v log\|α−β\|_v = 0 gives Liouville's lower bound log\|α−β\|_∞ ≥ −(h(α)+h(β)+log 2)·[K:ℚ], up to the normalisation chosen. Provable now |
| **U-4** | Number-field transfer of Liu's Whittaker-specialisation theorem (Thm 12.9) | A **vanishing-cycle formalism** on World-sheaves over a Fibre: a ULA notion, φ_f, and a Whittaker functional. Then an analogue of the top-Chern-class annihilation | Geometric-Langlands methods need a curve over a field | gln's `Fibre` (reduction at ω with depth Δ, the limit Δ → 0, `antitone_meet`, `exact_limit`) is the formal analogue of η ⇝ s. ShtukasOverIntegers supplies the analogue of Bun_n. **Nothing analogous to Lemma 10.11 exists** | (a) Lemma 10.4(1) in every characteristic, by the Bruhat argument above. (b) The G3 descent step. (c) e ≠ 0 in ℚ_ℓ for every root system, with the closed form above. (d) The GL_n dictionary pos ⟺ Rees elementary divisors, proved via a common splitting basis and checked numerically. All provable now |
| **U-5** | Fontaine–Mazur and Tate in weight 2 | A map from size-0 Frobenius-fixed elements of the shtuka (`Motive.Fixed`) to **algebraic cycle classes**. `Positive.Motive` is already weight 2 (ρ(F)d(ρ(F)) = p²) | Tate's conjecture for divisors on surfaces over number fields is open in general | S1 gives Rosati positivity (`IsPositive`) for every weight-2 2-adic motive in its sense, and the repo uses S1 for weights {0,1} (`Results/Main.lean:217`). Positivity is one half of a Tate-type argument; the other half, algebraicity, is not supplied | **Rosati witness:** χ_cyc (2-adic) is a `Motive`, and positivity reduces to x² ≥ 0 for "archimedean-small" x. The classical shadow is Weil's positivity of the Rosati trace on End⁰(A). Known, and a useful test case |

**Not opened.**
- Stark, Brumer–Stark and p-adic L-functions. S1 uses ℓ-adic structure on the Galois side only. The World has no p-adic interpolation structure. I found nothing to report.
- A function-field ↔ number-field transfer, in either direction. S1 hard-codes G_ℚ.

---

## 5. SOP-27 recursive "why?" peel: why the World gets around the 𝔽₁ barrier

**Classes:**
- **T1** — a label only;
- **T2** — true only relative to a chosen definition;
- **T3** — true within a stated scope or reading;
- **T4** — certified bedrock, or an explicitly open boundary.

| # | Claim | Why-peel | Class |
|---|---|---|---|
| F1 | In commutative rings, Spec ℤ × Spec ℤ is only Spec ℤ | ℤ is initial in CRing, so ℤ ⊗_ℤ ℤ = ℤ and Spec ℤ is terminal in schemes. No ring base "under ℤ" exists in CRing. This is the 𝔽₁ problem | **T4** |
| F2 | Weil's proof for curves needs C × C | Castelnuovo–Severi (Hodge index) on C × C applied to the graphs of Frobenius^n. Standard | **T4** |
| F3 | The World replaces "ring + ⊗" with "lattice of subobjects with real rank + Perm(ℝ)-sites" | `Lin` (10215), `Ranked` (10387), `Sited` (10569) and `On` (10579), read verbatim | **T4** (what the text says) |
| F4 | On disjoint supports, rank is multiplicative | `Tensor.rk_tens` (10587). `World.deg_tens` and `slopes_tens` (10655) make degree and slopes additive in the same way | **T4** (what the text says) |
| F5 | That multiplicativity **is probabilistic independence** | In S1, `System.events` (27890) realises ranks as **Gaussian measures** and `Exact` (27874) is rk(inl X ⊓ inr Y) = rk X·rk Y, which is P(A∩B) = P(A)P(B). The name "GaussianModel" agrees | **T3** (a reading of correct text) |
| F6 | A self-product C × C exists as "X and a disjoint copy g·X" | Duplication uses perm g with S and g(S) disjoint (`Disjoint S (g '' S)`, 18983 and 37242). `Square` (16152) carries the graphs `tr u` and the diagonal filter `thin`, and κ_v (16978) is the local intersection measure | **T3** (from the definitions; the proofs were not read) |
| F7 | "Modifications at legs are what get around 𝔽₁" | The legs (L-A, L-B) are **outside** the challenge and come later in the construction. The way round is F4–F6. | **T1, false as worded. Retract.** |
| F8 | "𝔽₁ is impossible" | No theorem forbids every substitute. Deninger, Connes–Consani, Borger and Durov each define a different one. What is impossible is the naive fibre product of F1 | **T2** (depends on the definition) |
| F9 | The World is consistent and carries Riemann–Roch plus the Hodge-index inequality | Rests on the kernel checks: 4 of 8 passed, `comparator` and paranoid running at the 06:34 UTC stamp, nothing rejected. `base_exists` and `Integers/Nonvacuity` were not read by hand | **T4 open boundary** |

**Bedrock certificate.** The sidestep is this: instead of a ring tensor product, which collapses over ℤ, take an **independence product of two copies inside one ambient object of continuous rank**. Rank behaves like probability or a von Neumann dimension, and the copies are separated by disjoint site sets. The ultrafilter limits are Łoś-type transfers.
- The certified ingredients are T4: product measure, modular rank functions, and Łoś's theorem.
- That *this particular* ambient object exists consistently, with Riemann–Roch and Hodge index, is the one T4-open boundary. Only the pending `comparator` and paranoid runs settle it.

---

## 6. Hand-off to Astra and Neon: five falsifiable targets

1. **Fusion or no fusion (Neon, reading only).** Does any declaration in `constantterm/gln` compose two `moveLeg`s so that legs collide (a_i = a_j), or restrict a `ShtukaCondition` to coincident legs?
   - **Falsifier:** one such declaration. My claim is that legs never collide (`CanMove` forbids crossing).
   - Method: `gh api` tree of `Results/Clauses/Shtukas`, `GaussianModel/AllRanks/ShtukaField/**` and `ModeratePlaces/**`, then grep for `moveLeg`, `ShtukaCondition` and `FramedDatum`.
2. **Reachability of S3 from the targets (Astra, given an export).** In `Results-solution.ndjson`, is `MainClauses.ShtukasOverIntegers.BandFunction.legs`, `Grand.Sht.leg₂` or `MainClauses.ShtukasOverIntegers.ShtukaCondition` in the dependency closure of the 3,858 targets?
   - **Falsifier:** any of them present. My expectation is that they are absent, or present only through `PhiSimple` and `ShtukaDatumClassOver`.
   - The export is 99.7 GB. A `zstdcat | grep -m1` stream suffices.
3. **Is `LangTheoremOverIntegers` vacuous? (Neon, Lean).** Build an explicit (I, R = ℤ_ℓ, O = ℤ_ℓ, V trivial, g = id, ω) that meets its hypotheses (`Closed`, `partMod` stability) inside the repo's W, or prove none exists.
   - **Falsifier:** a proof that the hypotheses are unsatisfiable. Then that conjunct of `shtukas_definition` is vacuous (Trap A).
4. **Kramers parity, in Lean (Astra).** Prove in Mathlib alone: an antiunitary J with J² = −1 that commutes with a unitary representation U of a group, where pos(z) acts by scalars, makes every eigenspace with real exponent even- or infinite-dimensional.
   - Then derive, from `Results.points_are_zeros_definition` alone, `Even (analyticOrderNatAt completedRiemannZeta (1/2))`.
   - **Falsifier:** the derivation fails because `star` and `quaternions` do not combine as I used them (J from `star` is only norm-nonincreasing; J from `quaternions` is not stated to commute with U).
5. **Liu G2/G4 (Astra, mathematics).** For identity (10.9) in the proof of Theorem 10.13 Step 3 (fulltext 10579–10642), list every complex involved and decide whether each one is ULA **and** relatively perverse over S. That is the hypothesis of the full-faithfulness result Liu cites as [HS23].
   - **Falsifier:** a non-perverse ULA complex whose Hom fails to inject into the η-fibre. That would be a real gap in the transport from characteristic 0 to characteristic p.
   - Also confirm or refute G1 by locating [Hu26c, §9.4].

---

## Limits

- One auditor, reading only. No Lean was run.
- Repo proofs of `base_exists`, `theoremD`, `theoremE` and `isPositive_of` were not read.
- I did not determine whether the S3 definitions are used by any proof. That is target 2.
- The Liu audit covers the statements of §10–12, the Step 2 and Step 3 passages of Theorem 10.13, Lemma 10.4, Lemma 12.7 and the proof of Theorem 12.9. It does not cover the full proofs of Lemmas 10.10 and 10.12.
- The truth of every gln theorem depends on the pending MIT `comparator` and Lean paranoid runs.

**Artifacts in `shtuka_legs_door/`:**
- `fetched_gln/` — 21 repo files;
- `fetched_mit/patch.diff`;
- `fetched_mit/build_panic_lines.txt`;
- `scripts/check_pos_rees.py` — run with `uv run --no-project --with sympy python -I scripts/check_pos_rees.py`.

# VERDICT: SHTUKA_LEGS_CUSTOM_SURROGATE_BOUNDARY_MAPPED
