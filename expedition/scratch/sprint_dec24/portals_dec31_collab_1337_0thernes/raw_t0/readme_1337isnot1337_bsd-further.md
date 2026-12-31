# bsd-further

**Our goal is to simplify the mathematics in OpenAI’s Lean proof of the weak Birch and Swinnerton-Dyer conjecture over ℚ.** We want readers to see why the proof works. A longer proof can be an improvement if it makes a key idea easier to follow.

Please avoid code golf. Keep helpful intermediate lemmas and explanations, even when a dense tactic sequence would take fewer lines.

[Try a first issue](https://github.com/1337isnot1337/bsd-further/issues?q=is%3Aissue%20state%3Aopen%20label%3A%22good%20first%20issue%22) · [Build one module](CONTRIBUTING.md#check-one-change) · [See open PRs](https://github.com/1337isnot1337/bsd-further/pulls)

Lean 4.34.1 checked `WeierstrassCurve.Affine.Rat.weakBSD` at <https://github.com/1337isnot1337/bsd-further/commit/57e257b6d77deaaf864be683a97957916953ebb5>. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The axiom scan covered all 13,268 project modules. Comparator matched the solution to the challenge using Lean’s built-in kernel. See [verification details](https://github.com/1337isnot1337/bsd-further/blob/main/STATUS.md#verification-boundary).

For an elliptic curve over the rationals, the target is that the order of vanishing of its Hasse–Weil L-function at 1 equals the rank of its rational points. The [theorem](OAI/NumberTheory/BSD/WeakBSD.lean) keeps the original name, statement and [comparator challenge](ComparatorChallenges/BSD.lean).

## Strong BSD

OpenAI’s [December 25, 2026 release](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) gives the first nonzero Taylor coefficient in every rank for elliptic curves over ℚ and, more generally, abelian varieties over number fields. The [family 387 guide](strong-bsd/OPENAI-387.md) explains a second route to rank equality and what the formula implies for [our calculations](strong-bsd/).

A [separate Lake project](https://github.com/1337isnot1337/bsd-further/tree/main/strong-bsd/lean) contains all eleven solutions and their dependencies. We built the proofs, checked the axioms of all eleven theorems and compared the structure of their statements with the compiled references. See the [build instructions](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/lean/README.md#build-and-check) and [scope of verification](https://github.com/1337isnot1337/bsd-further/blob/main/strong-bsd/OPENAI-387.md#what-we-checked). The root project and the counts below cover weak BSD (family 386).

## Measuring progress

We hope simpler arguments will eventually reduce the size of the proof by 90% (stretch goal). That goal applies to the project as a whole. We judge each change by what it makes simpler or clearer.

At <https://github.com/1337isnot1337/bsd-further/commit/57e257b6d77deaaf864be683a97957916953ebb5>, the proof uses **1,426 fewer project modules (9.70%)** and 342,326 fewer lines (16.39%) than the original.

| Reachable Lean source | Modules | Lines |
| --- | ---: | ---: |
| OpenAI Math result 386 | 14,694 | 2,088,968 |
| bsd-further | 13,268 | 1,746,642 |

We count every local module the theorem imports, directly or indirectly. The line count includes comments and blank lines. Mathlib and the test suite are excluded. Moving code between files or reformatting it can change either count without simplifying a proof. The examples below show which arguments changed.

Before [Jack McCarthy’s formatting change](https://github.com/1337isnot1337/bsd-further/pull/224), the proof had [1,833,218 lines](https://github.com/1337isnot1337/bsd-further/commit/814c1991eb3c98cd75f0dce2cfbd8e0ee84b62e4), a 12.24% reduction. The change added 3,933 lines of source notices and 4,444 lines through layout changes across 6,376 files. The table includes both.

## Shorter arguments

OpenAI Codex and Cinna Davis contributed the original examples from volumes through prime densities. Each example links to the change that introduced it.

* [Volumes](OAI/NumberTheory/HeckeWeil/T/Volume/Law.lean). [For the trivial absolute value](https://github.com/1337isnot1337/bsd-further/commit/4e89bc21f9dc1b2d7eb1f1feb4f236345b9d355d), applying a matrix cannot increase the price used to compute volume. If the matrix is invertible, its inverse gives the reverse inequality. This proves invariance without a determinant calculation.
* [Shifted crossing](https://github.com/1337isnot1337/bsd-further/blob/ed1c6ebcbbf3082908fa1c0c28edefd5b9f7367a/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean#L98). Almantas Zemblys and OpenAI Codex [used one determinant for both cuts](https://github.com/1337isnot1337/bsd-further/pull/721). Exchanging two points turns the high coefficients for one cut into the low coefficients for the other, up to a sign. This replaces the [original Wick expansion](https://github.com/1337isnot1337/bsd-further/commit/7eb93fbea0ed5d01a2831d43be6b562da9d89ce4) and [Mack Ianni’s revision using common matchings](https://github.com/1337isnot1337/bsd-further/pull/699).
* [Choosing the lanes](OAI/NumberTheory/BSD/RADCOM/C13/BuildMix/SeedProof.lean). The spectrum [realizes the prescribed vectors directly](https://github.com/1337isnot1337/bsd-further/commit/9c821f067a021a78efcc7958509daad409db5439) on each lane. The translation proof only needs their values and support, so we can skip the coordinate changes that identified lanes on the same axis.
* [Nonvanishing](OAI/NumberTheory/BSD/RADCOM/C09/Energy/Nonvanishing.lean). We [average over Gaussian directions](OAI/NumberTheory/BSD/RADCOM/C09/Energy/ClippedControl.lean) to bound a weighted sum over primes. [Clipping the projections](https://github.com/1337isnot1337/bsd-further/commit/e93b690f2e7b38eda09bdcb50ba5d7bd5bb2d7e7) keeps each term small. A single tail estimate controls the error as the clipping thresholds grow. The resulting uniform bound works for both rank arguments.
* [Euclidean distances](OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Square.lean). The old proof built a plane before starting induction on dimension. The [induction step](OAI/NumberTheory/HeckeWeil/Flats/Proof.lean) works in dimension one. A pigeonhole argument gives a segment of positive length, and limits of rescaled segments give a line. The [change to the induction](https://github.com/1337isnot1337/bsd-further/commit/12c50e922278486a16da6b0b83c7e1aecce4e3c7) added one line overall. The [direct construction of the line](https://github.com/1337isnot1337/bsd-further/commit/068b9e9836edc04bdf0e42f6e66f84a8e68de861) then removed 77 modules and 25,196 lines.
* [Euler factors](OAI/NumberTheory/BSD/AtlasEuler.lean). The modular form already supplies the local polynomials. [Comparing coefficients at prime powers](https://github.com/1337isnot1337/bsd-further/commit/bd014df0e87271a08cee048e58d7f6e991a250af) and using multiplicativity gives the full L-series identity.
* [Prime densities](OAI/NumberTheory/BSD/RADCOM/ST/ChebotProof.lean). The modularity argument counts primes for certain cyclic subgroups. [Adding a cyclotomic coordinate](https://github.com/1337isnot1337/bsd-further/commit/0fc8dbb66238908f46ab5f22cb07c0408f414ce2) modulo a power of two leaves at most one uncontrolled lift in each fiber. The fibers grow without bound, so that exception disappears from the density estimate.

* [Directional derivatives](OAI/NumberTheory/BSD/RADCOM/C06/EPoly/Line.lean). In [PR #187](https://github.com/1337isnot1337/bsd-further/pull/187), Ricardo Pinho (rpinho) simplified the proof that directional derivatives commute. Their commutator is a derivation, so it suffices to check linear generators. On each generator the first derivative is constant, so both orders give zero.
* [Harmonic numbers](OAI/NumberTheory/RankCircuits/Analytic/Zeta/Arch.lean). In [PR #205](https://github.com/1337isnot1337/bsd-further/pull/205), EpsilonPhoenix replaced a separate definition of harmonic numbers and an induction on the digamma function with Mathlib’s `harmonic` and `Complex.digamma_nat_add_one`.
* [Gram matrices](OAI/NumberTheory/RankCircuits/LT/Arch/Triangle.lean). In [PR #208](https://github.com/1337isnot1337/bsd-further/pull/208), Rudy Alvarez (rudygt) shortened the last step of a matrix equality. Three entries already agree, and the determinant fixes the fourth because the lower right entry is nonzero. [The commit](https://github.com/1337isnot1337/bsd-further/commit/5e86e823baa73a1094b0106605105abe70e134af) credits Claude Opus 4.8 as a coauthor.
* [Quadratic functions](OAI/NumberTheory/RankCircuits/EC/Quadratic.lean). In [PR #215](https://github.com/1337isnot1337/bsd-further/pull/215), EpsilonPhoenix removed a second induction on multiples of a point. The [parallelogram law](OAI/NumberTheory/BSD/RADCOM/C11/Spectrum/Para.lean) already gives `f (n • x) = n² * f x`. Taking `n = 2` gives the doubling formula.
* [Local models](OAI/NumberTheory/RankCircuits/XL/Fiber/Glacier/Basin.lean). [Teran Upchurch](https://github.com/1337isnot1337/bsd-further/pull/219) brought the local model lemmas together with the proof that uses them. [Cinna Davis](https://github.com/1337isnot1337/bsd-further/pull/222) then shortened the quadratic relation. The Frobenius difference already has zero residue, so taking `m = 1` leaves just the factor `q`.
* [Power series](OAI/NumberTheory/RankCircuits/XL/GK/Ink.lean). In [PR #228](https://github.com/1337isnot1337/bsd-further/pull/228), Rudy Alvarez (rudygt) used one divisibility argument twice. For complex power series, if `X ≠ 0` and `X^p = Y^p * Z` for a positive integer `p`, then `Y` divides `X` and the quotient has `p`th power `Z`. [The commit](https://github.com/1337isnot1337/bsd-further/commit/40102b9d81280b657f5860820d1d268f666e7195) credits Claude Opus 5.5 as a coauthor.
* [Quotients](OAI/NumberTheory/HeckeWeil/Flats/Oom/Arithmetic.lean). [Adrián Vázquez](https://github.com/1337isnot1337/bsd-further/pull/231) used the defining bound on integer division to show that `x < (x / n + 1) * n` when `n > 0`. In [a separate proof](https://github.com/1337isnot1337/bsd-further/pull/232), Rudy Alvarez and [Claude Opus 5.5](https://github.com/1337isnot1337/bsd-further/commit/60c4e4325559f5ea95dd496a3bc2ddcd02806697) showed that each of the three values `0`, `1` and `-1` lies on [the grid](OAI/NumberTheory/EllipticRank/XTR/Music/Grid.lean). They divided by the step size once after all three cases.
* [Exponential estimates](OAI/NumberTheory/ShaFiniteness/Base.lean). [Teran Upchurch](https://github.com/1337isnot1337/bsd-further/pull/358) proved $P^k ≤ \exp P$ for $k ≤ 10^{40}$ under the size assumptions in `ShaFiniteness`. One term of the exponential series suffices.
* [The swing game](OAI/NumberTheory/BSD/RADCOM/C05/Swing/Game.lean). Adrián Vázquez [reused the Darboux subdivision proof](https://github.com/1337isnot1337/bsd-further/pull/364) to bound the error in the release estimate. This replaces a separate induction over dyadic intervals.
* [Shared costs](OAI/NumberTheory/RankCircuits/Config/Cost.lean). In [PR #4](https://github.com/1337isnot1337/bsd-further/pull/4), OpenAI Codex and Cinna Davis showed that the upper rank bound can use the lower bound’s definitions of configurations and prices. Both arguments now use the same rules for combining configurations and computing their cost.
* [Rectangle](OAI/NumberTheory/RankCircuits/Rectangle/Install/Bind.lean). Teran Upchurch [brought each construction together with the lemmas it uses](https://github.com/1337isnot1337/bsd-further/pull/234) after [removing 33 unused lemmas](https://github.com/1337isnot1337/bsd-further/pull/233). In the [follow-up](https://github.com/1337isnot1337/bsd-further/pull/241), OpenAI Codex and Cinna Davis proved the count on a finite stamp before passing to the nonstandard model. For the map from a hull to itself, a right inverse alone gives bijectivity.
* [Reading an encoded label](OAI/NumberTheory/BSD/RADCOM/C02/Book/Reading.lean). In [PR #235](https://github.com/1337isnot1337/bsd-further/pull/235), aggie7375 used the opposite label on the same page to prove the reading estimate. The proof no longer needs seven laws about the encoding.
* [Bounded scores](OAI/NumberTheory/BSD/RADCOM/C05/Frames/Score.lean). In [PR #236](https://github.com/1337isnot1337/bsd-further/pull/236), aggie7375 also obtained approximate centrality directly. If the gap stayed positive, repeated gains of a fixed size would exceed the score bound.
* [One model for both bounds](OAI/NumberTheory/BSD/WeakBSD.lean). In [PR #245](https://github.com/1337isnot1337/bsd-further/pull/245), OpenAI Codex and Cinna Davis chose a single short Weierstrass equation. Both inequalities now use the same estimates on its prime traces, so the proof transports the rank just once.
* [A finite grid](OAI/NumberTheory/RankCircuits/Window/End/Large.lean). In [PR #254](https://github.com/1337isnot1337/bsd-further/pull/254), OpenAI Codex and Cinna Davis replaced random sampling from an exponential distribution with a finite average. As the right point moves through a block, each intermediate value appears once with each sign. Only the two boundary values remain.
* [Weighted costs](OAI/NumberTheory/RankCircuits/Mac/Takeoff.lean). In [PR #251](https://github.com/1337isnot1337/bsd-further/pull/251), OpenAI Codex and Cinna Davis replaced a minimax argument with a separate estimate for each quantity of interest. For example, adding a multiple of the squared distance to the cost gives a bound on how far the two minimizing points can move apart.
* [Shear elimination](OAI/NumberTheory/HeckeWeil/G/Copies.lean). In [PR #262](https://github.com/1337isnot1337/bsd-further/pull/262), Mack Ianni (mack-dot) used an order isomorphism that fixes one pair and swaps the entries of a sheared pair. This reduces the key intersection to a meet of ordered pairs.
* [Secant bounds](OAI/NumberTheory/BSD/RADCOM/Midpoint.lean). In [PR #263](https://github.com/1337isnot1337/bsd-further/pull/263), OpenAI Codex and Cinna Davis applied one supremum argument to four doubling estimates. Subtracting the chord from a bounded midpoint-convex function gives another use of the same argument, with no continuity assumption.
* [Commuting projections](OAI/NumberTheory/BSD/RADCOM/C03/Lit/Comp.lean). In [PR #291](https://github.com/1337isnot1337/bsd-further/pull/291), [aggie7375](https://github.com/aggie7375) replaced 63 uses of a diagram tactic with direct proofs. For example, two commuting projections with the same image agree because each fixes the image of the other. Removing the tactic and its supporting lemmas saved 2,936 lines.
* [Event charts](OAI/NumberTheory/BSD/RADCOM/C04/Jet/Chart.lean). In [PR #293](https://github.com/1337isnot1337/bsd-further/pull/293), Mack Ianni (mack-dot) replaced an appeal to Zorn’s lemma with a direct construction. Keep a pair if every good family has a good extension containing it. Extending twice puts two such pairs in a common family, which also contains their join and meet.

## Contributors

This is a shared effort. Thank you to everyone who has sent a pull request, listed by first contribution:

[aggie7375](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Aaggie7375) · [EpsilonPhoenix](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3AEpsilonPhoenix) · [ahrazzle](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Aahrazzle) · [AntDX316](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3AAntDX316) · [TeranUpchurch](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3ATeranUpchurch) · [aksbhaskar](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Aaksbhaskar) · [kdreagle](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Akdreagle) · [orda-aska](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Aorda-aska) · [kian1s](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Akian1s) · [ChaloupeMusic](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3AChaloupeMusic) · [aadrianvv](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Aaadrianvv) · [trentmeta](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Atrentmeta) · [555tery](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3A555tery) · [Deicyde](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3ADeicyde) · [rpinho](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Arpinho) · [rudygt](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Arudygt) · [Mack Ianni (mack-dot)](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Amack-dot) · [vjeux](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Avjeux) · [k-irona](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Ak-irona) · [mettavector](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Amettavector) · [Theo7c](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3ATheo7c) · [rEphEOn](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3ArEphEOn) · [victorvianna](https://github.com/1337isnot1337/bsd-further/pulls?q=is%3Apr+author%3Avictorvianna)

Each name links to that person's pull requests. To join in, see [CONTRIBUTING.md](CONTRIBUTING.md).

## Reproduce the count

With Lean 4.34.1 installed, run the following from the repository root. The counter uses Lean’s import parser and needs no Mathlib build.

```sh
lean --run checks/Closure.lean
```

The [original subset](https://github.com/1337isnot1337/bsd-further/tree/8ba50cc1611ea809033a20e2b382a9972ad6be52) comes from [OpenAI Math result 386](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md). OpenAI and the original contributors wrote the upstream formalization. OpenAI Codex and the [contributors](#contributors) worked to shorten the proof. The Lean source is distributed under [Apache 2.0](LICENSE).

<details>
<summary>Citation</summary>

If you use a specific improvement, credit its author or coauthors by name and cite the pull request or commit that introduced it. See the [credits for individual improvements](STATUS.md#credits-for-individual-improvements) for names and pull requests.

For a research note or computation, credit its authors and cite the exact version you used. For the strong BSD proofs, credit OpenAI and cite [OpenAI Math family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md). For the separate Lake project and its checks, credit OpenAI Codex and Cinna Davis and cite [PR #1196](https://github.com/1337isnot1337/bsd-further/pull/1196).

For the project as a whole, please credit OpenAI Codex and Cinna Davis. Cite https://itsdavis.com/ and the revision you used from https://github.com/1337isnot1337/bsd-further.

For the weak BSD proof, credit OpenAI and the original contributors at https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md. For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
