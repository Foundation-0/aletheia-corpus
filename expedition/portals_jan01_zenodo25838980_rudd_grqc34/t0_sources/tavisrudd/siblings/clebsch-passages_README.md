# The Clebsch Cubic: Hitchin's Icosahedral Double Cover and Conference-Matrix Rigidity

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.21682515-blue.svg)](https://doi.org/10.5281/zenodo.21682515) · Originally published 2026-07-29 ([10.5281/zenodo.21682516](https://doi.org/10.5281/zenodo.21682516))

[Read the paper (PDF).](https://tavisrudd.github.io/clebsch-passages/clebsch_passages.pdf) · [Visual companion (PDF)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf)

The rational twist in Hitchin's double cover of the projective space of
harmonic cubics is a discriminant rather than a fitted constant: the two
conjugate Clebsch charts meet in a nonsplit two-branch singularity whose
residue-field pinching has square class [5].  A paper-local
ramification-cycle calculation identifies Hitchin's real sextic boundary as
the reduced branch divisor, and the cover's function field is
ℚ(𝐏(H))(√(5J₀)).  The fibre over [xyz] evaluates
that class; after fixing the marking datum, its two deck choices correspond to
the marked conference pairs (C, Z) and (−C, −Z), where C² = 5I.

The resulting signed triangle-product cubic is simultaneously the diagonal
of the middle exterior power, a commutator Pfaffian, and an oriented
spectral-block determinant.  For a real symmetric zero-diagonal matrix with
nonzero off-diagonal entries, nonzero proportionality of its commutator
Pfaffian to its triangle cubic forces n = 6 and A² = λI; in the
equal-modulus case this identifies the pentagon conference class.  Its outer
translates are Joubert coordinates on the Segre cubic, while centered squares
give the Segre–Igusa polar map.  For every symmetric conference matrix the
balanced exchange spectrum is the squared singular spectrum of its cut block,
and cut-independence singles out order six.  Independently of this order-six
model, the single bit recording whether each four-set is aligned reconstructs
every two-graph from seven vertices onward up to complement, and seven is
sharp.  For conference matrices, the determinant-(−3) four-blocks
therefore recover the signing up to switching and global negation.  With the
same marking, the Petersen eigenspace embeds as the Clebsch four-space in
degree-six zonal harmonics.

The fixed-icosahedron Clebsch charts in the first theorem are conjugate
charts over `Q(sqrt(5))`; they are not presented as rational subspaces of
the standard rational harmonic space.

## Visual companion

The conjugate configurations, triangle cubic and switching rigidity. Read the [print guide](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf).

[![Cover. Two conjugate icosahedral configurations associated with one cubic.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="128" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="128" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="128" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="128" alt="Go to proof plate 4"></a>
<a href="https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=6"><img src="visual_proof/pages/page-6.png" width="128" alt="Go to proof plate 5"></a>
<a href="https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=7"><img src="visual_proof/pages/page-7.png" width="128" alt="Go to proof plate 6"></a>
</p>

<details>
<summary><strong>Show or hide all 6 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. Six axes give two conjugate icosahedral configurations.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. A two-sheeted cover illustrates why branch data alone does not fix a square class.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. Triangle products appear in the Pfaffian of a skew commutator.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. Vertex sign switches preserve all triangle products.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=5)

<a id="proof-plate-5" name="proof-plate-5"></a><a name="user-content-proof-plate-5"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 5. An aligned four-set reduces outside vertices to sign cuts.](visual_proof/pages/page-6.png)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=6)

<a id="proof-plate-6" name="proof-plate-6"></a><a name="user-content-proof-plate-6"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 6. Three outside vertices force rigidity; six vertices admit a counterexample.](visual_proof/pages/page-7.png)](https://tavisrudd.github.io/clebsch-passages/visual_proof/guide.pdf#page=7)

</details>

## Source

- `clebsch_passages.tex`: manuscript driver.
- `sections/`: one file for each mathematical stage.
- `ARTIFACT.md`: stable artifact description and trust boundary.
- `release_files.json`: public packaging allowlist.
- `verification/trust_manifest.json`: claim/evidence/status ledger.
- `verification/statement_identity.json`: frozen theorem surface.
- `verification/verify_release.py`: aggregate release gate.

Build from this directory:

```text
make -B
```

Check the manuscript and complete trust surface:

```text
python3 verification/verify_release.py
```

The mod-11 assertion concerns the displayed incidence fibre over [xyz] and its
integral exchanger.  It does not assert that the full geometric incidence
comparison has good reduction at 11.

## Clebsch: Rigidity from Sparse Shadows

This is Paper III of the six-paper series *Clebsch: Rigidity from Sparse Shadows*. The order is expository: each paper is logically independent of the others.

- **I.** [*Reconstructing the Clebsch Code from Its Deep-Hole Syndrome Locus*](https://github.com/tavisrudd/clebsch-rigidity)
- **II.** [*Quadratic Trade Rigidity and Cubic Orientation in Conic Matching Quotients*](https://github.com/tavisrudd/clebsch-factorization)
- **III.** *The Clebsch Cubic: Hitchin's Icosahedral Double Cover and Conference-Matrix Rigidity* (this paper)
- **IV.** [*Reconstructing PG(2,13), Its Conic, and Polarity from the Minimum Words of a Binary Conic Code*](https://github.com/tavisrudd/q13-passant-code)
- **V.** [*Chordal and Conference Cubics: Golden Frame Determinants of the Icosahedral Pencil*](https://github.com/tavisrudd/chordal-conference-reconstruction)
- **VI.** [*Equivariant Pfaffian Presentations of the Icosahedral Cubic Pencil*](https://github.com/tavisrudd/icosahedral-cubic-pencil)

Related unnumbered companions: [*Exact Transversal Logical Groups of Quantum MDS–CSS Codes*](https://github.com/tavisrudd/mds-css-transversal-groups) and [*Balanced Cuts of Conference Matrices: Squared-Spectrum Rigidity and Hermitian Holonomy*](https://github.com/tavisrudd/conference-cut-spectra).

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted
with proof exploration, literature research, symbolic and finite computation,
code and formal-proof development, verification, and manuscript drafting and
revision. The author checked the resulting arguments, computations, code, and
cited sources, reviewed and edited all AI-assisted material, and assumes
responsibility for all content.
