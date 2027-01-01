# When Do Square Roots over Projective 9-Division Fields Retain Full Degree?

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25144046-blue.svg)](https://doi.org/10.5281/zenodo.25144046) · Originally published 2026-12-13 ([10.5281/zenodo.25144047](https://doi.org/10.5281/zenodo.25144047))

Tavis Rudd · Working notes · December 2026

[Read the paper (PDF)](https://tavisrudd.github.io/projective-nine-signs/main.pdf) · [Visual guide](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf) · [Source](main.tex) · [Geometric argument](geometry.tex) · [Build](#build)

Take the twelve roots of $x^3(x^3-24)^3=j(x^3-27)$ and form their
splitting field over the rationals. At each root adjoin a square root of

$$
(x^2+x+1)(x^2+bx+b^2).
$$

The roots come in four triples. Within each triple the three values
multiply to a square, so two choices of sign suffice. That leaves
eight independent choices at most, for a relative degree of at most 256.

Change a single mark and the exceptions look quite different.

| Mark | As the rational parameter $j$ varies |
|---|---|
| $b=2$ | The degree drops to 128 or less infinitely often. |
| $b=-1$ | The degree is 256 outside a finite set. |

A rational root where the product is a square accounts for the first
answer. For the second we have to rule out infinitely many relations
among radicals at roots that need never be rational individually.

## Visual companion

[**Square classes constrain signs over projective 9-division fields**](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf)

One rational square can cut the degree in half. But a relation among
several roots could do the same thing, even if none of them is rational.
The guide follows that possibility to a curve where four choices of
signs share just enough information to settle the question.

[![Cover. Four triples of signs with one sign fixed.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="150" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="150" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="150" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="150" alt="Go to proof plate 4"></a>
<a href="https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=6"><img src="visual_proof/pages/page-6.png" width="150" alt="Go to proof plate 5"></a>
</p>

<details>
<summary><strong>Show or hide all 5 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. Each triple admits four even sign changes, giving at most 256 patterns.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. At the rational root −48/35, two squares force one sign to stay fixed.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. Cancelling shared factors exposes a pair and gives a double cover of genus one.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. Each oriented choice agrees once with each other choice in its fibre.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=5)

<a id="proof-plate-5" name="proof-plate-5"></a><a name="user-content-proof-plate-5"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 5. Changing the last mark from 2 to −1 changes the answer while preserving the pattern of dots.](visual_proof/pages/page-6.png)](https://tavisrudd.github.io/projective-nine-signs/visual_proof/signs-guide.pdf#page=6)

</details>

## Which products work?

Choose nonzero rational marks with distinct finite images under the
displayed map to $j$, avoiding 0 and 1728. Form products of the
quadratics $x^2+ax+a^2$ for those marks. Multiply any selection of
the products and cancel squares. Theorem 1.1 gives two tests for
maximal relative degree outside finitely many rational specializations.

- No selection may leave a single quadratic.
- Whenever two survive, their marks must have ratio $-1$, $-3$ or $-1/3$.

For positive marks the test reduces to minimum distance at least three
in a binary code. The paper explains how this distance controls the
genus of the curves detecting a loss of degree. The finiteness proof
does not list the exceptional parameters.

## Build

With GNU Make and Nix flakes enabled, run `make check` to rebuild
the paper and visual guide in empty directories and compare both PDFs
and all six page images byte for byte. Use `make update` to regenerate
them after changing the source.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *When Do Square Roots over Projective 9-Division Fields Retain Full Degree?*, working notes, December 2026, DOI [10.5281/zenodo.25144046](https://doi.org/10.5281/zenodo.25144046).

## License

Creative Commons Attribution 4.0 International. [License text](LICENSE)
