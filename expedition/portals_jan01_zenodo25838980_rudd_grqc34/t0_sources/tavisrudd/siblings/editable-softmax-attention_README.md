# Sharp State Complexity of Editable Softmax Attention

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25467633-blue.svg)](https://doi.org/10.5281/zenodo.25467633) · Originally published 2026-12-21 ([10.5281/zenodo.25467634](https://doi.org/10.5281/zenodo.25467634))

Tavis Rudd · December 2026

[Manuscript (PDF)](https://tavisrudd.github.io/editable-softmax-attention/main.pdf) · [Visual guide (PDF)](https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf) · [TeX source](main.tex) · [Build](#building-the-paper)

## Overview

Two stores can give the same answer to every query. Replace one
record they share and the answers can separate. How much must a
streaming algorithm remember about records that seem interchangeable
today? The answer depends on whether the store has room for one more
record before anything is deleted.

## Visual companion

A full store has no room for a probe until a deletion makes space.
The key supplied with that deletion helps the decoder. It also lets
us construct two histories that must respond to the same edit.
The plates follow both uses of the key, then show how the two costs
combine and where the scalar precision cost stops growing.

[![Cover. What must survive a deletion? Two pairs give the same answers until one value changes.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="150" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="150" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="150" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="150" alt="Go to proof plate 4"></a>
</p>

<details>
<summary><strong>Show or hide all 4 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. Replacing the shared zero pair separates two translated stores at every positive query.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. A supplied deletion key and a color recover the missing translation of a full store.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. Canceling shared histogram packets exposes the residual counts or leaves the precision blocks alone.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. For scalar keys, half the threshold costs three quarters of the limiting precision budget.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/editable-softmax-attention/visual_proof/editable-guide.pdf#page=5)

</details>

## Verification

The [statement records](verification/claims.json) describe the proof
dependencies and imported results. No statement has a Lean proof here.
The metadata check verifies the records against the text.

## Building the paper

With Nix and Make, run `make check` to check the manuscript and
statement records and `make -C visual_proof check` to reproduce the
guide and page images. Use `make update` and `make -C visual_proof update`
to refresh those files.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *Sharp State Complexity of Editable Softmax Attention*, December 2026, DOI [10.5281/zenodo.25467633](https://doi.org/10.5281/zenodo.25467633).

## License

Creative Commons Attribution 4.0 International. [License text](LICENSE)
