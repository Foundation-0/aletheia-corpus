# Illustration source and layout

The [finished triptych](../assets/watch-triptych.png) is a static drawing generated with the built-in image generation tool. The second pass used the first drawing as a visual reference. The [layout script](../scripts/roadmap.py) adds all equations, labels, timing marks, watch dial and typography, so these can be edited independently of the portraits.

## Rebuild the wide README figure

The [banner layout](../assets/murph-banner.svg) places the unchanged triptych beside the two submission times. Keep the SVG next to `watch-triptych.png` for local rendering. The README uses the [standalone PNG](../assets/murph-banner.png) so it needs no external fonts or linked artwork to display. With librsvg and the fonts below, run this from the project root.

~~~sh
rsvg-convert -w 2700 -o assets/murph-banner.png assets/murph-banner.svg
~~~

## Rebuild the full roadmap

Use Python 3 with ReportLab and Poppler's `pdftoppm`. The script uses the static TrueType versions of Source Sans 3 (regular, semibold and bold), Source Serif 4 (regular, italic and semibold), and Roboto Mono (medium). Set `MURPH_FONTS` to their directory if necessary and run `python3 scripts/roadmap.py` in the project root. The outputs are the [11 × 17 inch PDF](../output/pdf/murph-roadmap.pdf) and [PNG](../assets/murph-roadmap.png).

## First drawing

A wide 3:1 horizontal triptych illustration for a mathematics article inspired by Interstellar. Pure artwork, NO text, no titles, no labels, no diagrams, no typography, no logos. Three adjacent equally wide portrait panels, touching edge to edge, one subject per third, each subject centered in its own third. One panoramic screenprint with continuous very dark midnight blue ink shadows, soft ivory highlights, sparse burnt amber edge lighting, visible grain, elegant engraved crosshatching with broad painted shadow shapes, beautiful, cinematic but graphic and restrained. Across the top and bottom edges the artwork falls into the same deep night blue. Left third: adult Murph Cooper from Interstellar, thoughtful red-haired mathematician with loosely tied hair, three-quarter profile facing right, her eyes lowered to a small analog wristwatch she holds, glints of amber lamplight on her face, dark chalkboard behind. Middle third: TARS from Interstellar shown as a clearly recognizable solid tall rectangular monolithic steel slab with four flat vertical interlocking rectangular sections, two tiny recessed horizontal lit data panels near the top, no head, no face, viewed at a slight angle against a quiet star field, subtle blue glints. Right third: Joseph Cooper from Interstellar in an ivory expedition spacesuit and round space helmet, visible thoughtful face through visor in three-quarter profile facing left, reflected starlight. Compose as a new editorial illustration of the three minds reasoning in separate places. All three subjects the same visual weight, fully distinct subjects. Keep the faces in the middle height of the image and large enough to read. No black hole or planets, no other people, no border.

## Final drawing

Edit the supplied illustration. Keep the same exact panoramic 3:1 aspect ratio, the same three equally wide touching panels with faces centered in their thirds, the same left-to-right order and compositions, and the same deep midnight navy, copper, warm amber and ivory palette. Redraw this triptych just a little more cartoon-like, like a sophisticated hand-inked graphic novel with a subtle animated-feature illustration style. Make the change visibly noticeable. Use confident fluid dark contour lines, large simplified planes of color, two or three clean cel-shaded shadow tones on faces, expressive slightly larger eyes, a few graphic locks of hair instead of individual strands, reduced skin texture and wrinkles, less crosshatching. Both characters are adults, appealing, thoughtful and quietly emotional. Preserve the identity of adult Murph holding a small readable analog field watch in the left third, the iconic standing four-part slab robot TARS with tiny displays and no head in the middle third, and astronaut Cooper in his white helmet looking left in the right third. A stylized starry background. Keep the brushwork of an artist and a lightly printed texture, no photorealism or 3D. Full bleed across the artwork, edge to edge. No typography, no labels, no watermarks or graphic arrows.

