# Four congruent parts of a regular pentagon

**OpenAI Codex and Cinna Davis**

Every red patch moves together. Turn the whole red set 144° clockwise to obtain the violet set, then reflect both sets across the vertical axis. The four sets fill a regular pentagon exactly.

The first drawing below uses **168 straight interior segments**, down from 208 in the starting diagram and 198 in the earlier simplification. The third has **27 separate interiors per color** and the shortest tile outline of these three by edge count. The minimum number of segments over all possible dissections is open here.

![Three dissections with 168, 170 and 182 straight interior segments. The third has fewer separate regions.](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Comparison.png)

- **Watch the four colors line up.** The [six-second loop](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Four-of-a-kind.gif) uses the 182-cut drawing. Try [slow motion in the player or download the MP4](https://github.com/1337isnot1337/pentagon-dissection/tree/main/animation).
- **Compare the drawings.** The 182-cut drawing has the shortest total seams of seven examples. The 187-cut version has the fewest patches smaller than 1/400 of the pentagon among those seven. Try both in three palettes at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Appearance.md>.
- **Try the construction.** Save the self-contained viewer and open it locally. Select **Move the copies** to see how they fit. <https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/Pentagon.html>
- **Draw it on paper.** The two-page construction starts with four rays from a single point. <https://github.com/1337isnot1337/pentagon-dissection/blob/main/figures/Four-rays.pdf>
- **Trace the templates.** Five printable sheets show the placement marks. <https://github.com/1337isnot1337/pentagon-dissection/blob/main/figures/Tracing-sheets.pdf>

## What counts as simpler?

A straight cut counts once as long as it continues without a gap. A crossing, a junction or a change of neighboring colors does not break it. The five outside edges cost nothing. A **stroke** is one straight segment on a reusable template. Its four placements must stay on the interior cuts and together reproduce all of them.

The last four columns refer to **one color**. The interior count joins cells along shared intervals. The closed count also joins them at single points. Boundary runs merge collinear continuations with the same direction along the same interior component. Convex pieces are the minimum needed to cover this particular color set.

| Layout | Interior cuts | Strokes | Convex pieces | Interior components | Closed components | Boundary runs |
|:--|--:|--:|--:|--:|--:|--:|
| Original | 208 | 62 | 51 | 27 | 14 | 149 |
| Earlier simplification | 198 | 60 | 50 | 30 | 15 | 148 |
| **168** | **168** | **52** | 51 | 36 | 10 | 151 |
| **170** | 170 | 53 | 44 | 31 | 9 | 137 |
| 170b | 170 | **52** | 50 | 35 | 10 | 148 |
| **182** | 182 | 58 | **42** | **27** | 11 | **132** |
| 172 | 172 | 56 | 57 | 40 | 9 | 180 |
| 180 | 180 | 55 | 51 | 31 | 9 | 155 |
| 185 | 185 | 58 | 58 | 46 | 9 | 186 |

For a **single continuous pen path**, try 172. It takes 79 straight moves without retracing, with travel along the outer edges allowed. Layout 180 needs 83 moves under the same rule. A different option, 185, stays on the interior seams and allows retracing. The path and the shortest stroke template can use different lines.

The first ten cuts were saved by exchanging just **four triangles per color**. The same move gives a sharp lower bound for the number of lines needed in a new family of directions. See the before-and-after diagram at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Exchange.md>.

## Can a color have fewer than 27 separate interiors?

**Yes.** A [seven-patch exchange](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Kite.md) gives **26 regions per color**, eight of them smaller than 1/400 of the pentagon. It takes 255 cuts. Keeping the rest of the tile fixed, even arbitrary polygonal changes in those windows [cannot get below 26 regions or eight tiny ones](https://github.com/1337isnot1337/pentagon-dissection/blob/main/KiteLimits.md). At 26 regions, 255 cuts is also optimal within those windows.

![Seven small changes that reduce the number of interior regions from 27 to 26](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Kite-exchange.png)

## Can each color stay connected?

**Only through point contacts.** With any choice of rigid motions, every color has at least two separate interior regions. The [proof](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Interiors.md) counts the angles and then [recognizes four corners](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Corners.md) by their incident edge lengths. It applies to finite polygonal tiles, with no limit on the number of cuts.

When point contacts count, the drawing below gives a connected tile with **327 cuts** and **70 interior regions per color**. With 363 cuts the count drops to **69 regions**. In either drawing any two points of one color can be joined by at most **38 straight segments** in that color.

![A route through the red tile and a drawing with 327 interior cuts](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Path-327.png)

Choose two red cells and step through their contacts in the [offline route viewer](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/Connected.html). The seven variations, source comparison, and path proof are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Connected.md>.

## Start with six pencil lines

![The right half of the pentagon with six lines, then nine color hints, then the completed 168-cut drawing](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Six-lines.png)

Draw the six lines on the left, using the mirror axis as a guide. One vertical line serves both the top and the bottom of the drawing. Erase the stretch QN between them, leaving seven visible marks. Add the nine hints in the middle diagram. For example, **1·3·4** allows red, violet and gold. White space allows all four colors.

Those hints determine the full drawing in 29 passes. In the offline viewer choose **Two-color key** and then **Six lines · 9 color hints**. The A4 sheet is at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/figures/Six-lines.pdf>.

To keep all 13 hints near the top vertex, the earlier seven-line version is at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/figures/Seven-lines.pdf>. That version takes 30 passes.

## A faster way to fill the pattern

![A two-color key at the right shoulder, its reflection with the colors swapped, and the completed four-color drawing](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Thirteen-marks.png)

First group a tile and its rotated copy together as blue. Their reflections are yellow. Mark the blue and yellow portions in the small frame on the right using 13 straight marks and two guides. Reflect the frame and swap blue and yellow.

Take any point away from the boundaries and follow it around the five positions of the rotation. A blue point must belong to a neighboring pair, one point from the tile and the next from its rotated copy. The only possibilities are no blue points, two consecutive blue points, or four blue points. Points outside the pentagon are unavailable. When every remaining possibility agrees on a color, fill it and give its mirror the opposite color. Seven passes finish the drawing. Each blue pair now has a unique first member, so the original tile is determined.

The starting marks encode instructions for filling areas. The 52-stroke template draws the seams directly. All these methods give the same certificate. To work with a single color, the viewer also offers **Fill from a seed**. Six red patches with 22 straight interior marks suffice for 168.

## Check the result

With Python 3.10 or later, run the following in a fresh checkout. The geometry checks use only the standard library.

```sh
git clone https://github.com/1337isnot1337/pentagon-dissection.git "$HOME/pentagon-dissection"
cd "$HOME/pentagon-dissection"
python3 -B exact/verify.py
python3 -B exact/topology.py
python3 -B exact/minimum.py
python3 -B exact/convex_min.py
python3 -B upstream/verify.py exact/prototypes/168.txt
```

To reconstruct 168 from the pentagon alone, use a C++17 compiler with `__int128` support. The constructor takes no certificate or drawing as input.

```sh
mkdir -p build
c++ -std=c++17 -O2 -ftrapv exact/spin.cpp -o build/spin
build/spin --six > build/six.txt
python3 -B exact/verify.py exact/168.json build/six.txt
build/spin --corner > build/168.txt
python3 -B exact/verify.py exact/168.json build/168.txt
build/spin --seven > build/seven.txt
python3 -B exact/verify.py exact/168.json build/seven.txt
```

## What the lower bounds cover

**With arbitrary motions the minimum lies between 19 and 168 straight cuts.** At eighteen cuts, 1,114,151 arrangements pass the direction, contact and signed-length tests. Of these, 1,043,544 force the pentagon to have zero size. The remaining 70,607 force distinct parallel lines to coincide. The [proof and replay](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Wider.md) include the compressed records and an independent check of the line equations.

The [earlier calculation at sixteen cuts](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Seventeen.md) leaves 30 records for the final reflection test. An [extra-line count](https://github.com/1337isnot1337/pentagon-dissection/blob/main/ExtraLines.md) explains why none can give a drawing without a common mirror. An [even-order bound](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Even.md) removes a whole family before either search starts.

**A single mirror exchanging both pairs of colors requires at least 19 cuts.** For a 72° turn, following the lines parallel to the sides gives a short path on a square lattice. For a turn of order twenty, an exact calculation reduces 29,056 possible arrangements of lines to four, all with incompatible lengths. See [the argument for all turns](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Nineteen.md) and [the order-twenty calculation](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Thirteen.md).

The shorter arguments for five and four cuts use the shapes of the regions instead. See <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Five.md> and <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Small.md>.

**With the same four motions, the minimum lies between 66 and 168 straight cuts. A direct template needs between 20 and 52 strokes.** These bounds allow arbitrary cut lines. A different choice of motions could change both minima.

The [66-cut proof](https://github.com/1337isnot1337/pentagon-dissection/blob/main/SixtySix.md) uses two new restrictions on parallel lines. One rules out a group of exactly nine cuts by showing that an irrational rotation would have to preserve a finite pattern of intervals. For drawings using only multiples of 18°, the template bound rises to 21 strokes.

A new family of directions costs at least sixteen cuts. With just one such family, at most one of its rays can leave a point in any given open sector of 18°. This makes it possible to detect the ends of cuts by comparing colors. The count and six proof certificates are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Facing.md>. Run `python3 -B exact/facing.py` and `python3 -B exact/nib.py` to check them.

**If every cut follows one of the ten directions in the drawings, at least [67 cuts are needed](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Side33.md).** Testing for gaps along the same lines improves the [earlier count](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Grow.md) by one. Run `python3 -B exact/side33.py` to check the new certificate.

The earlier arguments for gaps, line labels and angular sectors are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Gaps.md>, <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Residues.md> and <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Sectors.md>.

The underlying ray tests and the argument for other directions are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Rays.md> and <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Directions.md>.

**Every color needs at least eight interior components for these motions.** Seven would give a budget of 26 for changes at the boundary and interior junctions. Keeping track of which samples belong to the same region rules out every case within that budget. The proof is at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Regions.md>. Run `python3 -B exact/weave.py` to check all 35 cases. The [seven-patch construction](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Kite.md) gives an upper bound of 26.

Three shorter arguments give partial bounds. A direct geometric proof gives four at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Components.md>. Testing the order of contacts at 40 sites gives five at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Contacts.md>. Counting junctions at 90 points gives seven at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Euler.md>.

**A connected tile using these same motions needs at least nine interior regions.** More generally, the counts of interior and closed components must add up to at least ten. Count the distinct colors at a junction as well as the changes between sectors. A point contact can connect two regions only by spending some of that difference. The proof and checker are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Pinches.md>.

Folding the pentagon gives a simpler preliminary bound. Three combinations of starting and ending sides are unavoidable, and one example attains exactly three. Another joins 67 interior regions into just two closed components. The folding argument and both drawings are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Bounds.md>.

Holding the motions fixed, we extended the seams from layouts 168, 170, 182, 198 and 208 to full lines. On those **97 interior lines** (102 including the five sides) there are **17,208** possible layouts. Exactly one uses 168 cuts and none uses fewer. The original 91 interior lines give 105 layouts and a minimum of 198.

This leaves open a shorter solution with different lines, with different motions, or both. The certificate format, counting argument and commands for repeating the enumeration are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Methods.md>.

**The 168-cut drawing is locally isolated.** Every sufficiently close, different dissection needs at least **171 cuts on 82 or more lines**, even if the motions can change. Around the 182-cut drawing, the corresponding bounds are **184 cuts and 86 lines**. The proof follows each boundary interval through its four copies. It gives no global minimum. See the [diagram and neighborhood definitions](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Rigidity.md).

## What if the motions change?

**Two colors must be related by a symmetry of the pentagon.** Choose one as the reference and relabel the vertices. The other is its mirror image across a fixed axis or its rotation by 72° or 144° about the center. This reduces the search for new motions to three choices for the second tile. The proof tracks the corners of the convex hull and the directions of edges leaving the outline. <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Shared.md>

**Three colors cannot be related by pentagon symmetries.** The endpoint equations force the fourth tile into one of two impossible positions. This leaves two cases. There may be just one symmetry pair, or there may be two pairs, in which case both use the same mirror. See <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Triple.md> and <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Classes.md>.

**Equal turns force the same mirror.** Compare the two face-up copies, then the two face-down copies. If the two angles agree up to sign, one mirror exchanges both pairs. A proof using horizontal slices works for every odd regular polygon with at least five sides. <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Mirrored.md>

**If the orientations are multiples of 36°, a single mirror exchanges both pairs.** With a pentagon vertex at 1, this means each linear part is a rotation by a multiple of 36°, possibly after reflection across the real axis. Translations are unrestricted. The [endpoint argument](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Kernel.md) extends the [72° result](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Dihedral.md). It leaves only a turn by 72° or 144° in either direction between the pairs.

**At least two of the five corners stay whole.** A color cannot touch both endpoints of a diagonal, even in separate components. That leaves at most eight incidences of colors with the five vertices. The proof uses a graph of fourteen small neighborhoods and a second check on 140 individual points. <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Diameter.md>

**A reflection is necessary.** Four copies moved only by rotations and translations cannot tile the pentagon. The same holds for every regular polygon with an odd number of sides from five onward. The proof allows disconnected parts and arbitrary angles. It compares the endpoints of all the sides, forcing a sum of integers to equal $5/2$ in the pentagon case. <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Reflections.md>

**Every relative orientation is a rational fraction of a turn.** Put the vertices at the fifth roots of unity and take one tile as the reference. All four placements have phases that are roots of unity, even if the reflected copies use different axes. With $M$ cuts, the [common order including the tenth roots](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Linear.md) is at most $10\lfloor (M+5)/5\rfloor$. To improve on 168 cuts the order is at most **340**. This still leaves the translations and the shape to determine. [Proof of rationality](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Orientations.md)

The last case to check was three direct placements and one reflected placement, with two direct copies related by a half-turn. A half-turn forces the other pair to be mirror images across an axis of the pentagon. A new calculation rules out this combination. The two proof files total less than 150 KiB. See <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Mixed.md> and <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Opposite.md>.

**If each pair is exchanged by a reflection, the two mirror lines must coincide.** The shared line is a symmetry axis of the pentagon. After the geometric reductions, the last angles to check are 45° and 60°. The [proof and integer certificates](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Pairing.md) work for any number of cuts.

The [36° and 72° cases](https://github.com/1337isnot1337/pentagon-dissection/blob/main/FiveMirrors.md) would force two colors into a smaller pentagon while the other two fill all four corners off the mirror. For perpendicular axes, [projected endpoints](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Crossed.md) and [a check of 54,239 cases](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Perpendicular.md) exclude even a glide along either axis.

**Two mirror pairs need [at least nineteen cuts](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Nineteen.md).** A 72° turn and an order-twenty turn lead to different counts of parallel lines. At larger odd orders, [seven more lines](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Odd.md) lie outside the directions counted by following the pentagon sides. This raises the bound for order 15 to **25 cuts**.

The turn must be a rational fraction of a full turn. The smaller angle is at most 144°. With fewer than 168 cuts, [signed lengths and corners](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Normals.md) leave 810 angles up to inversion. The [strip argument](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Strips.md) reduces this to 581. The [even-order argument](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Moment.md) removes order 340. The seven extra lines then remove order 95, leaving **501 candidate angles**. At each even order, a cut budget leaves only [finitely many centers](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Offsets.md).

**For a 72° turn, we know exactly which directions work.** After relabeling, the center can lie on the ray at 36° or in the closed sector from 72° to about 85.61°, measured from the mirror. The [angle restriction](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Seventy.md) and [a construction at every angle](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Fan.md) agree.

**A cut budget leaves only finitely many distances from the mirror.** At 167 cuts [the scale tests](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Scales.md) leave at most 25,077 distances. Only 3,255 survive on the isolated ray. In the sector the center can still slide parallel to the mirror. Which distances are attainable remains open.

A single scale works on the isolated ray and across the entire sector. In the [offline viewer](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/Fan.html), slide the center through the sector and drag the magnifier over the seams. This family uses 1,255 to 1,833 cuts. The [earlier interval](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Interval.md) gives a shorter example of how to verify moving coordinates.

**Every 144° turn with two mirror pairs needs [at least 28 cuts](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Shore.md).** Counting lines [gives 22](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Support144.md). A [switch along the mirror](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Nine.md) raises this to 24 and [two crossings](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Switch144.md) to 26. Checking the possible colors near corners, side midpoints and their images rules out 26 and 27 as well. The center must lie on a particular ray, up to relabeling. At 167 cuts, the [arithmetic tests](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Centers.md) leave 146,171 centers. A [width test using a pentagram](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Pentagram.md) leaves 24,775. Using the [five rotations together and counting intersections by direction](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Fivefold.md) reduces that to **14,021**, or **12,662** if the seams use only the ten standard directions. The center of the 168-cut drawing uniquely minimizes the lower bound on reflection steps.

[Four other 144° centers](https://github.com/1337isnot1337/pentagon-dissection/blob/main/Radii.md) now have exact constructions. The simplest of these uses 397 cuts. All four centers lie closer to the middle of the pentagon than the pivot of the 168-cut drawing.

## Where the construction comes from

The starting diagram and its four motions come from dtq1997's polygon dissection project. The upstream verifier and coordinate table are preserved verbatim under their Apache 2.0 license. We regrouped the original template into 51 convex cells for the 208 certificate. The 198 layout uses the same supporting lines. <https://github.com/dtq1997/polygon-dissection/tree/b4cf42126b68741fbbc8308f40350aefddc858c6>

OpenAI Codex implemented the searches and exact checks, generated the layouts and drawings, and wrote the construction notes. Cinna Davis proposed simplifying the diagram and finding a matching lower bound.

Two posts by @aman_gif led us to the cat-state project. Antigravity, prompted and guided by cat-state, found a connected tile with 583 interior components and later reduced that number to 151. We independently checked both constructions and counted 4,204 and 619 interior cuts, respectively. Our first three connected variations start from that tile. The two under 400 cuts use a search for connected sets of cells.

Theorems 2 and 3 of the same project rule out placements using only symmetries of the pentagon and tilings by four convex polygons. Our diagonal argument uses the first observation. Our subdivision search gives a different check of the convex case and also treats multiple components. See <https://github.com/cat-state/pent/blob/07b02046532323e819f6824550a95b96f740164ebcf9af0abfe159313a600a7a/README.md>.

- <https://x.com/aman_gif/status/2137783840764756133>
- <https://x.com/aman_gif/status/2137636761065168934>
- <https://github.com/cat-state/pent/tree/c09924131059a166b34f3b3ec0a70775161a073cbcbaa3a1a072ff7dd4ae54a6>
- <https://github.com/cat-state/pent/tree/6e99a58a2b530220a2090ff0e76f3cf5bb8d43917526af60636f25102a1bffb3>

<details>
<summary>How to cite this work</summary>

If you use this work, please credit **OpenAI Codex and Cinna Davis**, cite <https://itsdavis.com/> and <https://github.com/1337isnot1337/pentagon-dissection>, and link the specific certificate, proof or experiment you used. For the original construction, please credit dtq1997 directly. When author context helps, Cinna's profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
