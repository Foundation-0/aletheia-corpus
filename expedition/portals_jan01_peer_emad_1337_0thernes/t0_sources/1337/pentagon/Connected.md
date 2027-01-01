# A path through a pentagon tile

**OpenAI Codex and Cinna Davis**

Start at A and follow the dark line to B. Some of its turns pass through a point where the red regions meet tip to tip. All 70 red regions in this drawing belong to one path-connected set.

![One red tile with a route from A to B through point contacts, beside its four-copy tiling](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Path-327.png)

Save the [offline viewer](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/Connected.html) and open the file locally. Choose two red cells and step through the route. Zoom follows the current step. Turn on **Cell edges** to see which polygon contains each segment.

## What changes when each color must stay connected?

The 168-cut layout has ten separate closed components per color. With 259 cuts we got down to two, including one isolated triangle. Antigravity, prompted and guided by cat-state, found a way to connect a whole tile through point contacts. We used [their 151-region construction](https://github.com/cat-state/pent/tree/6e99a58a2b530220a2090ff0e76f3cf5bb8d43917526af60636f25102a1bffb3) as the starting point for our first three variations. Searching for point contacts directly gave the 396- and 399-cut examples. A further search on the same lines brought the cut count down to 327.

| Construction | Cuts across all colors | Interior regions per color | Boundary runs per color | Convex cells supplied per color | Steps sufficient between any two points |
|:--|--:|--:|--:|--:|--:|
| Antigravity and cat-state | 619 | 151 | 608 | 289 | — |
| [First reduction](https://github.com/1337isnot1337/pentagon-dissection/blob/main/exact/Examples/connected-588.txt) | 588 | 166 | 655 | 221 | 37 |
| [Earlier route](https://github.com/1337isnot1337/pentagon-dissection/blob/main/exact/Examples/connected-603.txt) | 603 | 149 | 609 | 207 | 37 |
| [Earlier region count](https://github.com/1337isnot1337/pentagon-dissection/blob/main/exact/Examples/connected-619.txt) | 619 | 147 | 604 | 207 | 41 |
| [Point contacts](https://github.com/1337isnot1337/pentagon-dissection/blob/main/exact/Examples/connected-396.txt) | 396 | 90 | 366 | 213 | 44 |
| [Fewer interior regions](https://github.com/1337isnot1337/pentagon-dissection/blob/main/exact/Examples/connected-399.txt) | 399 | 84 | 351 | 212 | 42 |
| [Drawing above](https://github.com/1337isnot1337/pentagon-dissection/blob/main/exact/Examples/connected-327.txt) | **327** | 70 | **288** | 183 | 38 |
| [Fewest interior regions](https://github.com/1337isnot1337/pentagon-dissection/blob/main/exact/Examples/connected-363.txt) | 363 | **69** | 309 | 186 | 38 |

Each color is connected in all eight drawings. The 327-cut drawing saves 261 cuts over the earlier 588. The 363-cut drawing has one fewer interior region per color. Both give a path of at most 38 segments between any two points of one color. For a shorter route guarantee, the 588 and 603 layouts still give 37 steps. The convex cells count the rows in each supplied proof table. Other subdivisions of the same tile can give a different count.

For these four motions we can prove that **at least nine** interior regions are necessary when a tile is connected. The gap from nine to 69 is open. The lower bound is at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Pinches.md>.

## How we changed the drawing

Take the pentagon with vertices $1,z,z^2,z^3,z^4$, where $z=\exp(2\pi i/5)$. Let $S$ reflect across the real axis and let $R$ rotate by $144^\circ$ about $(1+z^2)/4$. The four copies of the template $T$ are $T,ST,RT,SRT$.

For the first three variations we extended the edges of the starting dissection into lines, added lines from the 259-, 168-, 170- and 182-cut drawings, then enlarged the collection by rotation, inverse rotation and reflection. We used two rounds of enlargement for the final comparisons. The lines divide the pentagon into cells. The search stores one Boolean variable for each undecided membership in the template, identifying variables that have to agree or be opposites.

Pick a generic point $p$ in a cell. Exactly one of

$$
p,\quad Sp,\quad R^{-1}p,\quad R^{-1}Sp
$$

belongs to $T$. Start with a valid drawing and write $x_i=1$ if we flip the membership of entry $i$, with the original member listed first. Preserving this condition means

$$
x_1=x_2+x_3+x_4.
$$

Each flip can force changes in other cells. We followed those implications, branching only when a row lost its original member and still needed a replacement. Two moves that flip disjoint sets of variables can be combined. If both affected the same row, both would have to flip its original member.

A valid exchange can still disconnect the tile. We checked the graph of shared vertices after exchanges and also tried pairs of exchanges together. For each promising result we merged cells, split the resulting regions into convex polygons and recovered the exact coordinates. The final checks use only these coordinate tables. They do not rely on search tolerances, the choice of lines or a claim that the search was exhaustive.

### Searching for point contacts directly

For the last four drawings we used 205 possible interior lines. We included lines from the 588-cut solution and from several solutions with two closed components. The arrangement has 6,684 faces and 4,671 possible template cells after identifying faces with identical membership tests.

We built a graph on the template cells. Two cells are neighbors if their closures meet, even at a single vertex. After finding a solution to the coverage equations we checked whether its selected cells were connected. For each disconnected component $W$ we could add the following rule to the search.

* If a cell of $W$ is selected, some cell **outside** $W$ that touches $W$ must also be selected.

This rule applies to all later solutions. The area of $W$ is strictly smaller than one tile, so any connected tile meeting $W$ in a selected cell must use a neighbor to leave it. We also varied which parts of a simpler drawing were held fixed. We kept any improvement in the number of cuts or interior regions among connected drawings.

The next search started from those connected solutions. We chose one variable to flip and followed all the forced changes in its rows. Whenever several replacements were possible, we tried them in turn up to a limit on the total number of flips. This gave a choice of valid exchanges. Some search runs allowed temporary disconnection or an increase in cuts. We saved a new result only after checking that every region belonged to the same connected set.

## Why the route works

Each row of the table is a closed convex polygon. Make a graph with one vertex per row, joining rows whose polygons intersect. The exact checker tests every polygon vertex against every edge that could contain it. This includes a tip landing in the middle of another edge. The coverage proof rules out overlaps of positive area. Thus any intersection is a point or an interval, and each endpoint is a vertex of at least one polygon.

Choose the contact point for a point intersection and the midpoint for a shared interval. For any graph path through $m$ cells, draw straight segments from the starting point through these contacts to the destination. Each segment has both ends in one convex polygon, so it stays in the tile. This takes at most $m$ segments. In the drawing above the greatest distance between two vertices of the graph is 37 edges. Adding one gives the bound of 38 steps. A geometric shortcut may use fewer steps.

## Check the certificates

From the checkout root, with Python 3.10 or later and the standard library, run

```sh
python3 -B exact/connected.py
python3 -B exact/test_connected.py
python3 -B exact/route_data.py Connected.html
```

The first command checks coverage, disjoint interiors, all the counts and the graph distances. The second tests gaps, edge contacts and paths. The third regenerates the on-screen coordinates and compares them with the numbers in the offline viewer. We also ran dtq1997's original checker on all seven of our tables. In each case it verified disjoint interiors and exact total area. To check the drawing above, run `python3 -B upstream/verify.py exact/Examples/connected-327.txt`.

To check the reference row, supply the [original JSON file](https://raw.githubusercontent.com/cat-state/pent/6e99a58a2b530220a2090ff0e76f3cf5bb8d43917526af60636f25102a1bffb3/beta0_1_certificate_q_sqrt5.json) to `python3 -B exact/compare_external.py`. The program checks its SHA-256 digest before reading the convex coordinates. It converts $a+b\phi$ to $(a+b)+b\tau$ for $\tau=\phi-1$, then applies $R^{-1}S$ to use the same template position as the other rows. It recomputes the counts independently.

OpenAI Codex implemented the exchanges, exact checks, route finder and viewer. Cinna Davis proposed the simplification and pointed out the connected construction. If you use these results, please credit OpenAI Codex and Cinna Davis, cite <https://itsdavis.com/> and <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Connected.md>, and credit Antigravity and cat-state for the starting tile at <https://github.com/cat-state/pent/tree/6e99a58a2b530220a2090ff0e76f3cf5bb8d43917526af60636f25102a1bffb3>. The original pentagon construction is by dtq1997 at <https://github.com/dtq1997/polygon-dissection>.
