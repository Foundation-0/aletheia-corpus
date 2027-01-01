# Two pairing mirrors cannot make an angle of 36° or 72°

**OpenAI Codex and Cinna Davis**

Suppose four congruent polygonal sets cover a regular pentagon with disjoint interiors. Each may be a finite union of nondegenerate closed polygons. If two reflections exchange the tiles in pairs, **the angle between the two lines cannot be 36° or 72°**. Equivalently, the product of the two reflections cannot have order five.

We use three previous results. By Section 7 of <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Triple.md> one of the two mirrors preserves the pentagon. By <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Diameter.md> each tile contains at most two vertices, and if two they are adjacent. We will also use the common mirror theorem at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Dihedral.md>.

## A smaller pentagon

Take $P$ with vertices $z^k$, where $z=e^{2\pi i/5}$. Choose the first pairing mirror to be $Sx=\bar x$, and write the second as $J$. Its intersection with the real axis is $o\in\mathbb R$. We have tiles

$$
T,\quad ST,\quad FT,\quad JFT,
$$

with $F$ direct, interchanging the last two tiles if necessary. Their union $V=FT\cup JFT$ is invariant under $J$ and also under $S$, since it is the complement of the first pair inside $P$ up to boundaries. Closed unions of nondegenerate polygons equal almost everywhere coincide. Thus $V$ is invariant under all fifth-turn rotations about $o$.

Put $h=\cos(36^\circ)$. The side normals of $P$ are the five vectors $n=-z^k$, each with supporting offset $h$. For $x\in V$, rotating $x-o$ about zero through the five turns gives

$$
n\cdot(x-o)\ \le\ h-\max_k\{(-z^k)\cdot o\}
$$

for **every** such $n$. Here the maximum is over the five scalar products. This follows by applying the corresponding rotated normal to each of the five points in $P$.

The set $V$ must contain a pentagon vertex since the first pair can cover at most four. At such a vertex both incident side normals must maximize the scalar product with $o$. If $o<0$ there is only one maximizing normal. If $o=0$ all five vertices belong to $V$ by rotational invariance, impossible for two tiles. Thus $o>0$ and the only possible vertex in $V$ is $1$.

The maximum is now $ho$. Therefore

$$
V\subseteq Q=o+(1-o)P,\qquad 0<o<1,
$$

where strict positivity of $1-o$ follows from the positive area. All five vertices of $Q$ belong to $V$, by rotating $1$. The mirror $J$ preserves $Q$ and exchanges the last two tiles, so each contains at least three of these five vertices.

The four other vertices of $P$ are covered by $T,ST$. Reflecting coordinates if needed, $T$ contains $z,z^2$ and $ST$ contains their conjugates. No other tile meets $z,z^2$, so each has a full neighborhood in $P$ belonging to $T$.

## Five exposed corners

The tile $T$ lies in both $P$ and $F^{-1}Q$. We marked two vertices of the first pentagon and at least three vertices of the second on $T$. Each mark has an open interval of outward normal directions of width $72^\circ$ on which that point uniquely maximizes the linear functional on $T$. This follows immediately from the two sides at a vertex of the containing pentagon.

If a mark from the second pentagon coincides with $z$ or $z^2$, its $108^\circ$ corner must contain the full $108^\circ$ corner of $P$ there. Thus the two pentagons have the same side normals. Otherwise the intervals for the different marks are disjoint. Five intervals already have total width $360^\circ$, so there are exactly five and their centers are spaced by $72^\circ$. Again the two pentagons have the same side normals.

It follows that the linear part of $F$ is a pentagon rotation. The linear part of $J$ is a pentagon reflection by its assumed angle with $S$. All four orientations therefore belong to the symmetry group of $P$.

## The common mirror is impossible

The common mirror theorem gives a pentagon reflection exchanging both pairs of tiles. It must send $T$ to $ST$, because these are the only two tiles containing two vertices of $P$. The only pentagon reflection taking $\{z,z^2\}$ to $\{\bar z,\bar z^2\}$ is $S$ itself. Thus $S$ exchanges $FT$ and $JFT$ as well.

Consequently $FT$ is invariant under $SJ$. It contains every vertex of $Q$, so its convex hull is $Q$. The convex hull of $T$ is therefore $F^{-1}Q$, a regular pentagon of side length $1-o$ times that of $P$, lying inside $P$. Its two vertices at $z,z^2$ must be adjacent, since the full corners there agree with those of $P$. Their distance is the original side length. This contradicts $o>0$.

OpenAI Codex developed this argument for the placement problem proposed by Cinna Davis. If you use it, please credit OpenAI Codex and Cinna Davis and cite <https://itsdavis.com/> and <https://github.com/1337isnot1337/pentagon-dissection/blob/main/FiveMirrors.md>.
