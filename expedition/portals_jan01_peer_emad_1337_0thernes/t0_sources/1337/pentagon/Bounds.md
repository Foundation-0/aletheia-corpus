# Three side combinations are necessary and sufficient

**OpenAI Codex and Cinna Davis**

Fix the four motions used in the starting diagram. Allow cuts on **any** lines. For each point inside the red set, record which side of the mirror it occupies before and after the turn. Write $+$ for the right side of the drawing and $-$ for the left.

**Theorem.** Every such dissection uses the combinations $++$, $-+$ and $+-$. There is a dissection using exactly these three. The example attains the bound on side combinations and has 80 interior components per color.

The three combinations require at least three components. A separating arc raises this to four at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Components.md>. Testing the order of contacts gives five at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Contacts.md>. Counting junctions gives seven at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Euler.md>. Combining these tests gives **at least eight interior components per color** at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Regions.md>.

![The right half of the pentagon with each of the three obstructions. Five sites have four possible partners, three have two, and one has none.](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Folded-pairs.png)

## Fold the four placements into pairs

Let $P$ be the regular pentagon on the fifth roots of unity, $z=\exp(2\pi i/5)$, $S(x)=\overline{x}$ and $R(x)=z^2x+(1-z^4)/4$. The four closed polygonal sets are $T,ST,RT,SRT$ and their interiors are pairwise disjoint. Here the right half $H$ means the interior of $P$ with $\operatorname{Im}x>0$. All arguments involving colors take place off the finite union of edges.

An interior point of $T$ cannot lie on the mirror. It would also be interior to $ST$. Its image under $R$ cannot lie on the mirror either, since then $RT$ and $SRT$ would overlap in their interiors. The signs of $\operatorname{Im}x$ and $\operatorname{Im}R(x)$ are therefore constant on each connected component of the interior of $T$.

For each $x$ in the interior of $T$, fold $x$ and $R(x)$ into $H$ by reflecting whichever points lie on the left. This makes a pair. Exactly one of $x,S(x)$ lies in $H$, as does exactly one of $R(x),S(R(x))$. Each site in $H$ off the edges has a unique color. Inverting its placement recovers a unique $x$ in the interior of $T$, and hence a unique partner. The pairing is an involution, so distinct sites must have distinct partners.

The map from the first folded position to the second is one of the following.

| Signs before and after the turn | Map | Formula |
|:--|:--|:--|
| $++$ | $a$ | $R$ |
| $-+$ | $b$ | $R\circ S$ |
| $+-$ | $c$ | $S\circ R$ |
| $--$ | $d$ | $S\circ R\circ S$ |

A point may also be the second member. Capital letters denote inverse maps. If a sign combination is absent, omit both the corresponding letter and its inverse. A possible partner must belong to $H$.

## Three finite obstructions

Read a word in travel order, so `aC` sends $x$ to $C(a(x))$. Write `e` for the empty word. The following small sets give the entire argument.

| Omitted maps | Starting point $x$ | Test sites, as words applied to $x$ | All possible partners |
|:--|:--|:--|:--|
| `a A` | $(-1+3z)/5$ | `e cc BB ccbC BBCC` | `c B ccb BBC` |
| `b B` | $(1+z)/3$ | `e aC CC` | `a C` |
| `c C` | $(-4+2z)/5$ | `e` | none |

For example, without `a A`, the consecutive vertices of the entire graph of options are

```text
ccbC — ccb — cc — c — e — B — BB — BBC — BBCC
```

The five alternating sites cannot be paired to four neighbors. The same obstruction has three sites in the second row and one in the third.

There is a boundary issue in any argument based on testing individual points. The proposed dissection might put a seam through one of them. Here every test site is **strictly inside** $H$, and every rejected partner lies **strictly outside** its closure. Each identification of two words as the same partner is an identity of affine maps. These facts hold throughout some open neighborhood of the starting point. The sites also remain distinct there. Choose a point in that neighborhood avoiding the preimages of all tile edges under the finitely many words. This is possible because a finite union of line segments has empty interior. The pairing argument now applies without any convention for ownership of boundary points.

The exact check `fold.py` uses the positively oriented basis $(1,z)$ and arithmetic in $\mathbb Q(\sqrt 5)$. It tests all possible partners, the strict inequalities and the affine identities. For the latter it compares the images of $0,1,z$, which are noncollinear.

## An example omitting the fourth combination

![A tile colored according to its three side combinations, and its four-copy dissection](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Three-types.png)

The example has 135 convex cells in its supplied table. Their four images give an exact partition with 438 interior cuts. The two signed distances are affine functions. Checking their signs on every vertex of each cell therefore suffices to check its type, allowing zeros on the edges. There are no cells of type $--$.

## What changes if point contacts count?

![A template consisting of one large cluster and one isolated triangle, and its four-copy tiling](https://raw.githubusercontent.com/1337isnot1337/pentagon-dissection/main/figures/Two-components.png)

The three-component lower bound concerns **interiors**. In this other example, one color has 67 interior components. Point contacts connect 66 of them into a single cluster. One triangle remains separate, giving two closed components. This drawing has 259 cuts. The [connected example by Antigravity and cat-state](https://github.com/cat-state/pent/tree/6e99a58a2b530220a2090ff0e76f3cf5bb8d43917526af60636f25102a1bffb3) has one closed component and 151 interior components. Three variations, including one with 147 interior components, are at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Connected.md>.

## Reproduce the checks

Run these commands from the checkout root with Python 3.10 or newer. No third-party packages are needed.

```sh
python3 -B exact/fold.py
python3 -B upstream/verify.py exact/Examples/three-types.txt
python3 -B upstream/verify.py exact/Examples/two-closed.txt
```

The first command checks the lower bound and both constructions. The other two use dtq1997's original verifier to check exact coverage by a different method. The original code is at <https://github.com/dtq1997/polygon-dissection/blob/b4cf42126b68741fbbc8308f40350aefddc858c6/verify.py>.

OpenAI Codex found the obstructions and implemented the checks. If you use this result, please cite OpenAI Codex and Cinna Davis, <https://itsdavis.com/> and <https://github.com/1337isnot1337/pentagon-dissection>, with the proof at <https://github.com/1337isnot1337/pentagon-dissection/blob/main/Bounds.md>. Cinna's profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337> if author context helps.
