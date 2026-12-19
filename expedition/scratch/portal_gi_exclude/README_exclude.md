# Graph Isomorphism with an Excluded Topological Minor

**Xuda Ye** · Purdue University, Mathematics  
**Deming Chu** · Purdue University, Computer Science  
**Zhihan Zhang** · Université de Montréal, Computer Science and Operations Research

[Project page](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/) · [中文主页](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/index-zh.html) · [English](#english) · [中文](#中文)

[Paper (PDF)](Paper/main.pdf) · [LaTeX source](Paper/main.tex) · [Reading guide](Paper/README.md) · [Proof outline](Pseudo-Proofs/README.md) · [Interactive proof](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/Pseudo-Proofs/dependencies.html) · [BibTeX](citation.bib)

**Related project** · [Graph Isomorphism at Bounded Maximum Degree is FPT](https://github.com/xuda-ye-math/Graph-Isomorphism) · [English site](https://xuda-ye-math.github.io/Graph-Isomorphism/) · [中文主页](https://xuda-ye-math.github.io/Graph-Isomorphism/index-zh.html)

## English

For graphs excluding $K_h$ as a topological minor, graph isomorphism is **fixed-parameter tractable in $h$**.

[**Theorem 1**](Paper/main.pdf#page=3). Suppose two simple undirected graphs each have at most $n$ vertices and neither contains a subdivision of $K_h$. Our deterministic algorithm decides whether the graphs are isomorphic and returns one isomorphism if they are. In either case, it returns **a generating set for each graph’s full automorphism group**.

For $n\ge 2$ and $h\ge 3$, the worst-case number of bit operations satisfies

$$
T(n,h) \le h^{O(\log h)}\,n^{O(1)}.
$$

The two graphs are the only inputs. The exponent of $n$ is independent of $h$, so $h\le 2^{O(\sqrt{\log n})}$ suffices for [polynomial time](Paper/main.pdf#page=6). [Table 2](Paper/main.pdf#page=6) gives choices of $h$ from maximum degree, treewidth, Euler genus and deletion parameters. For example, maximum degree at most $d$ allows $h=d+2$. A graph may also exclude a subdivision of $K_4$ while having arbitrarily high degree.

If $\sigma$ is an isomorphism from $G$ to $H$, all such isomorphisms form the coset $\mathrm{Aut}(G)\sigma$ when maps are composed from left to right.

### Why a small boundary matters

[<img src="assets/boundary.svg" alt="The same four paths have leaves split three to one in the first graph and two to two in the second." width="440">](Paper/main.pdf#page=2)

Delete the two diamonds from either graph in [Figure 1](Paper/main.pdf#page=2). Four identical paths remain. Each path can be matched to any path of the other graph by choosing a correspondence of the diamonds. But no single correspondence works for all four. Exchanging the ends changes the split $(3,1)$ to $(1,3)$ and never to $(2,2)$.

In general, a component contributes a coset of possible boundary labelings. There may be many components on the same boundary. [Proposition 8.5](Paper/main.pdf#page=41) compares two colored multisets of these cosets on $b$ points in $2^{O(\log^2(b+2))}N^{O(1)}$ bit operations, where $N$ includes the full input length. The algorithm refines only the cosets that occur.

### Reading routes

| Question | Paper | Proof outline |
| --- | --- | --- |
| How can the algorithm work without knowing $h$? | [Lemma 9.1 and the proof of Theorem 1](Paper/main.pdf#page=42) | [Common threshold](Pseudo-Proofs/5_graphs/2_exclusion.md#5_graphs/2_exclusion::lem::uniform) |
| Which maps on the core extend to the whole graph? | [Section 5](Paper/main.pdf#page=20) | [Boundary records](Pseudo-Proofs/4_pieces/1_boundaries.md#4_pieces/1_boundaries::lem::extension) |
| How does the factor improve from $2^{O(h)}$ to $h^{O(\log h)}$? | [Sections 6–8](Paper/main.pdf#page=25) and [Section 9.3](Paper/main.pdf#page=43) | [Strict descent](Pseudo-Proofs/3_labels/7_descent.md#3_labels/7_descent::thm::descent) |
| How are long incidence rows compared? | [Appendix B](Paper/main.pdf#page=47) | [Incidence moments](Pseudo-Proofs/1_groups/5_moments.md#1_groups/5_moments::def::moments) |

The [hypergraph corollary](Paper/main.pdf#page=9) handles $n$ vertices and $m$ explicitly listed edge occurrences in $n^{O(\log n)}(m+1)^{O(1)}$ bit operations. Repeated edges are allowed.

The proof uses Neuen’s [structural results](Pseudo-Proofs/references.md#references::ref::Neuen) and the explicit-action algorithms of [Ye, Chu and Lin](https://xuda-ye-math.github.io/Graph-Isomorphism/). See the [references](Pseudo-Proofs/references.md) for the precise inputs from earlier work.

Open [index.html](index.html) locally to use the English homepage and [offline reader](Pseudo-Proofs/dependencies.html). Keep the directories together. The reader links 102 mathematical entries across 22 modules and 9 bibliography entries to the paper. Search for a tag, a page or a result such as **Proposition B.6**.

## 中文

若两图均不以 $K_h$ 为拓扑子式，则以 $h$ 为参数的图同构问题是**固定参数可解的（FPT）**。

[**定理 1**](Paper/main.pdf#page=3)　设两个简单无向图各有至多 $n$ 个顶点，且都不含完全图 $K_h$ 的细分作为子图。本文的确定性算法判定两图是否同构，并在同构时给出一个同构映射。无论结果如何，算法都为每个图输出**完整自同构群的一个生成集**。

当 $n\ge 2$ 且 $h\ge 3$ 时，最坏情形下的比特操作次数满足

$$
T(n,h) \le h^{O(\log h)}\,n^{O(1)}.
$$

只需输入两个图，无需给出 $h$。$n$ 的指数与 $h$ 无关。只要 $h\le 2^{O(\sqrt{\log n})}$，算法就能在[多项式时间](Paper/main.pdf#page=6)内完成。[表 2](Paper/main.pdf#page=6) 给出了如何利用最大度、树宽、欧拉亏格或删除参数选取 $h$。例如，最大度不超过 $d$ 时可取 $h=d+2$。反过来，即使图中不含 $K_4$ 的细分，最大度仍可任意大。

若 $\sigma$ 是从 $G$ 到 $H$ 的一个同构映射，则按从左到右复合映射的约定，从 $G$ 到 $H$ 的所有同构映射恰好组成陪集 $\mathrm{Aut}(G)\sigma$。

### 小边界上的匹配问题

在上面的[图 1](Paper/main.pdf#page=2) 中，删去两端的菱形顶点后，每个图都剩下四条相同的路径。只看一条路径时，总能选取一种端点对应使它与另一个图中的任意一条路径匹配。但是，所有路径必须共用同一种端点对应。交换两端只能把叶子的分布从三比一变成一比三，无法得到二比二。

一般地，每个分支都给出一个允许的边界标号陪集，而同一边界上可以连接任意多个分支。[命题 8.5](Paper/main.pdf#page=41) 在 $b$ 个点上比较两份带颜色和重数的标号陪集列表，只细化实际出现的陪集。比特复杂度为 $2^{O(\log^2(b+2))}N^{O(1)}$，其中 $N$ 计入整个输入的长度。

### 阅读路线

| 问题 | 论文 | 证明提纲 |
| --- | --- | --- |
| 未知 $h$ 时如何选择参数？ | [引理 9.1 与定理 1 的证明](Paper/main.pdf#page=42) | [共同阈值](Pseudo-Proofs/5_graphs/2_exclusion.md#5_graphs/2_exclusion::lem::uniform) |
| 哪些核心映射可以延拓到全图？ | [第 5 节](Paper/main.pdf#page=20) | [边界记录](Pseudo-Proofs/4_pieces/1_boundaries.md#4_pieces/1_boundaries::lem::extension) |
| 如何把参数因子从 $2^{O(h)}$ 降至 $h^{O(\log h)}$？ | [第 6–8 节](Paper/main.pdf#page=25) 和[第 9.3 节](Paper/main.pdf#page=43) | [陪集的逐层细化](Pseudo-Proofs/3_labels/7_descent.md#3_labels/7_descent::thm::descent) |
| 如何比较子集族的关联矩阵？ | [附录 B](Paper/main.pdf#page=47) | [关联矩](Pseudo-Proofs/1_groups/5_moments.md#1_groups/5_moments::def::moments) |

[超图同构推论](Paper/main.pdf#page=9) 适用于至多有 $n$ 个顶点、显式列出至多 $m$ 条超边的输入，允许重边。比特复杂度为 $n^{O(\log n)}(m+1)^{O(1)}$。

证明使用了 [Neuen 的结构定理](Pseudo-Proofs/references.md#references::ref::Neuen) 和 [Ye、Chu、Lin 的有界度图同构论文](https://xuda-ye-math.github.io/Graph-Isomorphism/index-zh.html) 中的显式群作用算法。具体引用见[参考文献](Pseudo-Proofs/references.md)。

在本地打开 [index-zh.html](index-zh.html) 即可浏览中文主页。保持目录结构不变，[离线阅读器](Pseudo-Proofs/dependencies.html) 可查阅 22 个模块的 102 个数学条目及 9 条文献条目，支持按照命题编号、标签或页码搜索。

Questions and corrections · 问题与建议请联系 [Xuda Ye](mailto:ye481@purdue.edu)。
