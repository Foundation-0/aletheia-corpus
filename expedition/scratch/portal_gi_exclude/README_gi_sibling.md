# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye · Deming Chu · Guang Lin** · Purdue University

[Project page](https://xuda-ye-math.github.io/Graph-Isomorphism/) · [Chinese site](https://xuda-ye-math.github.io/Graph-Isomorphism/index-zh.html) · [English overview](#english) · [Chinese overview](#中文)

[Paper (PDF)](Paper/main.pdf) · [Poster (PDF)](Poster/poster.pdf) · [LaTeX source](Paper/main.tex) · [Reading guide](Paper/README.md) · [Proof outline](Pseudo-Proofs/README.md) · [Interactive proof](https://xuda-ye-math.github.io/Graph-Isomorphism/Pseudo-Proofs/dependencies.html)

[Lean M3](Lean-M3/README.md) · [Joint theorem](Lean-M3/Isomorphism/Enumeration/OfCFSG.lean#L60) · [Lean dependency graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Lean-M3/dependencies.html#proof/Main) · [Verification](Lean-M3/README.md#verification) · [Logs](Lean-M3/Logs/README.md) · [Milestones](#lean-milestones)

**Related project** · [Graph Isomorphism with an Excluded Topological Minor](https://github.com/xuda-ye-math/Graph-Isomorphism-Exclude) · [English site](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/) · [中文主页](https://xuda-ye-math.github.io/Graph-Isomorphism-Exclude/index-zh.html)

## English

Graph isomorphism is **fixed-parameter tractable in the maximum degree**.

[**Theorem 1**](Paper/main.pdf#page=13). Suppose two simple undirected graphs each have $n$ vertices and maximum degree at most $d$. Our deterministic algorithm decides whether the graphs are isomorphic and returns one isomorphism if they are. In either case, it returns **a generating set for each graph’s full automorphism group**.

For $n\ge 2$ and $d\ge 1$, the worst-case number of bit operations satisfies

$$
T(n,d) \le d^{O(\log d)}\,n^{O(1)}.
$$

The two graphs are the only inputs. The exponent of $n$ is independent of $d$, so $d\le 2^{O(\sqrt{\log n})}$ suffices for [polynomial time](Paper/main.pdf#page=15). The algorithm also works for disconnected graphs.

If $\sigma$ is an isomorphism from $G$ to $H$, all such isomorphisms form the coset $\mathrm{Aut}(G)\sigma$ when maps are composed from left to right.

### Reading the proof

The [360-page manuscript](Paper/main.pdf) has six parts, 24 chapters and three appendices. For a concrete example, compare the [two drawings of the Petersen graph](Paper/main.pdf#page=14) with the [387-bit output](Paper/main.pdf#page=328) describing all 120 isomorphisms. The table uses printed page numbers.

| Where to start | What to look for |
| --- | --- |
| [Chapter 1](Paper/chapters/01-introduction.tex), pp. 1–7 | [Theorem 1](Paper/main.pdf#page=13) gives the full output and bit cost. [Table 1.2](Paper/main.pdf#page=16) compares the time bounds. |
| [Chapter 3](Paper/chapters/03-graph-reduction.tex), pp. 17–33 | At most $4n^2$ string stabilizations suffice to compare the components and recover both groups. |
| [Chapter 12](Paper/chapters/12-intersection.tex), pp. 183–191 | [Theorem 12.10](Paper/main.pdf#page=202) separates the number of calls from the cost of one local comparison. [Theorem 12.11](Paper/main.pdf#page=202) gives the first degree factor $2^{O(d\log(d+2))}$. |
| [Chapter 16](Paper/chapters/16-radical-lifting.tex), pp. 245–253 | Comparing subspaces brings the factor down to $2^{O(d)}$ in [Theorem 16.14](Paper/main.pdf#page=264). |
| [Part VI](Paper/main.pdf#page=265), Chapters 17–24, pp. 254–318 | Refining coordinates and changing groups give the factor $d^{O(\log d)}$. The [proof of Theorem 1](Paper/main.pdf#page=327) concludes on p. 316. |

The last step uses the string isomorphism algorithm of Hajiaghayi and JafariRaviz, [preprint v2, Proposition 7.2](https://arxiv.org/pdf/2611.01399v2#page=24). [Proposition 4.15](Paper/main.pdf#page=55) specifies the inputs and outputs used in the paper.

The [proof outline](Pseudo-Proofs/README.md#reading-order) arranges 76 files in twelve chapters. Start at the [graph theorem](Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main) and follow its prerequisites. The [offline reader](Pseudo-Proofs/dependencies.html) links 489 mathematical entries and 35 references to the paper. To use it locally, keep `Paper/` and `Pseudo-Proofs/` side by side.

### Lean milestones

All three milestones are complete under one explicit hypothesis, [`GI.CFSG`](Lean-M3/GITheory/FPT/Classification.lean#L20). It states that every finite simple group is isomorphic to a group on the specified list. Each milestone gives a single deterministic program that decides isomorphism for all valid inputs and returns a vertex bijection whenever the graphs are isomorphic.

| Milestone | Completed | Verified statement |
| --- | --- | --- |
| [M1 · Uniform FPT](Lean-M1/README.md) | [2026-12-15](Lean-M1/Logs/M1-Summary.log) | [`GI.fpt_of_cfsg`](Lean-M1/Isomorphism/FPT.lean#L18) gives $f(d)(n+2)^c$ for a positive computable function $f$ and an absolute constant $c$. |
| [M2 · Explicit degree dependence](Lean-M2/README.md) | [2026-12-16](Lean-M2/Verification/M2/Evidence/ProofRun.log) | [`GI.quartic_joint_of_cfsg`](Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) gives $2^{a d^4}(n+2)^b$ with the same program and absolute constants $a,b$ for the graph specification and the bit RAM interpreter. |
| [M3 · Enumeration bound](Lean-M3/README.md) | [2026-12-17](Lean-M3/Logs/README.md) | [`GI.enumeration_joint_of_cfsg`](Lean-M3/Isomorphism/Enumeration/OfCFSG.lean#L60) gives $2^{a d\lceil\log(d+2)\rceil}(n+2)^b$ with a binary logarithm and absolute constants $a,b$. The bound includes input, execution and output. |

M3 reaches the degree dependence of [Theorem 12.11](Paper/main.pdf#page=202) for decision and a witness. The [clean build](Lean-M3/Logs/M3-Build.log) covered 9,788 modules. All [477 audits](Lean-M3/Logs/M3-Check.log) passed, and [kernel replay](Lean-M3/Logs/M3-Replay.log) checked all 113,603 theorem bodies across the eight libraries.

**The paper is not yet fully formalized in Lean.** The sharper $2^{O(d)}$ and $d^{O(\log d)}$ degree factors and the recovery of both full automorphism groups remain to be formalized.

Questions and corrections are welcome at [ye481@purdue.edu](mailto:ye481@purdue.edu) (Xuda Ye).

## 中文

以最大度数为参数，图同构问题是**固定参数可解的（FPT）**。

[**定理 1**](Paper/main.pdf#page=13)　设两个简单无向图各有 $n$ 个顶点，且最大度数均不超过 $d$。本文的确定性算法判定两图是否同构，并在同构时给出一个同构映射。无论结果如何，算法都为每个图输出**完整自同构群的一个生成集**。

当 $n\ge 2$ 且 $d\ge 1$ 时，最坏情形下的比特操作次数满足

$$
T(n,d) \le d^{O(\log d)}\,n^{O(1)}.
$$

只需输入两个图，无需给出 $d$。$n$ 的指数与 $d$ 无关。只要 $d\le 2^{O(\sqrt{\log n})}$，算法就能在[多项式时间](Paper/main.pdf#page=15)内完成。算法也适用于非连通图。

若 $\sigma$ 是从 $G$ 到 $H$ 的一个同构映射，则按从左到右复合映射的约定，从 $G$ 到 $H$ 的所有同构映射恰好组成陪集 $\mathrm{Aut}(G)\sigma$。

### 阅读路线

[论文](Paper/main.pdf)共 360 页，分为六部分、24 章，另有三个附录。可以先看 [Petersen 图的两种画法](Paper/main.pdf#page=14)，再看算法如何用 [387 个比特](Paper/main.pdf#page=328)表示全部 120 个同构映射。下表采用正文印刷页码。

| 阅读起点 | 主要内容 |
| --- | --- |
| [第 1 章](Paper/chapters/01-introduction.tex)，第 1–7 页 | [定理 1](Paper/main.pdf#page=13)给出完整输出和比特复杂度。[表 1.2](Paper/main.pdf#page=16)比较各项时间上界。 |
| [第 3 章](Paper/chapters/03-graph-reduction.tex)，第 17–33 页 | 如何用至多 $4n^2$ 次字符串稳定子计算比较连通分支，并恢复两个自同构群。 |
| [第 12 章](Paper/chapters/12-intersection.tex)，第 183–191 页 | [定理 12.10](Paper/main.pdf#page=202)将调用次数和单次局部比较的代价分开估计。[定理 12.11](Paper/main.pdf#page=202)给出第一个参数因子 $2^{O(d\log(d+2))}$。 |
| [第 16 章](Paper/chapters/16-radical-lifting.tex)，第 245–253 页 | [定理 16.14](Paper/main.pdf#page=264)通过比较子空间，将参数因子降至 $2^{O(d)}$。 |
| [第六部分](Paper/main.pdf#page=265)，第 17–24 章，第 254–318 页 | 细分坐标并更换作用群，将参数因子降至 $d^{O(\log d)}$。第 316 页完成[定理 1 的证明](Paper/main.pdf#page=327)。 |

最后一步使用了 Hajiaghayi 和 JafariRaviz 在[预印本第 2 版命题 7.2](https://arxiv.org/pdf/2611.01399v2#page=24)中给出的字符串同构算法。本文的[命题 4.15](Paper/main.pdf#page=55)列出调用该算法时所需的输入与输出。

[证明提纲](Pseudo-Proofs/README.md#reading-order)按依赖顺序编为十二章，共 76 个编号文件。可以从[图同构主定理](Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main)出发，逆向查阅所需结论。[离线阅读器](Pseudo-Proofs/dependencies.html)将 489 个数学条目和 35 条文献链接到论文中的相应位置。在本地使用时，保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列即可。

### Lean 形式化里程碑

三个里程碑均已完成，唯一的显式数学前提是 [`GI.CFSG`](Lean-M3/GITheory/FPT/Classification.lean#L20)，即每个有限单群都同构于指定清单中的某个群。每个里程碑都给出一个适用于所有合法输入的确定性程序，判定两图是否同构，并在同构时返回一个同构映射。

| 里程碑 | 完成日期 | 已验证的结论 |
| --- | --- | --- |
| [M1 · 统一的 FPT 界](Lean-M1/README.md) | [2026-12-15](Lean-M1/Logs/M1-Summary.log) | [`GI.fpt_of_cfsg`](Lean-M1/Isomorphism/FPT.lean#L18) 给出时间界 $f(d)(n+2)^c$，其中 $f$ 是正值可计算函数，$c$ 是绝对常数。 |
| [M2 · 显式的度数依赖](Lean-M2/README.md) | [2026-12-16](Lean-M2/Verification/M2/Evidence/ProofRun.log) | [`GI.quartic_joint_of_cfsg`](Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) 给出时间界 $2^{a d^4}(n+2)^b$。图问题的规格与比特 RAM 解释器的实际运行使用同一程序和同一组绝对常数 $a,b$。 |
| [M3 · 枚举界](Lean-M3/README.md) | [2026-12-17](Lean-M3/Logs/README.md) | [`GI.enumeration_joint_of_cfsg`](Lean-M3/Isomorphism/Enumeration/OfCFSG.lean#L60) 给出时间界 $2^{a d\lceil\log(d+2)\rceil}(n+2)^b$，其中对数以 2 为底，$a,b$ 为绝对常数。该界计入读取输入、执行计算和写出答案的全部开销。 |

M3 在同构判定和同构映射构造上达到了[定理 12.11](Paper/main.pdf#page=202) 的度数依赖。[清空项目缓存后的全量编译](Lean-M3/Logs/M3-Build.log)覆盖 9,788 个模块，[477 项检查](Lean-M3/Logs/M3-Check.log)全部通过。[内核重放](Lean-M3/Logs/M3-Replay.log)核验了八个库中的全部 113,603 个定理证明体。

**论文尚未完全通过 Lean 形式化验证。** 更强的 $2^{O(d)}$ 和 $d^{O(\log d)}$ 两个度数因子，以及两个完整自同构群的恢复，仍有待形式化。

如果您对本项目感兴趣或有修正建议，请联系 Xuda Ye（[ye481@purdue.edu](mailto:ye481@purdue.edu)）。
