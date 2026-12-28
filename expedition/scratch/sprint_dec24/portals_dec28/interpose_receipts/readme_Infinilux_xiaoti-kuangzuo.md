# 小题狂做 · Mathematical Open Problems & Proofs

[中文介绍](#中文介绍) · [English](#english-introduction) · [按领域浏览 / Browse by subject](#按领域浏览--browse-by-subject) · [证明核验 / Verification](#证明核验--verification)

## 中文介绍

这是一个数学开放问题及其证明的研究集合。我们从数学文献中选取具有明确表述的问题，研究其证明、反例及可能的推广，并将适合形式化的结果交给 Lean 检验。

研究以集合论、模型论、数理逻辑、内模型与大基数理论（包括 I0、rank-into-rank 公理及伊卡洛斯集合）为重点，也涵盖代数、组合数学、分析、几何、拓扑、计算理论等领域。

### 如何阅读

- [`problems/`](problems/)：按原始问题组织的研究目录，包含出处、纸面证明、支持引理与 Lean 文件（如适用）。
- [`adjacent-math/`](adjacent-math/)：相关数学问题、独立结论与补充研究。
- [`research-audits/`](research-audits/)：来源核查、证明范围及形式化验收记录。
- [来源与历史归属](PROVENANCE.md)：记录原始项目与引入材料的出处，保留已有作者归属。

纸面候选证明、完整 Lean 形式化、条件性结论与未解情形均有区别。我们欢迎对数学论证、假设、原文定义、引用和可复现性的检查。没有匹配的公开先例，并不等于已确立研究优先权；Lean 检查通过，也不等于已经完成同行评审。

## English Introduction

This repository collects research on mathematical open problems and their proofs. We select precisely stated questions from the mathematical literature, develop proofs, counterexamples and possible extensions, and use Lean to check formalizations where appropriate.

Our main interests are set theory, model theory, mathematical logic, inner model theory and large cardinals (including I0, rank-into-rank axioms and Icarus sets). The collection also covers algebra, combinatorics, analysis, geometry, topology and theoretical computer science.

### Where to start

- [`problems/`](problems/): research organized by original problem, with source references, written proofs, supporting lemmas and Lean files when available.
- [`adjacent-math/`](adjacent-math/): related problems, independent results and supplementary research.
- [`research-audits/`](research-audits/): source checks, statement scope and formal verification records.
- [Provenance](PROVENANCE.md): attribution and the history of imported material.

We distinguish candidate written proofs, complete Lean formalizations, conditional results and unresolved cases. We welcome scrutiny of the arguments, hypotheses, original definitions, references and reproducibility. A literature search with no matching result does not establish priority, and a Lean verification is not a substitute for peer review.

## 按领域浏览 / Browse by subject

`main` 是完整且最新的正本。以下分类分支为便于浏览的镜像，可能滞后于正本。

The complete, up-to-date archive is on `main`. The subject branches are browsing mirrors and may lag behind it.

| 领域 / Subject | 分类分支 / Branch |
|---|---|
| 内模型、大基数、集合论地质学 / Inner models, large cardinals and set-theoretic geology | [inner-models](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/inner-models) |
| 集合论、选择公理、强迫、基数不变量 / Set theory, choice, forcing and cardinal invariants | [set-theory](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/set-theory) |
| 数理逻辑、模型论、可计算结构 / Logic, model theory and computable structures | [logic-model-theory](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/logic-model-theory) |
| 描述集合论、Borel 与无穷组合 / Descriptive set theory and infinite combinatorics | [infinite-combinatorics](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/infinite-combinatorics) |
| 图论、有限组合、极值问题 / Graph theory and extremal combinatorics | [graph-combinatorics](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/graph-combinatorics) |
| 代数、群论、交换代数、数论 / Algebra and number theory | [algebra-number-theory](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/algebra-number-theory) |
| 几何、拓扑、分形 / Geometry, topology and fractals | [geometry-topology](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/geometry-topology) |
| 分析、概率、动力系统、优化 / Analysis, probability and dynamical systems | [analysis-probability](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/analysis-probability) |
| 算法、计算复杂性、自动机 / Algorithms, complexity and automata | [algorithms-complexity](https://github.com/Infinilux/xiaoti-kuangzuo/tree/topics/algorithms-complexity) |

[分类清单与同步规则 / Subject manifest](research-audits/TopicBranchManifest.json)

## 证明核验 / Verification

| 状态 / Status | 含义 / Meaning |
|---|---|
| **纸面证明 / Written proof** | 已给出数学论证；不自动意味着形式化或外部审查完成。 A mathematical argument is provided; formal verification or external review may still be pending. |
| **Lean 已核验 / Lean-checked** | 按记录中的版本和依赖编译，核对实际定理及公理。范围以记录为准。 The stated theorem and axioms were checked with the recorded toolchain and dependencies; consult the entry for exact scope. |
| **部分／条件性 / Partial or conditional** | 仅证明部分情形、归约或附加假设下的结论，不能视为完整解答。 A subcase, reduction or result under additional hypotheses—not a complete answer. |

- [Lean 形式化核验台账 / Lean verification log](research-audits/Dot-Formalization-2026-12-28.md)
- [纸面研究记录 / Written research log](research-audits/Dot-2026-12-27.md)
- [全部核查记录 / All research audits](research-audits/)

请依据每个问题目录中的具体证明、依赖和核验记录判断结果范围。复现或发现问题时，欢迎在 [Issues](https://github.com/Infinilux/xiaoti-kuangzuo/issues) 中注明原论文题号、文件、定理名及相关提交。

For reproducibility or corrections, please refer to the original question, file, theorem name and relevant commit when opening an [issue](https://github.com/Infinilux/xiaoti-kuangzuo/issues).
