# A Formalized Proof of the Corrádi–Kátai Conjecture (1969) in Lean 4

This repository contains a Lean 4 formalized proof of the binary **Corrádi–Kátai conjecture**. The reflected Liouville correlation is $o(N)$ as $N$ runs through all positive integers, including odd and even targets. The development also proves the Möbius analogue and quantitative bounds for both correlations. The proofs use `New.grh`, a theorem from the accompanying Dirichlet $L$-function GRH formalization. The upstream Dirichlet GRH proof has passed independent formal verification. [Verification records](https://math.mit.edu/~drew/shortgrh/)

[Paper PDF / 论文 PDF](paper/main.pdf) · [LaTeX source / 论文源码](paper/main.tex) · [Lean statements](Results.lean) · [Independent Linux reproduction](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/discussions/3) · [Zenodo v1.0.0](https://doi.org/10.5281/zenodo.24971842)

Alternative spellings include **Corradi-Katai conjecture** and **Corradi and Katai conjecture**. [Original statement in modern notation, equation (1.6)](https://arxiv.org/html/2608.13266v1#S1.SS2)

本仓库用 Lean 4 形式化了 1969 年提出的二元 Corrádi–Kátai 猜想，覆盖所有充分大的奇数与偶数目标，并给出 Möbius 对应结果。证明调用随附 Dirichlet GRH 形式化中的定理 `New.grh`。上游 Dirichlet GRH 证明已通过独立形式化核验。[核验记录](https://math.mit.edu/~drew/shortgrh/)

## Results at a glance / 主要结果

For $f=\lambda$ (Liouville) or $f=\mu$ (Möbius), set $S_f(N)=\sum_{n=1}^{N-1} f(n)f(N-n)$. For every real $\delta>0$ there is $N_0$ such that $|S_f(N)|\le\delta N$ for every integer $N\ge N_0$. Equivalently, $|S_f(N)|/N\to 0$. In Lean, the extra zero-index term in `Finset.range N` vanishes.

| Scope | Result | Lean source |
| --- | --- | --- |
| All positive integer targets, Liouville | $S_\lambda(N)=o(N)$, the binary conjecture | [`KcTargetThm15TwoLiouvilleAllN`](Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean#L1526) |
| All positive integer targets, Möbius | $S_\mu(N)=o(N)$ | [`KcTargetThm15TwoMoebiusAllN`](Conjectures/Goldbach/KcTargetThm15TwoMoebiusAllN.lean#L114) |
| All positive integer targets, both functions | The proof estimates give $O(N/\sqrt{\log N})$ before the final threshold argument | [Liouville argument](Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean#L1532) · [Möbius argument](Conjectures/Goldbach/KcTargetThm15TwoMoebiusAllN.lean#L120) |
| Sufficiently large even targets, both functions | $O_\varepsilon(N/(\log N)^{1-\varepsilon})$ for each fixed $0<\varepsilon<1$, stated directly as Lean theorems | [`BinaryChowlaLiouville`](Conjectures/Goldbach/BinaryChowlaLiouville.lean) · [`BinaryChowlaMoebius`](Conjectures/Goldbach/BinaryChowlaMoebius.lean) |

The [independent Linux report](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/discussions/3) by @lvjc24 records a source build of the project and its vendored GRH modules at `618956e` with the pinned mathlib cache. [Audit.lean](Audit.lean) reports only `propext`, `Classical.choice`, and `Quot.sound` for all ten audited declarations, including the two `AllN` theorems and `New.grh`. The [Windows reproduction and follow-up](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/discussions/1#discussioncomment-20238138) document which cached artifacts were used. [MIT verification records for the shorter upstream GRH proof](https://math.mit.edu/~drew/shortgrh/)

## Research context / 研究背景

Mangerel proved that both products of Liouville signs occur at each sufficiently large target. Krishnamoorthy obtained quantitative cancellation for almost all targets. The `AllN` theorems cover every sufficiently large target by combining typical cancellation, a reflected exceptional-pair estimate, and a doubling argument for exceptional pairs. The manuscript timeline and comparisons with contemporaneous conditional estimates are below. [Mangerel](https://academic.oup.com/imrn/article/2024/16/11865/7704606) · [Krishnamoorthy](https://arxiv.org/html/2608.13266v1#S1.SS1) · [Project preprint](paper/main.pdf)

**纸面稿公开顺序。** 项目成员 Visio-Vanitas（Chihaya Anon）于北京时间 **2026-12-04 23:12:54** 公开推送项目证明稿。它在无零点半平面假设下给出**偶数目标 Liouville 反射和的近一整对数幂节省**，在两份稿件共同覆盖的这一结论上，**比 Karalis–Cleveland 的 K3 第一版早约 25 小时 10 分钟**。Karalis–Cleveland 的 K1 更早于同日 **21:58:47** 登记，给出单目标双线性估计和全整数的条件性 $o(N)$。K3 第一版随后于北京时间 **2026-12-06 00:22:53** 登记，将同级别的定量界给到所有整数目标。全整数 Lean 证明的提交和核验日期见下文。[项目证明稿](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916) · [K1](https://doi.org/10.5281/zenodo.24832945) · [K3 第一版](https://api.datacite.org/dois/10.5281/zenodo.24867496)

**Public manuscript chronology.** Project member Visio-Vanitas (Chihaya Anon) publicly pushed our proof manuscript on **2026-12-04 at 15:12:54 UTC**. Its near-full logarithmic saving for reflected Liouville correlations at even targets, under a zero-free half-plane hypothesis, was public **about 25 hours and 10 minutes before K3 v1**. Karalis–Cleveland’s earlier K1 deposit at **13:58:47 UTC on December 4** gave a single-target bilinear estimate and conditional all-integer $o(N)$. K3 v1, registered on **2026-12-05 at 16:22:53 UTC**, gave the near-full quantitative saving at all integer targets. The all-integer Lean proof commits and verification dates are recorded below. [Project manuscript](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916) · [K1](https://doi.org/10.5281/zenodo.24832945) · [K3 v1](https://api.datacite.org/dois/10.5281/zenodo.24867496)

## 主仓 CI 验证里程碑 / Upstream CI verification milestone

**北京时间 2026-12-05 22:38:42，项目的偶数目标定理和反射行列式路线的次弧组装均已有上游主仓及成功的 CI 记录。** 当日偶数 Möbius 和 Liouville 定量定理的检查分别于 **16:32:23** 和 **18:23:50** 成功。次弧行列式组装随后在 **22:38:09** 以提交 `e7398f631e` 进入原仓库 `main`，该提交的两项检查于 **22:38:17** 和 **22:38:42** 完成。 [Möbius CI](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145610483106) · [Liouville CI](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145640200624) · [次弧组装提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e7398f631e3440b9b65ff5e34863dccc2694bc5b) · [次弧 CI](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145709958303) · [最后一项 CI](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145709955658)

这组主仓 CI 记录比 Karalis–Cleveland 的 K3 第一版公开登记早 **1 小时 44 分 11 秒**。项目的偶数近一整对数幂节省已在 Lean 中得到核验，K3 的纸面稿给出了同类半平面假设下的全整数定量界。项目的全整数 Lean 定理在 12 月 8 日另行合入。 [K3 第一版登记](https://api.datacite.org/dois/10.5281/zenodo.24867496) · [全整数 Liouville 合入记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8681)

**By 14:38:42 UTC on 2026-12-05, the project’s even-target theorems and the minor-arc assembly for its reflected determinant route had successful upstream CI records.** The Möbius and Liouville theorem checks passed at 08:32:23 and 10:23:50 UTC, respectively. The minor-arc assembly entered upstream main at 14:38:09 UTC, and its last check passed at 14:38:42 UTC. This milestone predates the K3 v1 deposit by **1 hour, 44 minutes and 11 seconds**. K3 states a quantitative bound for all integer targets under its half-plane hypothesis. The project’s all-integer Lean theorems merged on December 8. [Upstream minor-arc commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e7398f631e3440b9b65ff5e34863dccc2694bc5b) · [Final CI check](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145709955658) · [K3 v1 deposit](https://api.datacite.org/dois/10.5281/zenodo.24867496)

## Zenodo 归档与引用 / Zenodo archive and citation

Zenodo 已公开归档软件版本 **v1.0.0**，包含 Lean 源码、锁定依赖、审计脚本和预印本。引用这个版本时请使用版本 DOI **10.5281/zenodo.24971842**。 [Zenodo 记录](https://zenodo.org/records/24971842) · [GitHub Release v1.0.0](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/releases/tag/v1.0.0)

Cite the archived software version using its version DOI.

> goldbach-proofs. (2026). *A Lean Formalization of the Binary Corrádi–Kátai Conjecture* (v1.0.0) [Software]. Zenodo. https://doi.org/10.5281/zenodo.24971842

## 论文 / Preprint

**A Lean Formalization of the Binary Corrádi–Kátai Conjecture**

Contributors from the Goldbach Open Conjecture Platform

预印本给出全整数与偶数定理的精确陈述、反射分解和 Type I/II 证明路线、与 Karalis–Cleveland 手稿的关系，以及独立构建与公理审计的复现方法。英文 LaTeX 源码可单独编译。 [预印本 PDF](paper/main.pdf) · [LaTeX 源码](paper/main.tex)

The preprint states the all-integer and even-target theorems, describes the reflected decomposition and Type I/II estimates, compares contemporaneous manuscripts, and records the reproducible Lean audit. [Preprint PDF](paper/main.pdf) · [Self-contained LaTeX source](paper/main.tex)

## 证明了什么猜想 / What conjecture is proved?

本仓库形式化了 **Corrádi–Kátai 猜想的二元 Liouville 情形**。当 $N$ 取遍正整数并趋于无穷时，反射相关和满足

$$
\lim_{N\to\infty}\frac{1}{N}\left|\sum_{n=1}^{N-1}\lambda(n)\lambda(N-n)\right|=0.
$$

`KcTargetThm15TwoLiouvilleAllN` 给出上述结论，`KcTargetThm15TwoMoebiusAllN` 给出将 $\lambda$ 换成 Möbius 函数 $\mu$ 的对应结论。证明使用仓库内附的 Dirichlet $L$ 函数 GRH 形式化。[Krishnamoorthy，猜想 1（式 1.6）](https://arxiv.org/html/2608.13266v1#S1.SS2)

The repository formalizes **the binary Liouville case of the Corrádi–Kátai conjecture**. The normalized absolute value of the reflected correlation above tends to zero as $N$ runs through all positive integers. `KcTargetThm15TwoLiouvilleAllN` establishes this limit, and `KcTargetThm15TwoMoebiusAllN` establishes its Möbius analogue. The proofs use the vendored GRH formalization for Dirichlet $L$-functions. [Krishnamoorthy, Conjecture 1 (equation 1.6)](https://arxiv.org/html/2608.13266v1#S1.SS2)

## 比原猜想强在哪里 / How the results go beyond the original conjecture

- **全整数的定量抵消。** 原猜想要求 Liouville 反射和除以 $N$ 后趋于零。全整数证明中的估计给出 $O(N/(\log N)^{1/2})$ 的相关和上界，从而指定了趋零的速率。`AllN` 定理在 Lean 中陈述的是由该估计推出的 $o(N)$。
- **偶数上的更快抵消。** 对任意固定的 $0<\varepsilon<1$，两个偶数版 Lean 定理直接陈述了 $O_\varepsilon(N/(\log N)^{1-\varepsilon})$，对每个充分大的偶数成立。取 $\varepsilon<1/2$ 时，这比上述全整数估计有更快的对数衰减。
- **Möbius 对应结果。** 原猜想讨论 Liouville 函数 $\lambda$。本仓库还给出了 Möbius 函数 $\mu$ 的全整数 $o(N)$ 和偶数定量界。以上 Lean 证明使用随附的 Dirichlet GRH 形式化。
- **有界根基偶数上的无条件定量界。** 手稿定理 A 对有界根基的偶数（包括 $N=2^k$）为两种函数给出同样的近一整对数幂节省。手稿采用针对这些模数的零点自由区域及 Siegel 定理。[手稿定理 A](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916)

- **An explicit decay rate at all integer targets.** The original conjecture asks for Liouville cancellation of $o(N)$. The all-integer proof estimates give a bound of $O(N/(\log N)^{1/2})$. The Lean `AllN` statements record the resulting $o(N)$ limit.
- **Faster decay at even targets.** For every fixed $0<\varepsilon<1$, the even-target Lean theorems state $O_\varepsilon(N/(\log N)^{1-\varepsilon})$ for every sufficiently large even $N$. Taking $\varepsilon<1/2$ gives faster logarithmic decay than the all-integer estimate above.
- **A Möbius analogue.** The repository also gives all-integer $o(N)$ and the even-target quantitative bound for $\mu$. These Lean proofs use the vendored Dirichlet GRH formalization.
- **An unconditional quantitative bound at even targets of bounded radical.** Manuscript Theorem A gives the same near-full logarithmic saving for both functions at these targets, including $N=2^k$, using a zero-free region for the relevant moduli and Siegel’s theorem. [Manuscript Theorem A](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916)

## 首次公开记录与证明范围 / Public chronology and scope

- **手稿定理 A（有界根基的偶数）**。项目成员 Visio-Vanitas（Chihaya Anon）的证明稿对每个固定的 $R_0$ 和 $0<\varepsilon<1$，在偶数 $H$ 满足 $\mathrm{rad}(H)\le R_0$ 时，对 Liouville 与 Möbius 两个反射相关和分别给出 $O_{R_0,\varepsilon}(H/(\log H)^{1-\varepsilon})$。它用 Iwaniec 针对这类模数的零点自由区域和 Siegel 定理，覆盖 $H=2^k$。**项目成员 Visio-Vanitas 首次公开这份证明稿的可核验时间是 2026-12-04 23:12:54 北京时间（15:12:54 UTC）**，对应 GitHub 公开推送到提交 `a44433d`。仓库于同日 23:11:43 创建。Karalis–Cleveland 的小根基论文于 **2026-12-06 22:06:26 北京时间（14:06:26 UTC）** 登记，也给出小根基目标的无条件反射抵消。**项目证明稿早 46 小时 53 分 32 秒公开**。同一份项目手稿的定理 B 与 K3 第一版在偶数 Liouville 的定量界上有重合，项目手稿比 K3 早约 **25 小时 10 分钟**。这些是公开记录的时间。[项目证明稿](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916) · [GitHub 推送记录](https://api.github.com/repos/Visio-Vanitas/goldbach-chowla/events) · [小根基论文登记](https://api.datacite.org/dois/10.5281/zenodo.24891695) · [K3 第一版登记](https://api.datacite.org/dois/10.5281/zenodo.24867496)
- **全整数证明首次进入上游主分支（北京时间，UTC+08:00）**。Liouville 原猜想的证明由 @socralee 在 **2026-12-08 11:41:31** 的 [`edfedd4e7e`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/edfedd4e7e76606267e711fb0458e2a2512f5cf5) 首次引入，**11:41:38** 经 PR #8681 的合并提交 [`3eeabcce2a`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3eeabcce2a9e37bb4b7155ce29ded9141584667b) 进入 `main`。Möbius 推广由 @saundersashley201 在同日 **12:51:57** 的 [`405c6b6aae`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/405c6b6aae358081e282bc55fea2aa89c7a76560) 首次引入，**12:52:04** 经 PR #8701 的合并提交 [`a24c018717`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a24c018717fde8485344baf75d588dbae8729592) 进入 `main`。两条上游定理的题面均有无零点半平面前提，证明体均未使用该前提，使用了 Dirichlet GRH 的形式化。显式无该前提的 `AllN` 陈述首次出现在[独立仓库提交 `6529a2e`](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/commit/6529a2e)，首个完整通过构建和审计的版本是 [`b1954dd`](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/commit/b1954dd)。Git 记录给出提交和合并时间。证明最初写成或上传的时间以及全球优先权仍未确定。
- **前人结果和首证范围**。已有工作在存在无穷多个 Siegel 零点的假设下证明了全整数 Liouville 猜想。Krishnamoorthy 的 2026 年工作给出了几乎所有整数上的估计，Pouly 的手稿给出了依赖无零点半平面的候选证明。2026-12-06 22:06 北京时间的 Zenodo 记录给出小根基偶数上的无假设 Möbius 与 Liouville 抵消结果。[早期条件性结果综述](https://academic.oup.com/imrn/article/2024/16/11865/7704606) · [Krishnamoorthy](https://arxiv.org/html/2608.13266v1) · [Pouly](https://hexagonmath.org/pdf/2611.01210v1) · [Zenodo](https://zenodo.org/records/24891695)

- **Manuscript Theorem A (even integers of bounded radical).** Project member Visio-Vanitas states an unconditional near-logarithmic saving for both reflected correlations, including at powers of two. **The first verifiable public release of our proof manuscript by project member Visio-Vanitas (Chihaya Anon) was the push of `a44433d` on 2026-12-04 at 15:12:54 UTC.** The repository had been created at 15:11:43 UTC. Karalis–Cleveland’s small-radical preprint was registered on **2026-12-06 at 14:06:26 UTC**, **46 hours, 53 minutes and 32 seconds later**. At even Liouville targets, the quantitative result of our manuscript’s Theorem B also predates the overlapping K3 v1 estimate by about **25 hours and 10 minutes**. These timestamps record public availability. [Our proof manuscript](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916) · [GitHub push events](https://api.github.com/repos/Visio-Vanitas/goldbach-chowla/events) · [Small-radical deposit](https://api.datacite.org/dois/10.5281/zenodo.24891695) · [K3 v1 deposit](https://api.datacite.org/dois/10.5281/zenodo.24867496)
- **First upstream commits for the all-integer proofs.** @socralee’s Liouville proof was introduced by [`edfedd4e7e`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/edfedd4e7e76606267e711fb0458e2a2512f5cf5) on **2026-12-08 at 03:41:31 UTC** and reached `main` at **03:41:38 UTC** in [merge `3eeabcce2a`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3eeabcce2a9e37bb4b7155ce29ded9141584667b). @saundersashley201’s Möbius analogue was introduced by [`405c6b6aae`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/405c6b6aae358081e282bc55fea2aa89c7a76560) at **04:51:57 UTC** and reached `main` at **04:52:04 UTC** in [merge `a24c018717`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a24c018717fde8485344baf75d588dbae8729592). Both upstream statements contain an unused zero-free half-plane premise, and both proofs use the Dirichlet GRH formalization. The standalone `AllN` statements first appeared in [`6529a2e`](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/commit/6529a2e). The first version to pass the full build and axiom audit was [`b1954dd`](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/commit/b1954dd). These records date the commits and merges. Original drafting and upload times and worldwide priority remain unverified.

### 早期 Lean 规约与次弧模块完成时间 / Early Lean assembly and completion of the minor-arc module

项目成员 Visio-Vanitas（千早爱音 / Chihaya Anon）在 **2026-12-04 22:28:45 北京时间（14:28:45 UTC）** 的初始提交 **`6a59896`** 中，同时保存了证明手稿与 Lean 4 源码。源码已含 22 条结构定理及有证明体的顶层规约 `goldbach_chowla_conditional_assembly`。该定理在给定典型部分界和双例外部分界时，用反射拆分推出总相关和上界 $2B_{\rm typ}+B_{\rm exc}$。这份源码随截至 **23:12:54 北京时间** 可核验的公开推送一起出现。初始版本将两项解析估计作为顶层规约的输入。 [初始提交](https://github.com/Visio-Vanitas/goldbach-chowla/commit/6a59896f4c153dd124ef23d0ad351a3af957fa23) · [顶层规约源码](https://github.com/Visio-Vanitas/goldbach-chowla/blob/6a59896f4c153dd124ef23d0ad351a3af957fa23/lean/GoldbachChowla/LichtmanCore.lean#L328) · [公开推送记录](https://api.github.com/repos/Visio-Vanitas/goldbach-chowla/events)

**2026-12-05 22:38:09 北京时间（14:38:09 UTC）** 对应平台提交 **`e7398f631e`**，由 `mapmaths` 贡献的 `ChowlaMinorArcDeterminantForm` 次弧行列式证明作为该提交直接进入上游 `main`。这一步闭合了项目单点反射行列式路线的次弧组装。**22:38:09 是这条路线的完整次弧模块首次进入主仓的时间。** 两项 GitHub 核验分别于 **22:38:17** 和 **22:38:42** 成功完成。与 K3 第一版的公开登记相比，这条 Lean 次弧组装进入主仓早 **1 小时 44 分 44 秒**。两份记录分别对应项目的次弧模块和 K3 的全整数定量论文。同日偶数 Möbius 与 Liouville 结果分别有 **16:32:12** 和 **18:22:37** 的上游证明提交。全整数定理在 12 月 8 日合入，Visio-Vanitas 手稿仓库中的端到端偶数 GRH 版本也在 12 月 8 日通过提交 `963361c` 加入。 [次弧模块提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e7398f631e3440b9b65ff5e34863dccc2694bc5b) · [核验一](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145709958303) · [核验二](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145709955658) · [手稿仓库的端到端版本](https://github.com/Visio-Vanitas/goldbach-chowla/commit/963361c85a9920abcf38ea93133ed7d69a134bfa)

The initial commit **`6a59896`** by project member Visio-Vanitas (Chihaya Anon), dated **2026-12-04 at 14:28:45 UTC**, contains both the manuscript and 22 structural Lean theorems. These include a proved top-level assembly theorem deriving $2B_{\rm typ}+B_{\rm exc}$ from supplied typical and exceptional estimates. The verifiable public push containing this code was at **15:12:54 UTC**. The platform commit **`e7398f631e`**, credited to `mapmaths` at **2026-12-05 14:38:09 UTC**, is the first commit on upstream main to contain the completed minor-arc determinant assembly for the project's reflected determinant route. Its two checks succeeded at **14:38:17** and **14:38:42 UTC**. The commit entered main **1 hour, 44 minutes and 44 seconds** before K3 v1 was publicly registered. The commit records the Lean minor-arc assembly, and the K3 deposit records its all-integer quantitative manuscript. The even-target proof commits and the December 8 all-integer merges are listed separately below. [Initial Lean assembly proof](https://github.com/Visio-Vanitas/goldbach-chowla/blob/6a59896f4c153dd124ef23d0ad351a3af957fa23/lean/GoldbachChowla/LichtmanCore.lean#L328) · [Minor-arc commit](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e7398f631e3440b9b65ff5e34863dccc2694bc5b)

### 偶数 Liouville 近一整对数幂节省 / Near-full logarithmic saving for even Liouville targets

**项目成员 Visio-Vanitas（Chihaya Anon）发布的项目手稿，比 Karalis–Cleveland 的 K3 第一版早约 25 小时 10 分钟公开。** 项目手稿的定理 B在 Dirichlet $L$ 函数无零点半平面假设下，对充分大的偶数给出 Liouville 和 Möbius 反射和的 $O_\varepsilon(H/(\log H)^{1-\varepsilon})$ 界。含手稿的可查推送为 **2026-12-04 15:12:54 UTC**，拆题 PR #8110 于 **15:16:11 UTC** 创建。Karalis–Cleveland《The number of prime factors of N − p and of p + 2》第一版（K3）于 **2026-12-05 16:22:53 UTC** 登记，给出了同类半平面假设下两种反射和的近一整对数幂节省。这项先后比较针对两份手稿共同覆盖的偶数 Liouville 定量估计。Karalis–Cleveland 的 K1 已于 2026-12-04 13:58:47 UTC 登记，其单目标双线性估计与半平面假设下的 $o(N)$ 结果早于项目手稿公开。Lin 此前已在 Dirichlet GRH 下给出全整数 Möbius 反射和的同速率估计，其可查 Zenodo 版本标注 **2026-11-29**。Guo 的 10 月 8 日手稿有公开二手书目记录。[12 月 4 日手稿](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916) · [PR #8110](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8110) · [K3 第一版元数据](https://api.datacite.org/dois/10.5281/zenodo.24867496) · [K1](https://doi.org/10.5281/zenodo.24832945) · [Lin](https://doi.org/10.5281/zenodo.24635813) · [Guo 书目记录](https://wcook04.github.io/plectis-atlas/sources.html)

Goldbach.tech 的偶数 Liouville 任务由 @socralee 完成。上游证明提交时间为 **2026-12-05 10:22:37 UTC**，GitHub 验证检查完成于 **10:23:50 UTC**。该检查对应偶数 Liouville 定量界，证明使用仓库引入的 Dirichlet GRH 形式化。[证明提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b0f517112f930f2b9a17d6316e883b0c35ab5604) · [验证检查](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145640200624)

**Our project’s manuscript, released by project member Visio-Vanitas (Chihaya Anon), predates K3 v1 by about 25 hours and 10 minutes.** Theorem B of our manuscript gives a conditional near-full logarithmic saving at even targets for both functions. Its visible push at **15:12:54 UTC** predates the first Karalis–Cleveland K3 deposit at **16:22:53 UTC on December 5**. The comparison concerns the quantitative Liouville estimate at even targets, which both manuscripts cover. Karalis–Cleveland’s K1 deposit at **13:58:47 UTC on December 4** preceded our manuscript and gave the single-target bilinear estimate and conditional $o(N)$ bounds. Lin’s earlier preprint gives the same Möbius saving at all integer targets under Dirichlet GRH. Goldbach.tech’s check of @socralee’s even-target Liouville proof completed at **10:23:50 UTC on December 5**. [Manuscript](https://github.com/Visio-Vanitas/goldbach-chowla/tree/a44433dba9584a36bcfa299051868e47a0015916) · [K3 v1 metadata](https://api.datacite.org/dois/10.5281/zenodo.24867496) · [K1](https://doi.org/10.5281/zenodo.24832945) · [Lin](https://doi.org/10.5281/zenodo.24635813) · [Verification check](https://github.com/CGandGameEngineLearner/goldbach-proofs/runs/145640200624)

## 与 Karalis–Cleveland 的证明路线对照 / Comparison with Karalis–Cleveland

**K3 定理 1.7 的证明以预印本公开，目前未见该定理经过公开的端到端形式化核验。** Zenodo 发行版只附论文 PDF，经查也未找到公开 GitHub 仓库中的对应 Lean 证明链。K3 提及的 Lean 形式化对应参考文献 [25] 的无零点半平面结果。K3 在 §8 中从该类半平面假设推出两种反射和的全整数定量界，本项目则公开了可构建的 Lean 证明和可复现的公理审计。[K3 归档](https://zenodo.org/records/24867496) · [K3 定理 1.7 与 §8](https://zenodo.org/records/24867496/files/The-number-of-prime-factors-of-N-minus-p.pdf#page=4) · [K3 所引用的 Lean 开发](https://github.com/openai/math/blob/main/lean/docs/003.md) · [本项目公理审计](Audit.lean)

**两条路线在取得关键反射双线性估计的步骤上有实质差异。** K3 §8.3 把按素数标记分解后的和归约到 K2 命题 4.5，后者扩展了 K1 定理 2.6。K1 的次弧估计使用带素数标记的算子高阶矩和随机直线模型。本项目手稿从反射行列式方程构造约化格基并处理主弧。本仓库的全整数 Liouville 证明直接调用社区 Lean 模块中的主弧、次弧、Type I 和 `typeII_total_bound` 等估计，再合成为反射相关界。两边共享 Lichtman 的典型数分解、Vaughan 型 Type I/II 分解和按模 $N$ 格类组织的行列式方法。[K1](https://zenodo.org/records/24832945) · [K2](https://zenodo.org/records/24866937) · [全整数 Liouville Lean 证明](Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean)

**K3 presents a preprint proof of Theorem 1.7 for which we found no public end-to-end formal verification.** The Zenodo deposit contains only the paper PDF, and our public GitHub search found no corresponding Lean development. K3’s reference to Lean concerns the zero-free half-plane result cited as [25]. Section 8 of K3 derives the quantitative bounds for both reflected correlations at all integer targets from a half-plane hypothesis. This repository provides buildable Lean proofs and a reproducible axiom audit. [K3 deposit](https://zenodo.org/records/24867496) · [K3 Theorem 1.7 and §8](https://zenodo.org/records/24867496/files/The-number-of-prime-factors-of-N-minus-p.pdf#page=4) · [Lean development cited by K3](https://github.com/openai/math/blob/main/lean/docs/003.md) · [Project axiom audit](Audit.lean)

**The two proofs differ substantially in how they obtain the key reflected bilinear estimate.** K3 §8.3 reduces prime-marked sums to K2 Proposition 4.5, which extends K1 Theorem 2.6. K1 controls the minor arcs through a high-moment bound for a prime-marked operator and a random-line model. Our manuscript constructs reduced lattice bases for the reflected determinant equation and treats the major arcs in that setting. Our all-integer Liouville formalization directly combines the community’s checked major-arc, minor-arc, Type I, and `typeII_total_bound` estimates to bound the reflected correlation. The two proofs share Lichtman’s decomposition, Vaughan-type Type I/II estimates, and a determinant method organized by lattice classes modulo $N$. [K1](https://zenodo.org/records/24832945) · [K2](https://zenodo.org/records/24866937) · [All-integer Liouville Lean proof](Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean)

| 环节 / Step | 本项目 / This project | Karalis–Cleveland K3 |
| --- | --- | --- |
| 零点输入 / Zero-free input | Lean 证明从随附的 Dirichlet GRH 形式化中的 `New.grh` 取得所需输入。12 月 4 日手稿的定理 A 在有界根基目标上用 Iwaniec 的零点自由区域和 Siegel 定理处理相关模数。 / The Lean proof uses `New.grh` from the vendored Dirichlet GRH development. The December 4 manuscript’s Theorem A uses Iwaniec’s zero-free region and Siegel’s theorem for the relevant moduli at bounded-radical targets. | K3 定理 1.7 将统一的 Dirichlet 零点自由半平面列为显式假设。Karalis–Cleveland 另在 12 月 6 日的小根基论文中用适合小根基模数的估计处理这一族目标。 / K3 Theorem 1.7 assumes a uniform Dirichlet zero-free half-plane. Their separate December 6 preprint handles small-radical targets using estimates for the corresponding moduli. |
| 定量结论 / Quantitative conclusions | Lean 定理给出全整数 $o(N)$ 与偶数目标上的近一整对数幂节省。手稿定理 A 给出有界根基目标上的纸面无条件界。 / Lean proves all-integer $o(N)$ and a near-full logarithmic saving at even targets. Manuscript Theorem A gives an unconditional bound at bounded-radical targets. | K3 定理 1.7 在统一半平面假设下对所有整数给出近一整对数幂节省。 / K3 Theorem 1.7 gives a near-full logarithmic saving at all integer targets under a uniform half-plane hypothesis. |

[项目手稿](https://github.com/Visio-Vanitas/goldbach-chowla/blob/a44433dba9584a36bcfa299051868e47a0015916/paper/main.tex) · [全整数 Liouville Lean 证明](Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean) · [K1](https://zenodo.org/records/24832945) · [K2](https://zenodo.org/records/24866937) · [K3 §8.3–8.4](https://zenodo.org/records/24867496/files/The-number-of-prime-factors-of-N-minus-p.pdf) · [小根基论文](https://zenodo.org/records/24891695)

## Goldbach.tech 提交者与时间 / Goldbach.tech contributors and times

2026 年 12 月 8 日，@socralee 提交的 Liouville 全整数证明和 @saundersashley201 提交的 Möbius 全整数证明通过了 Goldbach.tech 核验。平台接受的两个命题都写有无零点半平面前提。独立仓库中的 `AllN` 版本移除了证明中未使用的这个前提。

On December 8, 2026, Goldbach.tech accepted @socralee’s all-integer Liouville proof and @saundersashley201’s all-integer Möbius proof. Both accepted statements include a zero-free half-plane premise. The standalone `AllN` versions remove that unused premise.

下表时间为平台核验后发布到上游仓库的证明提交时间，统一为北京时间（UTC+08:00），精确到分钟。提交者取自相应提交的 `Contributor` 字段。链接指向平台的 `ACCEPTED` 核验记录和对应 Git 提交。公开核验记录未提供原始上传时间。

Times are the upstream Git commit times for the published, verified proofs, shown to the minute in Beijing time (UTC+08:00). Contributors are credited in the commits’ `Contributor` fields. The links identify the platform’s `ACCEPTED` records and the corresponding Git commits. The public verification records do not expose original upload times.

| 平台验收结果 / Accepted result | 提交者 / Contributor | 提交时间 / Commit time (UTC+08:00) | 核验记录与提交 / Verification and commit |
| --- | --- | --- | --- |
| 偶数 Möbius / Even Möbius | @xilin3 | 2026-12-05 16:32 | [Goldbach.tech #1796458561432309](https://www.goldbach.tech/api/records?before=1796458561432309-9999&view=summary) · [`8bab4aa9e5`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8bab4aa9e5) |
| 偶数 Liouville / Even Liouville | @socralee | 2026-12-05 18:22 | [Goldbach.tech #1796465261590118](https://www.goldbach.tech/api/records?before=1796465261590118-9999&view=summary) · [`b0f517112f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b0f517112f) |
| 小根基 Möbius / Small-radical Möbius | @furdust02 | 2026-12-08 10:54 | [Goldbach.tech #1796698445298452](https://www.goldbach.tech/api/records?before=1796698445298452-9999&view=summary) · [`cad59ee5b1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cad59ee5b1) |
| 小根基 Liouville / Small-radical Liouville | @socralee | 2026-12-08 11:32 | [Goldbach.tech #1796700634299813](https://www.goldbach.tech/api/records?before=1796700634299813-9999&view=summary) · [`11732c90b1`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/11732c90b1) |
| 全整数 Liouville / All-integer Liouville | @socralee | 2026-12-08 11:41 | [Goldbach.tech #1796701207632802](https://www.goldbach.tech/api/records?before=1796701207632802-9999&view=summary) · [`edfedd4e7e`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/edfedd4e7e) |
| 全整数 Möbius / All-integer Möbius | @saundersashley201 | 2026-12-08 12:51 | [Goldbach.tech #1796705391539048](https://www.goldbach.tech/api/records?before=1796705391539048-9999&view=summary) · [`405c6b6aae`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/405c6b6aae) |

## 数学陈述 / Mathematical statements

令 $f$ 为 Liouville 函数 $\lambda$ 或 Möbius 函数 $\mu$，记 $S_f(N)=\sum_{0<n<N} f(n)f(N-n)$，$\mathrm{rad}(N)=\prod_{p\mid N}p$。Lean 的 KC 模块使用 `Finset.range N`，其 $n=0$ 项为零。

Let $f$ be the Liouville function $\lambda$ or the Möbius function $\mu$. Write $S_f(N)=\sum_{0<n<N} f(n)f(N-n)$ and $\mathrm{rad}(N)=\prod_{p\mid N}p$. The Lean KC modules use `Finset.range N`, whose $n=0$ term vanishes.

| Lean 声明 / Lean declarations (namespace `Conjectures.Goldbach`) | 公式 / Formula |
| --- | --- |
| `BinaryChowlaLiouville`, `BinaryChowlaMoebius` | 对每个 / For every $0<\varepsilon<1$, $\lvert S_f(H)\rvert\le C_\varepsilon H/(\log H)^{1-\varepsilon}$（充分大的偶数 / sufficiently large even $H$） |
| `KcRadicalChowlaLiouville`, `KcRadicalChowlaMoebius` | 对每个固定 / For each fixed $A\ge1$, $S_f(N)=o(N)$（沿 / along $\mathrm{rad}(N)\le (\log N)^A$） |
| `KcTargetThm15TwoLiouville`, `KcTargetThm15TwoMoebius` | 统一的 Dirichlet $L$ 函数无零点半平面前提 / Uniform zero-free half-plane premise $\Rightarrow S_f(N)=o(N)$ |
| `KcTargetThm15TwoLiouvilleAllN`, `KcTargetThm15TwoMoebiusAllN` | $S_f(N)=o(N)$（所有正整数趋于无穷 / along all positive integers） |

`Results.lean` 汇总上述声明。`Audit.lean` 中的 `#check` 输出完整 Lean 类型（包括量词和阈值）。原版 `KcTargetThm15Two*` 命题的半平面前提没有在证明中使用。`AllN` 版本复制证明并删掉该前提。全整数证明取指数参数 $1/2$，给出归一化界 $O((\log N)^{-1/2})$，Lean 声明使用 $o(N)$。

`Results.lean` imports the declarations above. The `#check` commands in `Audit.lean` print the full Lean types, including quantifiers and thresholds. The original `KcTargetThm15Two*` proofs leave the half-plane premise unused. The `AllN` versions copy those proofs and remove that premise. The all-integer proofs choose exponent parameter $1/2$ and give a normalized bound of $O((\log N)^{-1/2})$. The Lean declarations state $o(N)$.

## Lean 证明与核验证据 / Lean proof and verification evidence

**全整数 Liouville 和 Möbius 定理已通过 Lean 4 内核检查。** 可复核的证明材料是本仓库的 Lean 源码及其锁定依赖。 [定理入口](Results.lean) · [公理审计脚本](Audit.lean) · [Lean 工具链](lean-toolchain) · [依赖锁文件](lake-manifest.json)

| 证据 / Evidence | 核验范围 / What was checked |
| --- | --- |
| Lean 源码 / Lean proof sources | `Results.lean` 同时导入六个上游定理、两个 `AllN` 定理及其依赖。运行 `lake build` 时，Lean 检查证明项并生成本地 `.olean` 模块。 |
| 独立构建 / Standalone build | 在独立克隆中验证源码提交 `b1954dd`，使用 Lean `v4.36.0` 和锁定的 Mathlib。Lake 输出 `Build completed successfully (19888 jobs).`，包括 `Results` 汇总模块。 |
| 命题与公理审计 / Statement and axiom audit | `lake env lean Audit.lean` 对八个相关和定理及 `New.grh`、`riemannHypothesis` 运行 `#check` 和 `#print axioms`。十项输出均为 `[propext, Classical.choice, Quot.sound]`，其中没有 `sorryAx` 或项目自设公理。 |
| 占位证明扫描 / Placeholder scan | 扫描构建与审计所用的 Lean 源码，未发现 `sorry`。正式构建范围之外的 Comparator 题面和配套配置已从当前源码树移除，可在 [v1.0.0](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/v1.0.0/Migrated/lsernau/grh-lean/grh_show_term) 查阅。 |

[独立构建所用提交](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/commit/b1954ddadc876eddcee2767309a0db4ad2ae832c)

这里的可复核 Lean 证书由**源码中的证明项、锁定的工具链与依赖、以及可重跑的审计**组成。`.olean` 是本地构建生成物。随附 GRH 项目报告了 nanoda、con-leche、con-ron 和 Comparator 的独立核验，所报告的对象是上游 GRH 项目。本仓库的全整数结果依赖其中的 `New.grh`。12 月 4 日手稿定理 A 的无条件有界根基估计属于手稿证明，项目提供了结构性 Lean 核验。 [上游 GRH 核验说明](Migrated/lsernau/grh-lean/grh_show_term/README.md) · [手稿项目的形式化范围](https://github.com/Visio-Vanitas/goldbach-chowla#status-scope-and-provenance)

The reproducible Lean evidence consists of the proof terms in the source, the pinned toolchain and dependencies, and the audit script. At source revision `b1954dd`, a standalone clone passed `lake build` and all ten `#print axioms` checks with exactly `propext`, `Classical.choice`, and `Quot.sound`. Lake generates the compiled `.olean` modules locally. The independent-checker reports concern the upstream GRH development used by this repository. The December 4 manuscript’s unconditional bounded-radical estimate is a manuscript proof with structural Lean checks. [Audit script](Audit.lean) · [Upstream GRH checks](Migrated/lsernau/grh-lean/grh_show_term/README.md)

## 依赖和核验 / Dependencies and verification

全部结论通过社区辅助模块（反射例外对、典型抵消、Möbius 补集与大位移估计、Farey 双曲线矩形、等差数列误差）依赖随附的 GRH 形式化。Levent Alpöge 与 Claude 的工作于 2026-11-20 公布。Andrew Sutherland 公开了独立核验记录，覆盖经典黎曼假设与 Dirichlet GRH 的形式化证明。Lean FRO 与 Mathlib Initiative 的联合声明确认了经典黎曼假设的 Lean 陈述与证明。数学方面的进一步解读仍在进行。[独立核验记录](https://math.mit.edu/~drew/shortgrh/) · [Lean 社区联合声明](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

All results depend on the vendored GRH formalization through the community modules for reflected exceptional pairs, typical cancellation, Möbius complements and large shifts, Farey hyperbola rectangles, and progression errors. Levent Alpöge and Claude released the work on 2026-11-20. Andrew Sutherland published independent verification records covering both classical RH and Dirichlet GRH. The joint statement by Lean FRO and the Mathlib Initiative confirms the Lean statement and proof of classical RH. Further mathematical exposition is ongoing. [Independent verification records](https://math.mit.edu/~drew/shortgrh/) · [Lean community statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Vendored GRH README](Migrated/lsernau/grh-lean/grh_show_term/README.md)

Lean is pinned to `v4.36.0` and Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
git clone https://github.com/Goldbach-Proofs/binary-goldbach-chowla.git
cd binary-goldbach-chowla
lake exe cache get
lake build
lake env lean Audit.lean
rg -n '\bsorry\b' Results.lean Audit.lean Conjectures Migrated/lsernau/grh-lean/grh_show_term/src
```

核验时，每个 `#print axioms` 应只列出 `propext`、`Classical.choice`、`Quot.sound`。源码扫描应无匹配。Windows 内存紧张时可先在 PowerShell 设置 `$env:LEAN_NUM_THREADS = '3'`。

Each `#print axioms` should list only `propext`, `Classical.choice`, and `Quot.sound`. The source scan should find no matches. On Windows, set `$env:LEAN_NUM_THREADS = '3'` in PowerShell if memory is limited.

## Credits / 署名

- 手稿、拆题与归约 / Manuscript, decomposition and reduction: 项目成员 / Project member Visio-Vanitas (Chihaya Anon), [PR #8110](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8110), 2026-12-04.
- `ChowlaReflectedExceptionalPairs`: @l1ssandra (`b5245cfb21`).
- `ChowlaTypicalLiouvilleCancellation`: @xilin3 (`3f6f61a26a`).
- `BinaryChowlaMoebius`: @xilin3 (`8bab4aa9e5`). 内联复用 / Reuses 162 lemmas from `ChowlaTypicalMoebiusCancellation`. 内联副本使用独立的辅助命名空间，以便与 Liouville 模块一起导入。 The inlined copies use distinct helper namespaces so both sets of results can be imported together. [Issue #8308](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/8308)
- `BinaryChowlaLiouville`: @socralee (`b0f517112f`).
- `MoebiusGoldbachComplement`: @wlwlw (`15193f84c5`).
- `MoebiusShiftedPrimesLargeShift`: @cediric (`dd179041b2`).
- `FareyHyperbolaRectangles`: @iryuko (`05b9590f81`).
- `GrhProgressionError`: @subfish-zhou (`bda6b09d27`).
- `KcRadicalChowlaLiouville`: @socralee (`11732c90b1`).
- `KcRadicalChowlaMoebius`: @furdust02 (`cad59ee5b1`).
- `KcTargetThm15TwoLiouville`: @socralee (`edfedd4e7e`).
- `KcTargetThm15TwoMoebius`: @saundersashley201 (`405c6b6aae`).
- GRH 迁入 / GRH migration: @NanachiKyubey, [PR #6782](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/6782), 2026-11-30. GRH authors: Levent Alpöge and Claude. Apache-2.0. [LICENSE](Migrated/lsernau/grh-lean/grh_show_term/LICENSE), [NOTICE](Migrated/lsernau/grh-lean/grh_show_term/NOTICE), [ATTRIBUTION](Migrated/lsernau/grh-lean/grh_show_term/ATTRIBUTION.md).

### References / 文献

- Krishnamoorthy, [Corrádi–Kátai conjecture statement](https://arxiv.org/html/2608.13266v1).
- Karalis–Cleveland, [record 24891695](https://zenodo.org/records/24891695), [record 24915629](https://zenodo.org/records/24915629).
- Alpöge, [Remark](https://alpo.ge/remark.pdf).
- [Goldbach task record](https://www.goldbach.tech/api/task?lemma=L-goldbach-binary-chowla-liouville).
