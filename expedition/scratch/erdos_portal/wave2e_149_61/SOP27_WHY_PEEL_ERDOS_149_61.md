# SOP-27 Why-Peel for Erdős 149 and 61

18 December 2026 · [Foundation-0/math0 PR 172](https://github.com/Foundation-0/math0/pull/172) · [pinned proofs and exact checkers](https://github.com/Foundation-0/math0/tree/87e534627841bbba07cee0e64529cda83b39c616/erdos_149_61)

BEDROCK_MARKER=YES

## Law 4 and scope

Direct HTTPS supplied [149](evidence/149.txt), [61](evidence/61.txt), and their [149](evidence/forum_thread_149.txt) and [61](evidence/forum_thread_61.txt) discussions. The [tracker](https://github.com/teorth/erdosproblems/blob/18cb92a53c57916bdff8621190fd6ef642ac58e7/data/problems.yaml) lists 149 as falsifiable and 61 as open. See [the fields](evidence/tracker.txt). Neither unrestricted question is settled by this work.

* The [live 149 display](https://www.erdosproblems.com/149) asks for $5\Delta^2/4$ at all degrees. The stronger odd target here is $\Delta^2+\lfloor\Delta/2\rfloor^2$ as in [Cranston](https://arxiv.org/pdf/2210.05915#page=20). The page still cites the [1.772 result](https://arxiv.org/abs/2007.07874). It predates [Davey et al.](https://arxiv.org/abs/2607.17421), [Wang's flag result](https://arxiv.org/abs/2611.22031), [Wang's 1.3332 preprint](https://arxiv.org/abs/2612.02357) and the December [sharp maximum-degree](https://doi.org/10.5281/zenodo.25149045) and [Ore-degree](https://doi.org/10.5281/zenodo.25143307) claims for large parameters. At four the [21 result](https://arxiv.org/abs/1806.07012) is Huang, Santana and Yu, and the [20 claim](https://doi.org/10.5281/zenodo.25165048) is Wu and Peng. The [Kostochka group paper](https://arxiv.org/abs/1507.08959) is for subcubic planar multigraphs. The [strong clique theorem](https://arxiv.org/abs/2611.38638) concerns a relaxation. None of those recent preprint certificates is assumed or independently audited. The [Davis project result](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-nesetril) already proves small-component criteria subject to a reciprocal clique input and separate centre extensions. [Lu and Feng, Theorem 2.3](https://arxiv.org/pdf/2612.09046#page=3) explicitly give the bipartite complement decomposition. The work here evaluates its costs, proves the full exterior bound and equality cases for two arbitrary links, and optimises the fractional gap in the degree-two deletion regime.
* [61](https://www.erdosproblems.com/61) concerns an induced forbidden graph. [Bucić, Nguyen, Scott and Seymour](https://arxiv.org/abs/2301.10147) improve the general subpolynomial estimate. [Five-vertex paths](https://arxiv.org/abs/2312.15333) complete the five-vertex cases. See [all paths](https://arxiv.org/abs/2610.24887v2), [the independent path work](https://arxiv.org/abs/2611.01963), [E-graph and Bird](https://arxiv.org/abs/2606.06258v3) and [Bucić, Fox and Pham](https://arxiv.org/abs/2403.08303) for the equivalences. [Hajebi](https://arxiv.org/abs/2612.06264) concerns other formulations. The [Davis lift result](https://github.com/1337isnot1337/solved-conjectures/tree/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-hajnal-lifts) gives the average-density reduction. [The earlier Paley calculation](https://erdosproblemaday.com/report/61) supplies primeness, exclusion and uniform powers. The present result is a converse for two explicit substitution classes with exact pure blocks and sharp polynomial Rödl rates. It applies to their induced-six-cycle-free subclasses. Exclusion of the six-cycle alone is insufficient to infer the tree assumption. No general single-six-cycle solution was found in this bounded search. No priority claim.

## Transfer audit

The collaborator sweep at lines 29, 157–192 and 314–315 and the open PR index were consulted. From O05, [two-row completion](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/rota-flag-block-tilings/TWO-ROW-COMPLETION.md), take Hall on two shores and isolate cycles before fitting the final pairs. Here the matching is intersection of the endpoint partition matroids. Crossing the columns of two holes supplies the two compatible cells. In the exponent calculation the rank test is on the tight rows of both polytopes at once. No implication from the full Rota conjecture is assumed.

O06, [farilyaz's chamber argument](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/searles-counterexample/PROOF.md), supplies the signed combination of homogeneous endpoints when a row changes sign. This is used for every clipping intersection. On equal shores the only exterior switch is $e(r+s)=rs$. [Quotient LP bounds](https://github.com/Foundation-0/quotient-lp-bounds/tree/0b490a456caf0bb81157b758ef9528699796d906) supplies the exact primal and dual witness pattern. [math0 PR 139](https://github.com/Foundation-0/math0/pull/139) motivates testing the lost information separately. The new programs use standard library arithmetic and import no code from those projects.

## Recursive Why-Peel

**L0 · What is measured?** For colouring, the cost is the number of induced matchings, or the cost of a fractional cover by the same classes. For a quotient, normalise each fibre's clique and stable numbers separately. Multiplication converts the target order inequality into an additive sum.

**L1 · Why do local certificates suffice?** The three complete links isolate both arbitrary links from every other colour. The exterior is bipartite in compatibility. In a substitution every clique projects to a clique, every stable set to a stable set, and each compatible selection can simultaneously take the best fibres.

**L2 · Why does the reduction retain sharpness?** Exterior independent sets fill rectangles. König converts their maximum into an attained cost. At positive support, strict convexity forces both vectors to vertices. Removing a zero coordinate is exact by heredity. Tight maximal sets must span, else a two-sided displacement is possible.

**L3 · What survives the reduction?** Two ordinary path shores couple by a normalised matching distribution. Distinct components cannot exchange an internal deficit. In the Paley graph all active triples force uniform coordinates if they span. A tight pair instead fixes the edge face and deletes its three common neighbours.

**L4 · Why is the exception genuine?** A deleted six-cycle leaves a compatible triple and must be separated from longer cycles. For odd half-order at least five, the middle offset has odd cardinality, and the half-price dual and an alternating integral packing differ. For the Paley face, 2,156 rational vertices and all 2,325 candidate pairs leave strict slack. The uniform pair on the full quotient is the equality case. A branch of the substitution tree therefore has no freedom to attain equality at unequal depths.

**L5 · What terminates the argument?** Absence of a third vertex in the common tight face certifies an edge of the polytope. Positive common support plus full rank permits no hidden perturbation. Independent path caps and a different clipping order reproduce every primitive vector. The rooted forest of cut pieces has fewer edges than vertices, which gives enough pieces with at most one child. Fibres in a power limit the improvement in sparse-set size even after independent replication.

BEDROCK_STOP=YES

## SOP-25 Surprise Inversion

The rounding loss does not come from aggregate fractional infeasibility. For the degree-two deletion family, with $N$ counting deleted cycles of order $2\bmod4$ at least ten on either link, the entire obstruction is

$$
2\chi'_s-2\chi_f(L(G)^2)=N.
$$

Thus $\chi'_s-\lceil\chi_f\rceil=\lfloor N/2\rfloor$. Four disjoint ten-cycles give 182 against 180 at degree 20. Counting vertices on the two shores adjacent to $E$ gives $5N\le\Delta$, attained up to the remainder at every degree at least six.

For the conjectured improvement of a substitution exponent, let $m=5,17$ and $h=2,3$ respectively. The single obstruction is $m(h^{-2})^p=1$. Any decrease in $p$ already fails on the uniform root. Every other full-support case for the corresponding family is strict, so no extra loss occurs at arbitrary depth. The homogeneous bound gives $\rho=1/(2p)$, and the exact polynomial Rödl exponent is $1/\rho-1$.

## Future-Back Inversion

Assume an unrestricted proof at the requested palette existed. An extension by a third incomplete link would need a replacement for the exact split into three disjoint pricing problems. The necessity test is to find a compatible pair crossing one of the formerly isolated blocks. Such pairs invalidate the additive lower certificate immediately. The reverse programme for 61 is to ask which property of a general forbidden class forces many pure blocks. Here an explicit arity bound allows the cut. Replacing it by a bound on the number of distinct adjacency patterns would still need to control how many leaves are lost to a single high-degree cut. Neither reverse programme has been completed.

## SOP-29 · Five-lens neighbour excavation

| Lens | Immediate transfer | Next test and falsifier |
|---|---|---|
| U-1, same object | Extend the hole computation to degree three. | Compute larger compatible classes first. A compatible triple outside an isolated component breaks the half-price bound. |
| U-2, dual | Preserve a matching price on the exterior after deleting another link. | Test every induced matching meeting two former price supports. Price above one invalidates the proposed dual. |
| U-3, transport | Use the pair of clique polytopes on other self-complementary Ramsey graphs. | Normalise every edge orbit. A missing orbit or a product sum above one rejects the proposed exponent. |
| U-4, formal | Check every cut by homogeneous coordinates and tight incidences. | Require closure under every crossing edge, not just feasibility of listed points. A missing intersection defeats completeness. |
| U-5, export | Pass from exact blocks to approximate blocks on other hereditary classes. | Quantify the error per vertex before taking unions. Average purity alone can leave a vertex adjacent to every other block. |

## Evidence and delivery

[The exact certificate](ERDOS_149_61_CERT.json) is byte-identical to the public file and its [SHA-256 sidecar](ERDOS_149_61_CERT.json.sha256) records 8e2e62115e139575f2699a073016b8ea7868448c015e05c48cd40274af7cefce. The two colouring programs compare every degree and palette in enumeration order, then the integral and doubled fractional costs on explicit hosts. The two quotient programs compare six product profiles, and the Paley programs compare every face point and counts by support. Their different rational power envelopes are both sufficient. The 333,331 checks count finite cases, including repeated isomorphism types, with 325,170 exact cross-checks and 30 source mutations killed. The algebraic arguments and the pure block proof are written proofs, not formal verifications.

The runs under python3 -I -B, python3 -I -O -B and python3 -I -B -W error have identical output SHA-256 9aa33aaab681bdf12d8b57a0f7a1a7f8332f3a6594eefb1a4adb6ba3cb9082a5. The [PR record](evidence/pr.json), [other changed files](evidence/after.json), [commit](evidence/commit.json) and [review status](evidence/review.json) are retained. Only erdos_149_61/ changed. GitHub reports MERGEABLE and REVIEW_REQUIRED. Hosted workflows were skipped with the commit directive because the repository otherwise rebuilds all Lean results. No hosted checks were reported. No local Lake builds, GPU runs, model weights or third-party pull requests. The public prose was checked with apros.
