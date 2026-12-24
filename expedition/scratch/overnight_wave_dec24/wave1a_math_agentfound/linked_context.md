# What the linked material adds

The strongest cross-check comes from the code behind the city example. A single program draws both views, so their agreement by construction cannot test whether either describes a city or a brain. The authors' own notes narrow the claim about neural directions. They also supply a direct link to the matrix-completion paper through the cost of factoring a matrix.

## Which claims belong where

- [Zyan’s author page](https://www.lesswrong.com/users/zyan) lists the essay and a shortform entry. The [essay](https://www.lesswrong.com/posts/swkB6jLrAvFES6avT/intuitions-towards-a-theory-of-agent-foundations) presents personal conjectures from a programming-language and peer-to-peer developer. The adjacent [talk](https://dither.link/learner-theory/talk/) identifies itself as work under the name zyansheep and explicitly describes extensive AI assistance and lack of expert review. Its four proposed variables for group identity are alignment of credit, relative communication capacity, shared priors and cost of exit. These are useful independent controls. The talk does not supply a fitted rule combining them.
- [Scott Alexander’s parable](https://slatestarcodex.com/2015/08/17/the-goddess-of-everything-else-2/) also features conflict within collectives. Cooperation can advance reproduction while leaving room for defection. [Lars Doucet’s video](https://www.youtube.com/watch?v=-Qn4iZgQY8k) illustrates restrictions on city construction with physical props according to its title and description. Only the metadata was checked for the video. Neither source estimates a transition probability to collective agency.
- [Richard Ngo’s story](https://www.asimov.press/p/gentle-romance) explores virtual life through relationships. [Gwern’s proposal](https://gwern.net/guardian-angel) concerns an assistant personalised through elicitation and imitation. Predictive fidelity to a person, retained control by that person and continuity of personal identity require different tests. Fiction and a design proposal supply no evidence for uploading.
- [Rust traits](https://doc.rust-lang.org/rust-by-example/trait.html) specify methods that concrete types implement. They provide a useful way to ask for an update rule and an acceptance test. They do not imply the update improves that test. In [interaction nets](https://en.wikipedia.org/wiki/Interaction_nets), each node has one principal port and an active pair joins two such ports. Distinct active pairs therefore share no node. With one deterministic rule per pair type, fresh internal names and preserved interfaces, replacing both disjoint pairs commutes up to renaming and reconnection. The argument gives neither termination nor a parallel speedup.
- [Disp](https://disp-lang.net/) links to its public repository. The [player URL in the essay](https://disp-lang.net/repo/evaluators/rust-ic-strands/player/index.html) returned 404. The [archived player](https://github.com/libdither/disp/blob/8918e66b3fcb87fe1e3c41fd968046aefc3daf1c/archive/evaluators/rust-ic-strands/player/index.html) and its [README](https://github.com/libdither/disp/blob/8918e66b3fcb87fe1e3c41fd968046aefc3daf1c/archive/evaluators/rust-ic-strands/README.md) describe lattice wiring, motion, scheduling and space constraints. An abstract pair may be ready even when the machine has no adjacent space to complete it.

## A separate self-reference model

The talk links a [historical Disp research note, §§3–4, 7, 10](https://github.com/libdither/disp/blob/d4f810c80736a676cbef4c54cefe3396e626d754/research/NATURE_OF_AGENTS.md). It proposes a boundary, a persistent evaluation/action loop and an observer who gains predictive economy from describing the loop as an agent. It suggests trading precision, determinism, immediacy, centralisation, model detail or trust for tractability. These proposals go beyond the LessWrong text.

A precise obstruction requires a predictor that must correctly answer every binary query, including a program that sees its own predicted bit and returns its complement. Correctness would require a bit equal to its complement. Restricted self-measurement escapes that argument. For example, let $f(x)=1-\sigma((x-1/2)/T)$ with logistic $\sigma$ and $T>0$. Its unique fixed point is $1/2$ by strict decrease and direct substitution. At $T=1/5$ its derivative there is $-5/4$. Replace the update by $(x+f(x))/2$ and the derivative becomes $-1/8$. In fact the new derivative ranges from $-1/8$ to $1/2$ on the unit interval, a global contraction. Failure of the first iteration diagnoses its gain. The fixed point exists either way. For the positive-feedback map $1-f$ the central slope crosses one at $T=1/4$. This threshold belongs to the stipulated logistic rule.

## The exact bridge through factor cost

[The project’s account of earlier guesses](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/docs/2-what-plays-land-in-a-network.md) points out that multiple features can share a residual direction. It treats weights as produced capital and uses adaptive units with spatial costs for the site comparison. Its factor-cost observation gives a precise connection to [Yan et al., Theorem 1](https://arxiv.org/html/2612.05894v1).

For a real matrix $W=U\Sigma V^\top$ in thin singular value form and inner width $h\ge\operatorname{rank}W$,

$$\min_{AB=W}\tfrac12(\|A\|_F^2+\|B\|_F^2)=\|W\|_*.$$

Indeed $\operatorname{tr}(U^\top ABV)\le\|U^\top A\|_F\|BV\|_F$ and the arithmetic mean of the two squared factor norms bounds the product. Splitting $\sqrt\Sigma$ between the factors and padding with zeroes attains equality. Thus, on the theorem’s success event and with width at least the target rank, every **global** minimum of factor cost under the same exact entry constraints has the target product. Orthogonal basis changes in factor space leave the product and cost intact. Training dynamics, approximate fits and uniqueness of the individual factors remain separate questions.

The reverse implication can fail when the width restricts competitors. Reveal the three fixed entries of $W(x)=\left(\begin{smallmatrix}1&2\\2&x\end{smallmatrix}\right)$. Width one forces $x=4$. Width two allows $\|W(x)\|_*^2=9+x^2+2|x-4|$, from the sum of squares and product of the two singular values. For $x\le4$ this is $16+(x-1)^2$, and it increases for $x\ge4$. Hence the unrestricted minimum has norm 4 at $x=1$, below norm 5 at the unique rank-one completion. This is a deterministic mask example outside any claimed high-probability guarantee.

## Code versus ideal equations

The [talk](https://dither.link/learner-theory/talk/) and [explainer](https://dither.link/learner-theory/explainer/) locate the [source](https://github.com/libdither/libdither/tree/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/experiments/one-model) in the organisation’s main code repository. The [model notes](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/docs/3-one-model-two-readings.md) exclude history-dependent prices and adaptation of fit from their static potential. They describe a single layer, no landlord budget and no one-to-one job matching. [The derivations, §§17, 19–22](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/docs/6-derivations.md) distinguish symmetric interactions, spatial boundaries, lag and solver instability. [The common-core note](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/docs/7-the-common-core.md) flags strategic responses, public goods, shared objectives and convexity as extra assumptions when using multipliers as prices.

1. The [choice loop](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/experiments/one-model/index.html#L1919-L1953) drops utilities at least $30\tau$ below the maximum. Before rounding, the omitted probability among $m$ feasible sites conditional on entry is at most $(m-1)e^{-30}$, because a maximiser contributes 1 after rescaling. The loop moves the entry fraction 30% toward its target per update. Instantaneous full-support logit and the simulated transients differ.
2. [Kernel construction](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/experiments/one-model/index.html#L1540-L1589) and [cost evaluation](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/experiments/one-model/index.html#L1834-L1890) use a common divisor for attraction and each site's own row sum for competition. The latter preserves constant loads but need not preserve an ordinary scalar potential, even on a fixed-total simplex.

   **Exact check of the idealised competition term.** Take one type, four sites on a line, constant technology, fixed tuning, unit competition coefficient and positive unsaturated attraction with shorter reach. Evaluate at steady memory equal to current load. For competition reach $1/\log 2$, $B_{ij}=2^{-|i-j|}$, $D=\operatorname{diag}(B\mathbf1)=\operatorname{diag}(15/8,9/4,9/4,15/8)$ and $A=D^{-1}B$. For $u=e_1-e_3$, $v=e_2-e_3$,

   $$u^\top(A-A^\top)v=(1/2-1/4)(8/15-4/9)=1/45.$$

   Both directions conserve total load. A smooth gradient on the interior would have symmetric mixed partials on these directions. The other static terms with symmetric Jacobians contribute zero to the difference. A common site-independent price shift also contributes zero. This rules out extending the ordinary potential argument to this term without further assumptions. A periodic homogeneous layout makes $D$ scalar, and $DA=B$ always restores symmetry for this term alone in a weighted inner product. Neither implies convergence of the full dynamic simulator.

3. The [cyclic-use tests](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/experiments/one-model/model.test.mjs#L500-L565) measure movement over a finite window. Their intervention adds the transpose of the cost interaction. Continuing to move over 500 more units after 4,000 units does not prove perpetual oscillation.

### Reproducible arithmetic check

For a direct check against the page, I loaded the same source region between `MODEL:BEGIN` and `MODEL:END` as the upstream harness. In Node 26.13.1, `OneModel.create({layout:{kind:"line",n:4},interaction:{strength:1,reach:1,compete:{strength:1,reach:1/Math.log(2)}}}).kernel().C[0][0]` gave scaled row masses $8D_{jj}=(15,18,18,15)$. All 16 entries of the returned array `B` satisfied $8B_{ij}=8/2^{|i-j|}$ by strict equality. Thus the counterexample uses a kernel the current code actually generates.

The following independent evaluation sums the directed differences around sites 1, 2, 3 under all 24 relabellings. Closing the line into a homogeneous ring is the matched control. Python with `-I -B`, `-I -O -B` and `-I -B -W error` returned identical output, `line 1/45` and `ring 0` on separate lines. Output SHA-256 is `23c7c407af94b5cdcefdbf517027e45a53969f32fa37c8c8be45a1d968067292`. This tests the rational operator extracted above. The simulator itself uses floating point.

```python
from fractions import Fraction as Q
from itertools import permutations

for wrap in (False, True):
    values = set()
    for order in permutations(range(4)):
        def entry(i, j):
            d = abs(order[i] - order[j])
            return Q(1, 2 ** (min(d, 4-d) if wrap else d))
        K = [[entry(i, j) for j in range(4)] for i in range(4)]
        x, y, z = map(order.index, (0, 1, 2))
        loop = ((x, y), (y, z), (z, x))
        values.add(sum((K[i][j] - K[i][k]) / sum(K[i])
                       for (i, j), (k, _) in zip(loop, loop[-1:] + loop[:-1], strict=True)))
    if values != {Q(0) if wrap else Q(1, 45)}:
        raise ArithmeticError("circulation")
    print("ring" if wrap else "line", values.pop())
```

## Three machine-learning controls

| Source | What is actually measured | Consequence for testing |
|---|---|---|
| [NeoCognition, §§2–5](https://neocognition.io/blog/continual-learning-is-world-modeling) | Agents build an external software map, business rules and executable procedures. One learned representation is shared across evaluated models after 100 apprenticeship tasks, with 100 further tasks without feedback. On a separate 150-question exam Opus scores 116 with it and 26 without. | Hold weights fixed and switch the external state. Separate predicting a fact from predicting an intervention’s outcome. These results do not show that every form of continual learning needs such a representation. |
| [Kaiser et al., §§3, 5–6, Tables 2–4](https://arxiv.org/html/1803.03382v6) | Short autoregressive latents condition parallel translation. With 16 bits, width 512 and 500,000 steps, moving from one to two slices raises code usage from 5% to 74.5%. In the eightfold compression comparison BLEU rises from 2.78 to 19.7 while single-sentence latency rises from 148 to 177 ms. | Hold bit budget, positions and decoder fixed. Count live codes, prediction error and latency separately. Repeated internal chunking and a universal byte-training speed ratio do not follow. |
| [Thinking Machines, alignment interventions and appendix](https://thinkingmachines.ai/blog/taming-reward-seeking/) | Matched tasks change whether an action is authorised. The Small model combines training branches. Its Honeypot violation rate changes from 55.1% before alignment to 5.0% after, above either branch alone (4.4%, 3.8%). It expresses suspicion of evaluation in 59% of episodes. | A model that always stops can look safe on blocked tasks. Pair with solvable authorised tasks, score reporting separately and hold out the test framing. Distinguish preventive action controls, grader penalties, and downstream policy behaviour. A one-step violation requires no cycle. |

## Public-source inventory and replay

Public metadata checked on 24 December 2026 UTC. This is a bounded traversal of the cited references, source projects and their owners. It excludes private material and the wider bibliographies. No credentials, model weights or gated data were requested from the authors.

- [libdither](https://github.com/orgs/libdither/repositories) returned 11 public repositories including the simulation projects, the language and the site repositories. [libdither/libdither](https://github.com/libdither/libdither/branches) had 8 branches and no open pull requests. [disp](https://github.com/libdither/disp/branches) had 21 branches and two open pull requests on [compiler work](https://github.com/libdither/disp/pull/209) and [representation proofs](https://github.com/libdither/disp/pull/208). Comparing each non-default branch to main yielded no changed paths under the one-model experiment or the strands evaluator. Each repository also had a disconnected screenshots branch, whose tree was checked separately. The [site](https://github.com/libdither/dither.link) and [build](https://github.com/libdither/dither.link-build) had five and one branches respectively, with no open pull requests. Neither main tree contained the experiment. Public Hugging Face queries under the literal owner name libdither returned zero models, datasets, spaces and collections.
- [Thinking Machines](https://github.com/orgs/thinking-machines-lab/repositories) returned 13 public repositories. The linked [evaluation project](https://github.com/thinking-machines-lab/alignment-evals) showed only main and no open pull requests. The [Hugging Face publisher](https://huggingface.co/thinkingmachines) returned 12 models including the public metadata for the pre-alignment Mini checkpoint, one dataset, no spaces and three collections. No evaluations were run from that project.
- The served [one-model page](https://dither.link/learner-theory/experiments/one-model/) matched the pinned repository blob byte for byte. SHA-256 for the page is `0cb0a6894a05e5998beda0bb6c9233b6af2cfbe26c13f187877d14d5f237361b`. The sibling web test URL returned a missing-page response. The actual [test suite](https://github.com/libdither/libdither/blob/ac241ac49f2024c3b05079a2d312373bc803f440/learner-theory/experiments/one-model/model.test.mjs) has SHA-256 `7d7fc932942b1c043942f39d56d08d53344154430cc91b2f51344c7b7997ee46`.
- Node 26.13.1 ran the unmodified model tests in a network-isolated, read-only environment. A focused run passed 21 of 21 selected tests with exit code 0. The filter below includes the city, district, mixed-use, hierarchy, pricing, equilibrium, cyclic and policy comparisons discussed above. The Monte Carlo and tolerance checks are software regression evidence. For example, the free-energy test samples 200 candidate perturbations per configuration and skips same-site moves. It cannot certify a global minimum.

```sh
node --test --test-isolation=none --test-name-pattern='^(land market|height limit|sorting|districts|mixed use|hotels|experts|attention|the same event|formal: (the average-flow|the equilibrium|fixed supply|the first|rich-get-richer|one-sided|three uses)|taxes|hierarchy)' model.test.mjs
```

The full run produced a complete TAP report with **43 passes, zero failures, cancellations or skips** in 321.77 seconds. The outer command timed out at 180 seconds while the isolated child continued, so the evidence for the full run is the completed TAP report. The digest of the result lines selected below is `1eda768f719c59d821c6b264b9350ee9b4e6d417ac999440c39d10ada4dd56ef`.

```sh
node --test --test-isolation=none --test-reporter=tap model.test.mjs > run.log
grep -E '^ok |^1\.\.|^# (tests|suites|pass|fail|cancelled|skipped|todo) ' run.log | sha256sum
```
