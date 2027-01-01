# How often can a random flow in a no-slip cube break down?

**1 January 2027 UTC · Mathematical physics · Sixteen research drafts generated with OpenAI Codex for independent review**

[Seven-page proof](reduction.pdf) · [Arbitrarily late singularities](late.pdf) · [One Gaussian perturbation](perturb.pdf) · [After breakdown](after.pdf) · [Near the initial time](epochs.pdf) · [Lean theorem](Sampling.lean) · [Scope and replay](UPSTREAM.md) · [Critical data at a wall](endpoint.pdf) · [Control cost](control.pdf) · [All cutoffs](prefixes.pdf) · [Survival probabilities](rarity.pdf) · [A widening interval of singular viscosities](window.pdf) · [Matching time bounds](typical.pdf) · [Global regularity at large viscosity](global.pdf) · [Verification notes](VERIFICATION.md)

[John Baez’s Post-Millennium Problem 5](https://johncarlosbaez.wordpress.com/2026/12/29/post-millennium-problem-5/) asks whether a randomly started and steadily stirred fluid in a no-slip cube stays smooth almost surely. Only the inputs use finitely many modes. The motion obeys the full three-dimensional Navier–Stokes equations.

**We propose a negative answer to generic regularity, conditional on a compact stable returning family in whole-space $L^4$.** This is Hypothesis 1.3 in [H](typical.pdf) and Hypothesis 1.2 in [S](paper.pdf), extracted from Theorem 1.5 and Lemma 7.6 of [OpenAI’s Paper V](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/paper.pdf). One stable family suffices for every probabilistic breakdown claim below. The analytical proofs need independent review. Only specified parts have been checked in Lean.

## The short route to the counterexample

Fix **one** viscosity and **one** positive deadline. Under the whole-space return assumption, for every sufficiently large $N$ there is an open set of the two coefficient lists with no regular $L^4$ trajectory through that deadline. It has strictly positive Gaussian probability and contains a point with zero force. The argument works on every nonempty bounded open set with the Dirichlet Stokes operator defined by its form. See [C, Theorem 1](reduction.pdf).

The [connected Lean proof](Sampling.lean) takes the stable class and explicit hypotheses on the linear and bilinear operators of a physical system. It proves the return comparison and its iteration, uses the actual product Gaussian law, and negates the almost-everywhere claim. The no-slip verification of those hypotheses is on paper in [C, Sections 2, 3 and 5](reduction.pdf). See [UPSTREAM.md](UPSTREAM.md) for which dependencies were replayed and which questions still require mathematical review.

## Can an unforced flow have a last singularity?

**A proposed counterexample to eventual regularity in weak $L^3$.** In the whole space, assume the same return as in C. Given a compact interval of positive viscosities and $\eta>0$, we construct a single smooth unforced start with $|a(x)|\le C/(1+|x|)$. All local energy solutions agree and are regular initially. At every sufficiently large $t$, each has a singular time in $(t,(1+\eta)t)$. The late-time assertion survives any solenoidal finite-energy perturbation of the initial velocity. The datum itself has **infinite energy**. Singularities may escape to spatial infinity. This addresses the endpoint singled out by [Bradshaw and Tsai](https://arxiv.org/pdf/1907.00256#page=6). See [L, Theorem 1.2](late.pdf).

**Singular forward discretely self-similar solutions.** For every dilation factor $\lambda>1$ the same hypothesis gives a singular forward solution. At fixed sufficiently large critical Morrey bound the least weak $L^3$ norm for such a singular solution has order $(\lambda-1)^{-1/3}$ as $\lambda\downarrow1$. Every singularity is at distance at least $c\sqrt t/(\lambda-1)$ from the origin. Both lower bounds in [L, Theorem 1.3](late.pdf) are independent of the return. The proof uses partial regularity on an orbit of singularities.

## What can happen after the first breakdown

**Many separated singularities in Baez’s original experiment.** Fix a sufficiently large constant $k$ and viscosity $k N^{1/6}$. Assuming the returning family, with probability at least $1-N^{-2}$ for large $N$, **every Leray–Hopf continuation** has at least $c_k N$ singular points, their spatial coordinates separated by at least $N^{-1/3}$, before time $C_k N^{-5/6}$. This also holds with no force. The times may coincide and the points can differ between solutions. See [D, Theorem 1.1](after.pdf).

The proposed lower bound is stable against an arbitrary square-integrable force chosen after seeing the initial list. In the range in D, with $d=\nu^2 N^{-1/3}$, the number of separated singularities plus the squared-force integral divided by $\nu^3 N^{1/3}$ is at least $cN e^{-C d}$. For a class of continuations that include the interior dissipation defect in the global energy inequality, D also proves an upper count without a blowup assumption and a conditional lower count in prescribed regions and time windows. The viscosity in this experiment grows with $N$.

**A separate result for rough finite-energy starts.** In [E, Theorem 1.3](epochs.pdf), assuming the same return, a prevalent set of initial velocities forces positive-time singularities approaching every point of the initial slice in every Leray–Hopf continuation. The same data work for all viscosities and all bounded solenoidal forces in the stated class. In each fixed interior region and each window $[r^2,2r^2]$ the proposed lower bound for suitable continuations is $c/(r\log^2(1/r))$ locations at spatial separation $r$, for all sufficiently small $r$. Every suitable flow has $o(1/r)$ such locations, without the return assumption.

Here prevalence means one compactly supported random perturbation succeeds almost surely after adding any fixed background in the energy space. The exceptional perturbations may depend on the background. This gives no claim about an arbitrary infinite Gaussian law or the Hausdorff dimension of singularities in positive time.

**A single Gaussian perturbation.** Under the return, for each fixed finite-energy $h$ a centered Gaussian $X$ with full support and arbitrarily small expected energy can be chosen **independently of $h$** so that almost surely every Leray–Hopf solution from $h+tX$ has singularities approaching every initial point. This holds simultaneously for every nonzero real $t$ and every positive viscosity. The probability-one event may depend on $h$. For suitable solutions the separated counts have exponent one on a set of scales of density one. [A](perturb.pdf) also gives a closed infinite-dimensional subspace with singularities from every nonzero member and a category result for covariances. The position choices used to construct the Gaussian are fixed before the draw.

## A common survival event, a control cost and a boundary theorem

Three companion papers address different parts of the same experiment.

* **One set of good draws.** Use the same lists for every cutoff $1\le m\le N$ and every $\nu\ge B m^{1/6}$. The probability that **all** these flows stay regular is at least $\exp(-C N e^{-cB^2})$. Under the return assumption it is at most $\exp(-c N e^{-CB^2})$. Here $B$ is sufficiently large and constants can differ. The lower bound works even when the two lists are tapered after the draw within a bounded variation budget. [G, Theorem 1.1](prefixes.pdf) resolves the simultaneous viscosity question left in R.
* **The price of keeping a flow regular.** After observing the white initial coefficients, one may apply any square-integrable force, with every spatial mode available. At viscosity $k N^{1/6}$ with fixed sufficiently large $k$, the proposed infimum of the time integral of squared $L^2$ force is of order $N^{11/6}$ with high probability. Only the lower bound uses the return. It applies even to surviving a short deadline. The upper bound brings the motion to rest permanently. For a steady force the corresponding infimum of the **norm** is of order $N^{4/3}$. See [F, Theorem 1.1](control.pdf).
* **A fixed viscosity in a different law.** Give the initial mode of Stokes eigenvalue $\lambda_j$ standard deviation $\lambda_j^{-1/4}$. Keep the independent white steady force, or use no force. Under the return hypothesis, at any fixed sufficiently large viscosity almost surely every sufficiently high cutoff fails by time $C/(\nu N^{2/3})$. For this law the high-probability global regularity bound starts at order $\sqrt{\log N}$ without that hypothesis. [F, Theorem 1.2](control.pdf) treats the continuum of spectral powers on the same draw. The question of typical breakdown at fixed viscosity for **white initial coefficients** remains open.
* **A critical estimate for no-slip walls.** [K, Theorems 1.1 and 1.2](endpoint.pdf) propose a version of Koch–Tataru small-data theory for a no-slip cube, half-space, right dihedral angle and octant. This part needs no blowup result. It takes the divergence of a matrix of bounded mean oscillation, identified by its action on compact solenoidal tests. Uniqueness is in a small ball of the stated space of paths. See [the 2023 boundary question discussed by Lenz and Tolksdorf](https://www.analysis.mathematik.uni-mainz.de/files/2023/10/2023_11_16-Oberseminar_Lenz.pdf). Corollary 9.2 predicts radial and vertical speeds comparable in supremum norm to $\Gamma^2/\sqrt t$ for a weak vertical filament of circulation $\Gamma$ ending at a wall. No claim of priority or outside verification is made.

## The original two Gaussian draws

Draw the first $N$ coefficients of the initial velocity and the steady force independently from the standard normal distribution. Write $T_N(\nu)$ for the maximal lifetime of the solution continuous in $L^4$ at viscosity $\nu$, with value $\infty$ for global regularity. Set

$$
 b_N=N^{1/6}\sqrt{\log N},\qquad \tau_N=N^{-5/6}/\sqrt{\log N}.
$$

* **The probability of global regularity.** For every sufficiently large fixed $K$, at viscosity $K N^{1/6}$ we propose that the probability of staying regular forever is between $e^{-C_K N}$ and $e^{-c_K N}$. More generally let $d=\nu^2 N^{-1/3}$. For $N,d$ sufficiently large,

$$
 \exp(-C N e^{-c d})\le \Pr(T_N(\nu)=\infty)
 \le \Pr(T_N(\nu)>\Lambda/(\nu N^{2/3}))\le \exp(-c N e^{-C d}).
$$

Only the final inequality uses the stable family. The lower bound comes from adjusting a small number of low Stokes modes to cancel the long-time effect of nonlinear stress, then bounding the Gaussian measure of the image under the original sampling law. The construction is for each viscosity separately. See [R, Theorem 1.1](rarity.pdf).

* **A widening interval of breakdown, conditionally.** For some fixed $K_0,\kappa_0,c,C>0$ and all sufficiently large $N$, with probability at least $1-N^{-2}$ the same draw satisfies

$$
 c\,\frac{\nu}{N\log N}\ \le\ T_N(\nu)\ \le\ \frac{C}{\nu N^{2/3}}
 \quad\text{for every } K_0 N^{1/6}\le\nu\le\kappa_0 b_N.
$$

The ratio of the endpoints tends to infinity. The lower endpoint has the order of the product of the initial root-mean-square speed and the shortest wavelength. See [W, Theorem 1.1](window.pdf). Only the upper time estimate uses the stable family.

* **Matching time bounds near the upper end, conditionally.** Fix any $0<\kappa_1<\kappa_2<\kappa_*$ for some $\kappa_*>0$. For all sufficiently large $N$, with probability at least $1-N^{-2}$, the time $T_N(\nu)$ lies between $c\tau_N$ and $C\tau_N$ for every $\nu\in[\kappa_1 b_N,\kappa_2 b_N]$. The smaller time bound holds without the stable family for every compact interval of positive viscosity multipliers. See [H, Theorem 1.1 and Corollary 8.1](typical.pdf).
* **A global upper bound without a blowup hypothesis.** For all sufficiently large $N$, with probability at least $1-N^{-2}$, the solution is global for every $\nu\ge K b_N$. See [U, Theorem 1.1](global.pdf).
* **The largest singular viscosity, conditionally.** For any coupling across cutoffs with these marginals, almost surely for every sufficiently large $N$,

$$
 c b_N \le \sup\{\nu>0:T_N(\nu)<\infty\} \le C b_N .
$$

* **Rare breakdown above that scale.** For every $\nu\ge K b_N$, the probability of finite-time breakdown lies between $\exp(-C\nu^2 N^{-1/3})$ and $\exp(-c\nu^2 N^{-1/3})$. Only the lower bound uses the stable family. That lower bound already applies to loss by $C N^{-2/3}/\nu$. See [U, Section 6](global.pdf).

These results apply as well to random initial velocity with **no force**. Constants are independent of $N$. We do not assume that loss is monotone in viscosity. The viscosity interval grows with $N$. For this white initial law the fixed-viscosity question as $N$ tends to infinity, the sharp prefactor, long-time dissipation and the Clay problem remain outside the claim.

## Where to read

| Paper | Result | Source |
| --- | --- | --- |
| [C · From a returning family to failure of almost-sure regularity](reduction.pdf) | The short proof for a single viscosity, with the analytical hypotheses of the connected Lean theorem | [TeX](reduction.tex) |
| [L · Unforced flows with singularities at arbitrarily late times](late.pdf) | Eventual regularity, the weak $L^3$ endpoint and the cost of a short scaling period | [TeX](late.tex) |
| [D · After the first breakdown](after.pdf) | A lower count in every weak continuation and a cost for suppressing singularities | [TeX](after.tex) |
| [E · How many singularities appear near the initial time?](epochs.pdf) | A packing bound for every suitable flow and a prevalence result for rough initial data | [TeX](epochs.tex) |
| [A · One Gaussian perturbation for every finite-energy background](perturb.pdf) | A translated Gaussian law, linear subspaces and generic covariances | [TeX](perturb.tex) |
| [K · Small critical data with walls, edges and corners](endpoint.pdf) | No-slip critical estimates, the boundary trace and a perpendicular vortex filament | [TeX](endpoint.tex) |
| [F · The cost of preventing a singularity](control.pdf) | Lower and upper bounds on control cost, arbitrary pulses and the critical Gaussian law | [TeX](control.tex) |
| [G · One Gaussian event for every cutoff](prefixes.pdf) | A probability estimate uniform over all prefixes, larger viscosities, spectral powers and tapers | [TeX](prefixes.tex) |
| [R · How rare is global regularity?](rarity.pdf) | Two-sided survival estimates and a construction of global solutions by adjusting the low modes | [TeX](rarity.tex) |
| [W · A widening interval of singular viscosities](window.pdf) | Loss at the scale $K_0 N^{1/6}$ and simultaneously throughout an interval with diverging endpoint ratio | [TeX](window.tex) |
| [H · High-probability breakdown](typical.pdf) | The two-draw experiment, a local test for loss and the threshold for seeing a specified pattern | [TeX](typical.tex) |
| [U · Global regularity above the Gaussian viscosity scale](global.pdf) | Uniform local Stokes estimates, high-viscosity regularity, the supremum and the far tail | [TeX](global.tex) |
| [S · Steady forcing from rest](paper.pdf) | The return argument at receding walls and control by a fixed laboratory force | [TeX](paper.tex) |
| [T · Prescribing the first interior singularity](targets.pdf) | Intrinsic coordinates, continuity and targeting a single event | [TeX](targets.tex) |
| [P · Short-time breakdown under a steady Gaussian force](probability.pdf) | Starting from rest and the frozen spatial white-noise limit | [TeX](probability.tex) |
| [M · Simultaneous first singularities](simultaneous.pdf) | Arbitrary nonempty finite interior first sets at a prescribed small time, from rest with one steady force | [TeX](simultaneous.tex) |

## Why the probability can approach one

At a fixed positive multiple of $b_N$, the rescaled Gaussian coefficients at the shortest wavelength are of order $1/\sqrt{\log N}$. A particular order-one local velocity pattern is unlikely. There are order $N$ candidate balls. The sum of squares of local changes is controlled by the coefficient change, so the Euclidean norm of the match scores concentrates even though the balls are dependent. In [H](typical.pdf) the decisive analytical step is Proposition 6.1. If the solution were regular through the deadline, local energy bounds would protect the pattern from a possibly large exterior well enough to force a return to a singular profile. A different region could break down earlier.

At the lower end of the new interval in [W](window.pdf), there can be too much energy on some patches for that uniform argument. The proof counts patches visited by a large amount of energy during the entire time interval. It groups them by connected components and estimates the pressure contribution of each source on the side of the boundary where it can be controlled. A Gaussian estimate over disjoint connected sets then ensures at least one match survives the exclusions. The exclusion set may depend on the whole hypothetical regular flow.

[U](global.pdf) treats the other end of the viscosity range. A Neumann test in a thin layer at the walls bounds the pressure error in a local Stokes estimate. The random linear velocity is then controlled both at its largest points and by fourth moments on larger balls. These averages supply the logarithmic gain needed to control the nonlinear correction up to the diffusion time of the entire cube.

## Fixed viscosity and a steady force from rest

Pick a positive viscosity, a ball strictly inside the cube and an arbitrarily short positive deadline. For every sufficiently large finite mode count, the draft proves the following implications.

* **Random data.** A nonempty open set of initial-velocity and steady-force coefficients leads to an interior singularity in that ball before the deadline. Every such open set has positive probability under the Gaussian sampling rule. It can contain a pair with zero force.
* **Starting from rest.** Given any finite bound on the initial velocity in the Stokes form norm, a single open set of steady forces works for every initial velocity within the bound, including zero. The required mode count can depend on the bound.
* **Prescribed observations.** Fix any finite number of the lowest velocity and force coefficients in advance, within any prescribed bounded set. One open set of the remaining coefficients works for every such choice. This uses the first construction.

The conclusions hold throughout a small interval around the chosen viscosity. With the additional preparation theorem in Paper V, one may prescribe any compact interval of positive viscosities. A single viscosity suffices to contradict the conjectured probability-one statement.

The original proof gives no effective numerical threshold. The probability paper below obtains the cutoff scale for forcing from rest. Neither result settles the separate energy dissipation inequality or gives an unconditional resolution of the Clay problem.

## Short times and prescribed singularities

### How rare is early breakdown?

[Probability paper](probability.pdf) · [LaTeX](probability.tex)

Start from rest. Draw the independent Gaussian force coefficients once and keep the force fixed. Write $P_N(h)$ for the probability of loss of mild regularity by time $h$. For fixed positive viscosity and force amplitude, small $h$ and $N$ at least a sufficiently large constant times $h^{-3/2}$, the proposed bounds are

$$
\exp(-C h^{-3/2})\ \le\ P_N(h)\ \le\ \exp(-c h^{-3/2}).
$$

**The upper bound is unconditional. The matching lower bound uses the stable family.** This determines the exponent, leaving the leading constant unknown. A sharper upper estimate shows that the probability decays faster if $N h^{3/2}$ tends to zero.

Theorem 8.1 couples all the forces using successive prefixes of one Gaussian sequence. Without any blowup hypothesis there is positive probability of global mild regularity at every cutoff, including the infinite spatial white-noise limit. Under the stable-family hypothesis another positive-probability event gives early breakdown for every sufficiently large cutoff at once. The times and unique interior locations converge to those of the infinite force. This noise is drawn in space once and frozen in time.

**Baez also randomizes the initial velocity.** Corollary 7.1 gives a separate lower bound for his two-draw experiment. The matching short-time estimates above apply to the experiment starting from rest. Papers W, H and U address the two-draw experiment using the growing viscosity scale.

### Can one steady force prescribe the first event?

[Exact targeting paper](targets.pdf) · [LaTeX](targets.tex)

Under the stable-family hypothesis, in a no-slip cube starting from rest, one can hit a given interior point at a given sufficiently short time. The singular site is unique in the interior. With the target-curve form of Paper V’s Theorem 1.1, choose several distinct positive viscosities, distinct interior points and sufficiently short times in fixed ratios. A single finite-mode steady force gives each experiment its assigned first point and time. It can preserve regularity for another compact set of viscosities over an arbitrarily prescribed multiple of that short time scale. Only neighborhoods of the prescribed events are assigned positive probability.

### Can several points fail together?

[Simultaneous first singularities](simultaneous.pdf) · [LaTeX](simultaneous.tex)

Assume the same single family. Choose any nonempty finite set of interior points, one positive viscosity and a sufficiently small time $h$. One steady force from rest gives exactly this interior singular set at the first loss, at time $h$. Its norm is $O(h^{-3/4})$, and it uses only mode indices between two constant multiples of $h^{-3/2}$. A separate lower bound without any blowup hypothesis shows that every force attaining that cost order and causing loss by $h$ must place a fixed fraction of its energy in a band on that scale.

With the common-time preparation in Paper V, Theorem 1.1, the same force can assign different finite sets to finitely many viscosities, with times in fixed ratios. Points can be shared even when the times differ. It can also keep a disjoint compact set of viscosities regular over a prescribed multiple of the time scale. This is a deterministic construction. Exact coincidence is not assigned any positive probability.

## How the original transfer works

**Walls.** A solution in a large box can resemble a singularity-forming whole-space solution up to a regular time and still miss the singularity. Section 3 proves that a neighborhood returns to itself on a smaller scale. It compares an entire unit of linear Stokes evolution at each restart, so the argument needs only domain-independent Hilbert-space estimates. Any small remainder that escapes to distant parts of the box contracts after rescaling.

**Steady force.** Sections 5–6 use an accelerating frame. A spatial pattern fixed in the laboratory sweeps past the observer, producing a short impulse. An inverse Abel integral designs the pattern. The proof localizes the accelerating background to keep its energy finite and puts it back before transferring to the cube.

**Independent result.** Theorem 6.2 uses neither blowup nor viscosity preparation. In the whole space, over any compact positive-time interval on which the target is regular, a fluid starting from rest under one smooth compactly supported steady force can approximate the vorticity of a smooth, compactly launched unforced flow on a fixed observation ball in the accelerating frame. This holds to arbitrary spatial derivative order, uniformly for a compact range of positive viscosities with a common regular interval.

## Reproducible checks

| Files | Scope |
| --- | --- |
| [Abel.lean](Abel.lean) · [StableReturns.lean](StableReturns.lean) · [Lean log](lean-run.txt) | Scalar integral identity, abstract restart and open-set probability arguments |
| [check.py](check.py) · [Run log](check-run.txt) | Exact symbolic change of frame, independent polynomial-ray tests of Abel inversion, powers of scale and transcript checks |
| [Events.lean](Events.lean) · [Gaussian.lean](Gaussian.lean) · [Lean log](addenda-lean-run.txt) | Abstract continuity, reduction to Brouwer, logarithmic exponent from two bounds, and Gaussian measure of a translated symmetric set |
| [check_addenda.py](check_addenda.py) · [Run log](addenda-check-run.txt) | Rational arithmetic for the kernel and probability estimates, plus transcript consistency |
| [Patterns.lean](Patterns.lean) · [GlobalBounds.lean](GlobalBounds.lean) · [Lean log](estimates-lean-run.txt) | Euclidean scores, probability conversion under tail inputs, Borel–Cantelli, absorption, time integral and the two contraction arguments |
| [Simultaneous.lean](Simultaneous.lean) · [Lean log](simultaneous-lean-run.txt) | Exterior iteration and the joint Schauder and clipping argument using the pinned OpenAI proof of the compact convex fixed point theorem |
| [check_frontier.py](check_frontier.py) · [Run log](frontier-check-run.txt) | Scaling and pressure exponents, probability and kernel budgets, exact finite checks and transcript consistency |
| [Cells.lean](Cells.lean) · [Lean log](window-lean-run.txt) | Excess above a component allowance, Lipschitz estimates, absorption of the exceptional energy and selection of a surviving cell |
| [check_window.py](check_window.py) · [Run log](window-check-run.txt) | Wall powers, corrected energy identity and finite tests of the estimate over disjoint collections |
| [GaussianSlice.lean](GaussianSlice.lean) · [Lean log](rarity-lean-run.txt) | Volume on each slice, integration of the density, and the Gaussian measure comparison given the analytic displacement bounds |
| [FreeContinuation.lean](FreeContinuation.lean) · [Argument](TRANSFER.md) | Two nonlinear contractions, convergence under local observations and comparison of the free paths for the next return |
| [check_rarity.py](check_rarity.py) · [Run log](rarity-check-run.txt) | Powers, test counts, filter telescoping, density examples and transcript consistency |
| [Sampling.lean](Sampling.lean) · [Hypotheses and replay](UPSTREAM.md) · [Transcript](transfer-lean-run.txt) | From a stable class and explicit operator estimates to failure on a positive-probability open set under the joint Gaussian law |
| [Kernel replay](KernelReplay.lean) · [Log](kernel-replay.txt) · [Inventory](check_transfer.py) | Twelve selected roots including the direct negation of almost-sure regularity under the listed assumptions |
| [StressBoxes.lean](StressBoxes.lean) · [ControlCost.lean](ControlCost.lean) · [CutoffEvents.lean](CutoffEvents.lean) · [Log](boundary-lean-run.txt) | Carleson estimate, energy and control bounds and joint spectral multipliers. [Checks](check_boundary.py) |
| [MarkedRegions.lean](MarkedRegions.lean) · [EpochCounts.lean](EpochCounts.lean) · [Log](continuation-lean-run.txt) | From the local tests and energy inequalities to counts, the limiting estimate, energy iterations and midpoint separation. [Checks](check_continuation.py) |
| [SingularOrbits.lean](SingularOrbits.lean) · [GaussianProbes.lean](GaussianProbes.lean) · [Log](recurrence-lean-run.txt) | Orbit spacing and time windows, weighted exceptional levels and surviving trials. [Checks](check_recurrence.py) |
| [Verification notes](VERIFICATION.md) · [Checksums](SHA256SUMS) | Source pins, review targets, limitations and replay commands |

Independent review is particularly important for the return at receding walls in S, the complementary pressure test in W, the local pattern test in H, the pressure identity in U, long-time cancellation in R and the exterior estimates in M. See the [verification notes](VERIFICATION.md) for the exact inputs, order of limits and remaining questions.
