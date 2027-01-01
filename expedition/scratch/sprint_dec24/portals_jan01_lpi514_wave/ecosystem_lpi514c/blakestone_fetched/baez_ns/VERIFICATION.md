# Dependencies, review targets and reproducibility

**Research checkpoint • 1 January 2027 UTC • Proposed conditional proof**

For the generic regularity question, read [the short proof](reduction.pdf) and [formalization notes](UPSTREAM.md). For rates, start with [the survival estimates](rarity.pdf), [the widening interval](window.pdf), [the joint experiment](typical.pdf) and [the viscosity upper bound](global.pdf). The [original manuscript](paper.pdf) proves the return used for the breakdown claims. This document separates outside statements, new deductions and machine checks. No independent referee report is claimed.

## The connected proof

The [short reduction](reduction.pdf) gives a direct argument for the original regularity question at any one prescribed viscosity and deadline. [Sampling.lean](Sampling.lean) gives an actual Gaussian product law and an open set of failure, with a stable class and the three groups of analytic assumptions in the theorem statement. [UPSTREAM.md](UPSTREAM.md) links those hypotheses to their written proofs and gives build commands with the exact source pins. This conditional release includes a separate replay of twelve selected roots in an empty Lean kernel environment. That check alone does not supply the existence of a stable class or establish the no-slip instance of those hypotheses. The rate estimates in R, W, H and U are separate arguments.

## Weak $L^3$ and Gaussian perturbations

[Unforced flows with singularities at arbitrarily late times](late.pdf) works with **local energy solutions**. The infinite energy of the examples matters. The uniform local energy theorem and the far pressure convention come from [Bradshaw and Tsai](https://arxiv.org/abs/1907.00256). The existence of a solution inheriting a prescribed forward dilation uses [their earlier construction](https://arxiv.org/abs/1510.07504). The proof in Section 4 that bounds the length of a singular orbit needs no blowup theorem. In the unbounded-center case translate first, take **one** compactness limit, then approximate every point of a segment by powers of the dilation. An estimate only for bounded centers would miss this case. The placement proof needs compactness on expanding balls and uniform bounds on the outer annulus. The line packing in Section 5 bounds the critical Morrey norm **before** the isolation radii are fixed. Prescribing a time window here does not prescribe an exact singular time.

[One Gaussian perturbation for every finite-energy background](perturb.pdf) uses E with the weighted initial test in Section 2. Review the step from $l^{7/4}$ to $C l^{5/3}$ and the choice of a slower expanding radius. The disjoint larger balls within a family control a deterministic rough background at all levels together. Other families are handled by positional averaging, followed by a deterministic choice of all centers. Keeping random locations in the final draw could give a mixture of Gaussian laws with different covariances. Sites surviving the fixed deterministic background must be chosen **before** the trials. Exponentially small later removals can depend on the outcome. The statement for an arbitrary fixed background cannot have a common event for all backgrounds, because one could cancel the whole sample.

[SingularOrbits.lean](SingularOrbits.lean) proves the interval and orbit estimates and the implication for every sufficiently late observation time given hits in geometric windows. [GaussianProbes.lean](GaussianProbes.lean) proves weighted summability of lost levels, the density implication, a finite second moment estimate and the count after arbitrary bounded removals. The [transcript](recurrence-lean-run.txt) has fourteen declarations using only standard axioms. These modules are independent of the earlier ones. The [symbolic and finite checks](check_recurrence.py) and [run log](recurrence-check-run.txt) include the full differential scaling, exact orbits, a failed order of selection and all pairs of subsets through size nine. Neither the compactness argument nor the Gaussian construction is certified by these checks.

## Singularities in weak solutions

[After the first breakdown](after.pdf) gives a count for the original finite Gaussian lists. The time-dependent control can use any mode. The proposed lower bound for the **total** count uses only the Leray–Hopf conditions. Mark every cell containing an interior singular point. A compact test disjoint from the marks has the **local energy identity**. Subtract it from the global inequality. The key sign would fail if one only subtracted an inequality. For an upper count or lower counts confined to chosen windows the proof instead assumes a nonnegative interior defect and the global energy inequality with that defect included, equation (10). The paper proves existence in that class. A small-action conclusion counts failure of local $L^\infty_t L^4_x$, which agrees here with failure of local essential boundedness for bounded forces.

Review the zero-trace test in D, Lemma 2.1, the complementary cutoff in Proposition 3.1, the mixed norm and rescaled restart in Proposition 4.1 and the order of choices in Lemma 5.1. The pressure pairing in the wall test is $-\int P_E\operatorname{div}\psi$. The sign of this term was misstated in an early test script. The test and the explicit cancellation in the manuscript now agree. One check derives pressure from the divergence of the convective term for two exact stream functions and independently contracts against the Hessian of each Fourier test. It checks the six zero boundary traces and all 526 nonzero pressure modes. This example alone supplies no estimate for general flows.

[Singularities near the initial time](epochs.pdf) treats an infinite-dimensional space of rough data and a different meaning of typicality. Its upper bound, existence and regular-gap argument need no returning family. Its placement lemma and corresponding prevalence and category results on singularities do. In E, check the harmonic primitive and the local energy inequality in Section 2, the change from global to local $L^2$ in Section 4 and the passage to a fixed positive restart time in Proposition 5.2. Every Leray–Hopf solution must have a singularity **somewhere** in the larger cylinder by contradiction to regularity throughout it. The smaller cylinder at a specified time uses the extra local inequality. No claim is made that all solutions have the same singular points. Section 6 uses one shared translation of all levels for each parameter test, followed by a countable intersection. Neither the count nor the closure at time zero establishes a positive Hausdorff dimension in positive time.

Two checks import the previously released [ControlCost.lean](ControlCost.lean). [EpochCounts.lean](EpochCounts.lean) gives a limiting row-and-column argument under the scaled mass hypothesis, both energy iterations and some of the grid estimates. [MarkedRegions.lean](MarkedRegions.lean) gives the defect sign, absorption, covering, a lower bound for sites or control and window accounting given the normalized inequalities. Read the [three transcripts](continuation-lean-run.txt) and [separate tests](check_continuation.py) with their [output](continuation-check-run.txt). The 13 new declarations and six rechecked prerequisites use only standard Lean axioms. The PDE, the construction of a prevalent measure and the full statistical statements are written arguments.

For a fresh replay with the Lean 4.19 and Mathlib revision specified below, work in the folder containing these five Lean sources and put its absolute directory first on the Lean search path before the Mathlib paths. On a POSIX shell with the Mathlib directory in `mathlib` one can use

```bash
export LEAN_PATH="$PWD:$(cd "$mathlib" && lake env printenv LEAN_PATH)"
for name in ControlCost MarkedRegions EpochCounts SingularOrbits GaussianProbes
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$name.olean" "$name.lean" || exit 1
done
python check_continuation.py
python check_recurrence.py
```

On Windows separate search paths by a semicolon. The two imports refer to the locally compiled `ControlCost.olean`.

## Dependency map for the original paper

| Conclusion in the draft | External mathematical input beyond standard analysis |
| --- | --- |
| Theorem 1.1(i), positive probability at a prescribed viscosity, and Corollary 6.4 | One compact stable returning family, Hypothesis 1.2 |
| Theorems 6.3 and 1.1(ii), steady force from rest | The same Hypothesis 1.2 |
| Any prescribed compact interval of positive viscosities at once | Add Hypothesis 1.3, preparation at a common time |
| Lemma 5.1 through Theorem 6.2, including the regular vorticity approximation | Neither hypothesis |

### What was read in the release

The source is [OpenAI’s 31 December release, family 388](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md#december-31-2026), specifically the [28 December edition of Paper V](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/paper.pdf). The version used has Git commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, PDF blob `e4058c38624ae7ec6871987aa750c78468541c6f` and PDF SHA-256 `d1630a63c33c36d78e56c044fc393aef64e28ee4796bb64260a92440befe07ec`.

1. Paper V, p. 4, Theorem 1.5 supplies a moving class of transverse rank four. The rank formula gives $q=0$.
2. Pages 22–23 give the scale and tracking conventions, including the nonzero compact set of poses. A setting $(1/2,0,Y)$ has launch slice $Y$.
3. Page 28, Lemma 7.6 applies to data in the full solenoidal $L^4$ space, which is essential for a weak limit without a global energy bound. Use the compact family of those settings, take tolerance below $1/8$ and reduce the neighborhood radius. Equations (7.1) and (7.3) give a common rate and starting scale for tracking. This is the uniformity in Hypothesis 1.2. Existence of one singular solution or mere openness of an unspecified blowup set would not justify this step.
4. Page 2, Theorem 1.1 supplies the optional extra input. At inverse viscosity $c$ use target $p/c$ on the compact interval of interest, extend continuously to zero at $c=0$, and choose the approximation tolerance for the largest $c$. A small interval about one viscosity only needs ordinary continuity.

This checks how the stated results imply the hypotheses. The stable cascade and its auxiliary papers have not been certified in this project. If the construction fails, the implication from the explicit hypothesis remains available for review, and Theorem 6.2 is unaffected.

### Scope and nearby work

* [Baez, 29 December 2026](https://johncarlosbaez.wordpress.com/2026/12/29/post-millennium-problem-5/) specifies a no-slip cube, independent Gaussian coefficients in a finite Stokes basis and a steady force. The proposed contradiction concerns the first bullet, generic regularity. The second bullet asks for a separate lower bound on long-time dissipation.
* [Goel, version 2, 26 December 2026](https://github.com/david44hello/paper_navier_stokes_no_slip_singular_points) treats prescribed first singular sets in smooth bounded no-slip containers under a different profile assumption. The original paper permits corners and leaves open additional singular points. The subsequent targeting papers prove exclusion of other interior sites. It concerns an open set of finite-mode data and forcing from rest. No priority claim is made for the general idea of localizing a singularity behind no-slip walls.
* [OpenAI’s earlier forced construction](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf) uses a time-dependent force. Here stationarity in the laboratory is essential.
* This repository previously examined [finite initial observations](https://github.com/blakestone-x/math/blob/7979aa12cd4e1befd4661486e57627af8473ff53/Mathematical-Physics/OpenAI-NavierStokes-RemoteRapidBreakdown-ExactInitialObservationNonidentifiability-20261231/paper.md) and [terminal spectra](https://github.com/blakestone-x/math/blob/7979aa12cd4e1befd4661486e57627af8473ff53/Mathematical-Physics/OpenAI-NavierStokes-ReturningProfiles-ExactLogPeriodicTerminalSpectralLaw-20261231/paper.md) in the whole space.
* Searches for work on the Baez conjecture, steady forcing from rest, no-slip localization and open sets of singular data did not identify an earlier proof of this exact implication. This is a limited search. Recent unpublished results may overlap.

## Points most likely to invalidate an argument

**Continuity up to a regular time does not prove blowup.** A cutoff of a whole-space solution, or convergence on each fixed interval ending before its singular time, leaves the last scales uncontrolled. Proposition 3.1 obtains a single return with uniform clearance and force thresholds. These thresholds persist under iteration.

**The box can carry nonvanishing data far away.** Strong global convergence of a bounded sequence in $L^4$ would be unjustified. Only the local free paths converge. Split off the small global defect, solve its own nonlinear integral equation, and use local convergence of its Picard iterates to make the mixed stresses small. The pure defect remains in the estimate and pays the factor $\lambda^{1/4}$ at the next scale.

**The next restart needs its full free path.** Applying a putative domain-independent $L^4$ Stokes bound directly to the nonlinear error could hide a boundary assumption. Equation (10) reuses the original integral equation with an extra diffusion time on each term. This is the key step to check at a nonsmooth boundary. The zero extension is used for comparison, without asserting it solves the whole-space equation across the walls.

**Initial and final times matter in the accelerated frame.** The initial velocity is zero. The approximation only begins at a strictly positive time. The discarded initial time layer has small nonlinear integral because the stress kernel has power $-7/8$. After a positive restart the free response is small by integration by parts even though the instantaneous source is large.

**The auxiliary background can have very large global norm.** First fix the Abel cutoff, then the translation speed parameter. Choose a finite late visit where drift scaling suffices. Only then choose a large finite spatial cutoff, iterate in moving coordinates, and restore the background at smaller scales with that cutoff fixed. Taking an infinite-volume limit for the physical background would destroy the energy argument.

**The probability event must have thickness.** A single mode vector or a draw with exactly zero force has Gaussian probability zero. The proof obtains open neighborhoods in both coefficient factors. A nonempty open set already contradicts almost-sure universal regularity at one fixed viscosity. The fixed-low-mode statement is a statement about the law of the remaining independent coordinates.

## The first two follow-up papers

The [targeting paper](targets.pdf) and [probability paper](probability.pdf) use the original paper at [commit 9bec26f](https://github.com/blakestone-x/math/commit/9bec26f2b264baa7f107602136302a8cc15b8a28). Its proofs and logs have been preserved.

| Claim | Input and decisive step |
| --- | --- |
| Unique interior site and full approach to the pose set | Hypothesis 1.2. Start a fixed number of visits earlier, compare through a regular time, then send that number to infinity. This removes a bounded global defect. A local curl representation and a weighted integral estimate handle the complement of the core. |
| One prescribed point and time from rest | Hypothesis 1.2. Strict visits persist under small perturbations. The first time is intrinsic by uniqueness of the mild solution and the site by interior boundedness away from it. The resulting continuous error map satisfies strict signs on the faces of a box. |
| Several distinct viscosities and sites with a common force | Also use the continuous target-curve statement of Paper V, Theorem 1.1. Its special case in the original paper alone does not encode different targets for different viscosities. Choose the comparison horizon before the forces, the late visits after all forces, and finally the physical scale. |
| Upper bound for early loss from rest and positive probability of global mild regularity at all cutoffs | Independent of the blowup hypotheses. The density lemma pairs an operator bound on each Fourier band with an integrated trace bound on the same band. The spectral gap controls large times. |
| Lower probability bound from rest, coupling, and the separate bound for random pairs | Hypothesis 1.2. No viscosity preparation needed. The regular visit comes from Theorem 6.3 of the original paper, with an additive error controlled by the integrated Stokes response. The translation cost uses only a finite set of coordinates. |

### What needs particular care

* **Two orders of limits.** The profile proof fixes the number of steps back before taking a subsequential limit. The uniform bound in Hypothesis 1.2 is needed because the limiting whole-space datum can change when that number increases.
* **A mixed stress may be large near the event.** The multi-viscosity comparison stops at a fixed regular visit. The inactive flows can be large. At a sufficiently small visit length their normalized contributions are small. The distance between the physical boxes and the shrinking physical scale control the mixed terms before the visit.
* **A Gaussian force in infinitely many modes has no finite global energy norm.** Applying the finite deterministic force tolerance in the original paper directly to its tails would fail. Lemma 4.1 of the probability paper replaces it by the time integral of the norm of the diffused force. At a restart, a steady forcing term integrated up to that restart and propagated further is exactly an integral over a shifted interval.
* **The lifetime argument alone does not locate an event.** Section 6 of the probability paper gives a lower bound in the infinite limit by stability of regular paths. Section 8 separately extends the return proof using the semigroup path, proves interior continuity of the linear response and establishes convergence of locations and times on the constructed common event.
* **The two sampling laws differ.** The matching exponential order concerns forcing alone from rest. For Baez’s joint draw the small initial-velocity event costs an additional factor. That manuscript alone gives no matching joint upper bound or typicality theorem. H and U below study the two random inputs in a growing-viscosity regime.

The additional literature check included searches for static spatial white noise in three-dimensional Navier–Stokes, Gaussian short-time breakdown probabilities and exact steady-force targeting in bounded domains. Random forces resampled in time and stochastic transport are different models. An earlier result with this exact scope was not located. The search cannot exclude overlap with unpublished or newly posted work.

## The joint Gaussian law and the large-viscosity bound

[H](typical.pdf) and [U](global.pdf) keep Baez’s standard normal coefficients in both lists, in any real orthonormal Stokes eigenbasis ordered by eigenvalue. The order estimates are proposed proofs. Constants are existential. The analysis uses the maximal lifetime in $C_tL^4$, equivalent here to continuation in the strong class for the finite spectral data. No assumption of smoothness through nonsmooth corners is part of the solution concept.

| Conclusion | Input | Main points to challenge |
| --- | --- | --- |
| Initial regularity up to order $\tau_N$ for each positive viscosity multiplier | No blowup input | H, Propositions 3.3 and 4.2. Control the localized derivative and form norms before any possible first loss. |
| Breakdown throughout a small positive interval of viscosity multipliers | One uniform return | H, Proposition 6.1 and Lemma 7.2. An isolated launch forces loss somewhere. It suffices that some region fails. |
| Global regularity for every viscosity above $K b_N$ with high probability | No blowup input | U, Proposition 2.1, Theorem 3.2 and Proposition 5.1. The resolvent needs a pressure estimate on every scale. A spatial fourth moment saves a logarithm. |
| Supremum of the singular viscosities is comparable to $b_N$ almost surely eventually | One uniform return for the lower estimate | U, Corollary 1.2. Intersect two measurable events for each cutoff, then apply the first Borel–Cantelli lemma. There is no measurable-selection assumption for individual singular viscosities. |
| Bounds of exponential order at every viscosity above $K b_N$ | One uniform return for the lower estimate only | U, Section 6. Enlarge the Gaussian thresholds together for the upper estimate. For the lower estimate translate one velocity pattern into a centered joint event. The force need not be shifted. |

### Independent analysis to check in H

1. **Large local energy with finite time and constants independent of the box.** In H, $p$ must be strictly below $3/2$ to get $q>1$. The local energy estimate uses only a power $R^{-\alpha}$ of the observation radius in front of the cubic unknown. The linear data can lose $R^\alpha$ once. Repeating that loss on the unknown energy terms would prevent the argument. The supremum over patches is outside each mixed norm.
2. **Pressure and the time derivative at walls.** The Stokes pressure comes from a boundary potential of vorticity, with no differentiation along an edge. The near, absolute kernel estimate precedes a trace interpolation. An arbitrary divergence right inverse alone need not have a small projected time derivative. Subtract a smoothing of its compact solenoidal projection before localization. Verify that the inputs differentiated in time have mean zero, and that the inputs differentiated in space have zero trace.
3. **Why a quiet region stays quiet.** One cannot rely on total energies being uniformly bounded after scaling. First let the observation radius grow along a putative sequence of counterexamples. Interior recentering then produces a globally finite-energy limit. The pressure tails and initial energy must vanish in the local energy inequality. The limit is zero. Strong $L^3$ convergence alone would leave room for missed peaks. Lemma 5.1 gives the required uniform smallness up to time one after a correction across the initial face.
4. **Cutting off only after the estimates.** The error inside the pattern is harmonic up to a caloric curl with distant sources. Between the core and the cutoff use the preceding vanishing lemma and the integrated stress kernel. The forbidden whole-space equation in H, Section 6 has an additive path *inside* the tensor. It uses the same return method as M, Lemma 3.1. This avoids any assumption about dependence of a singular time on a remote background.
5. **Ordering the constants.** Choose the target and its bandwidth, then the compact interval of viscosity multipliers and a bound $M$ independent of the eventual fixed radius. Next choose the radius and accuracy in the deterministic test. Only then take the number of modes large. The centered field has small expected norm on any one fixed ball. Its Lipschitz constant is independent of the radius. These are different facts.
6. **Dependence.** The candidate patches observe the same Gaussian vector. Squaring and summing local norm changes over disjoint balls uses orthonormality. The Euclidean norm of the scores is Lipschitz without a factor $\sqrt m$. Using the sum of scores instead would only work up to half the exponent. The exact threshold in Remark 7.3 is for the occurrence of the chosen pattern. It is not an optimal threshold for the PDE.

For the Stokes estimates compare [Tolksdorf, Theorem 2.6](https://arxiv.org/pdf/1703.01091#page=5) on the Lipschitz-domain range, [Maz’ya and Rossmann, Section 5.5](https://arxiv.org/pdf/math-ph/0412073#page=38) on convex polyhedra and [Costabel and McIntosh, Corollary 3.4 and Remark 3.5](https://arxiv.org/pdf/0808.2614#page=11) on the support-preserving divergence inverse. H combines fixed-cube results with a proposed localization proof. None of these references by itself supplies the large observation-scale estimate used in H.

### Independent analysis to check in U

* **What crosses the wall.** In the resolvent test subtract a wall-layer field from a Neumann gradient. The difference has zero trace, whereas each wall-layer piece is only tangent to the physical wall. Tangency allows a different pressure average on each piece. The volume term with the stress has no trace requirement. Check the sign using $\operatorname{div}(\nabla u-F-pI)=\lambda u-f$.
* **Why the pressure error can be absorbed.** Mean zero of the pressure test yields a dipole gain at large distances. The wall layer in a shell of radius $d$ costs order $(d/R)^2$ radius-$R$ patches. The contribution has the summable factor $R/d$ times $\sqrt R$. The cutoff derivative contributes $R^{-1}$. For small radii use a bounded covering of the fixed large absorption radius.
* **The logarithmic endpoint.** A high-probability maximum bound alone does not yield the claimed contraction. One needs both terms in the fourth-moment estimate, and a separate norm for the nonlinear correction. The borderline integral is bounded by $C(1+\log(1+L^2)/\log N)$. For the semi-infinite time interval restart at $L^2$, using the gap and the small remaining linear path. All viscosity multipliers use the same underlying Gaussian bounds.

For related bounded Stokes estimates see [Geng and Shen](https://arxiv.org/abs/2408.03844), [Shen](https://arxiv.org/pdf/2609.02552) and [Abe](https://arxiv.org/abs/1406.5274). No novelty claim is intended for a bounded solenoidal semigroup estimate in isolation. U also needs the localized estimate for general tensor inputs.

## The widening interval

[W](window.pdf) extends the lower end of the original simultaneous interval from a fixed positive multiple of $N^{1/6}\sqrt{\log N}$ down to a sufficiently large constant times $N^{1/6}$. It uses one returning family, the whole-space test and local regularity lemma in H, and the Stokes bounds in U for the lower lifetime estimate. The estimates in W do not require the global local-energy bootstrap of H, Proposition 4.1.

### What to check independently in W

1. **Wall contribution, Lemma 2.1.** The quantity subtracted in the interior is a time integral of the Stokes pressure gradient. The Neumann test is tangential on the walls. Its normal component vanishes to first order in distance from each nearest face. This keeps the divergence correction small even in a layer of thickness $L^{-3/10}$. The four exponents in the proof are all strictly below $-1/8$.
2. **Visits and energy, Lemma 3.2 and Proposition 4.2.** The sum of the cellwise peak energies is generally much larger than the peak of the sum. Divide the energy localized with a squared cutoff by the regularized square root before counting visits. The total energy estimate later takes only one synchronized time supremum.
3. **Pressure cancellation, Lemma 4.1.** For the part generated far outside the chosen union, integrate by parts on the union. For the part generated inside and near it, pass to the complementary cutoff before partitioning. Only then do the separate pressure means cancel. A direct subtraction of different means on each interface cell can change the integral. When a component contains the walls, subtract the interior corrected identity from the global energy identity.
4. **Surviving patch, Proposition 5.1.** The incoming influence is an integral in time with spatial weight of order distance to the power $-4$. Absorb its harmonic pressure by time integration on an inner ball. Establish small energy on the annulus before applying local regularity up to the initial face.
5. **Choice of constants, Sections 6–8.** Choose an initial energy allowance $B$ above the cost of the target. Choose the component cutoff $A_0$ after $B$, and the spatial cell size after $A_0$. The maximal rescaled coefficient size is small only after all of these choices. It remains positive independent of $N$. The proof chooses cells after looking at a putative regular flow, while the measurable tests are all finite tests of the initial coefficients.

[Cells.lean](Cells.lean) proves eight deterministic statements. They include the maximum over a finite menu of collections given a quadratic bound for each, a normalized version of the final absorption and the use of a column sum to select one surviving cell. The pressure, energy and Gaussian concentration estimates remain written arguments. [The additional audit](check_window.py) checks a polynomial identity in all relevant derivatives, the rational wall and counting exponents and numerical inequalities with integer bounds for square roots. Its finite graph uses face adjacency to test many disjoint packings on twelve vertices. It does not certify the unbounded graph estimate. The [log](window-check-run.txt) also records a consistency check on the [Lean transcript](window-lean-run.txt).

## Survival probabilities

[R, Theorem 1.1](rarity.pdf) bounds both the probability of being regular forever and the probability of being regular at a specified short deadline. The lower bound needs U's analytical estimates. The upper bound also requires the return hypothesis.

1. **Upper bound, Section 2.** Reuse the expectation and Lipschitz estimates inside W, Lemmas 6.1 and 7.1. Take deviations at the scale of the square root of the number of matches. The number of cells discarded by the deterministic argument of W is smaller, with an exponentially small exceptional probability. Above the small multiple of the transition scale, the one-ball translation in U works with any fixed positive lower multiplier.
2. **Smooth cutoff, Section 3.** The pressure estimate in U, Proposition 2.1 is independent of the sector angle before absorption. Choosing a radius of order the inverse square angle costs only a polynomial in the inverse angle. This matters when passing to smooth spectral cutoffs on bounded solenoidal fields in expanding cubes.
3. **Starting event, Section 4.** The number of restrictions is linear in $N$. The time derivative controls the expectation of the supremum over a time slab. The tests are symmetric and convex. Apply the [Gaussian correlation inequality](https://arxiv.org/abs/1512.08776) to their intersection. A finely discretized space-time net with a high power of $N$ would not give the needed probability.
4. **Adjusted equation, Section 5.** The adjustment is a free evolution from a finite sum of eigenfunctions. For late observation times combine the two kernels on the early half of the time integral. The time shift and the inverse multiplier estimate give a factor of order $(R^2+s)/t$. The construction selects an initial value. The resulting flow obeys the original forward equation with the prescribed steady force.
5. **Measure comparison, Section 6.** Fix the force and all unaffected velocity coordinates. The ordinary energy inequality controls the inverse of the adjustment on this slice. A bound on the volume of the full image alone would not control the integral of a varying density. Apply the inverse bound to all subsets and integrate the resulting measure inequality. The logarithmic volume cost is bounded by a constant times the number of affected modes.

[GaussianSlice.lean](GaussianSlice.lean) proves the measure comparison on a compact set with a continuous adjustment. It uses the Hausdorff measure at dimension $k$, which on a $k$-dimensional real normed space is Haar. The volume normalization and Gaussian normalizing constant cancel on each Euclidean slice. The hypotheses bound the norm of the original point, the size of its movement and the difference of the two corrections in terms of the distance of the adjusted points. The energy estimate, choice of dimension, concentration, Gaussian correlation and integration over unchanged coordinates remain analytical. The [additional audit](check_rarity.py) and [transcript](rarity-check-run.txt) give finite regression checks.

[FreeContinuation.lean](FreeContinuation.lean) proves the abstract nonlinear perturbation and rescaled comparison in [S, Proposition 3.1](paper.pdf). [TRANSFER.md](TRANSFER.md) states how to stop the Duhamel inputs, identifies the local observations and lists the analytic hypotheses left to establish for this application. The theorem assumes no solution map continuity for the nonlinear problem.

## Several first events from rest

[M](simultaneous.pdf) uses the same return for a single viscosity and no passive controls. With several viscosities or a passive compact set it additionally uses the parameter-dependent common-time preparation in Paper V, Theorem 1.1. Earlier results on separate regions require particular care. Superposition alone cannot force two first times to agree. Nor may one continue a singular solution after its endpoint and assume stability there.

* Lemma 2.1 estimates the output away from a source by taking the curl in the interior of the **adjoint** problem. Only the input stress needs clearance from the walls.
* In Proposition 4.1 the stress is set to zero after the isolated endpoint. Projection onto the exterior precedes integration at that endpoint. Bounds on shrinking time intervals, with spatial gaps decreasing more slowly than the diffusion length, give a summable series. The radial iteration uses only a finite bound at every fixed interval.
* In Lemma 5.1 choose translated groups by distinct desired times, before fixing the common acceleration. Time errors can be magnified into large position errors. The spatial test in Section 7 subtracts the known frame displacement between measured and desired times. This displacement is zero at a zero of the time test.
* The fixed point includes every path and every parameter. The exterior paths reconstruct the exact physical tensor before the first endpoint. A continuous choice of fixed points as a function of parameters would have been unjustified. The simultaneous construction avoids this choice.
* The two-sided frequency truncation is uniform on the parameter rectangle. Section 8 gives a separate necessary band for any from-rest force of the stated norm order, without a blowup assumption.

## Critical data, control costs and joint survival

### K. What the boundary theorem would establish

[K](endpoint.pdf) gives a proposed answer to the boundary question raised in [Lenz’s Mainz seminar on joint work with Tolksdorf](https://www.analysis.mathematik.uni-mainz.de/files/2023/10/2023_11_16-Oberseminar_Lenz.pdf), using a specific space of traces. The starting points are [Koch and Tataru](https://math.berkeley.edu/~tataru/papers/nas.pdf), [Auscher and Frey](https://arxiv.org/abs/1412.8407) and the continuous stationary Green estimates in [Guzmán and Leykekhman, Section 4](https://www.dam.brown.edu/people/jguzman/documents/max_norm_stokes.pdf). This draft uses the ordinary spatial BMO seminorm on matrix representatives. The data are their negative divergences on compact solenoidal tests, with the infimum seminorm over representatives. The uniqueness assertion concerns only small mild solutions for this quotient. The linear maximal regularity assertion applies to solenoidal inputs satisfying the weak normal condition. K uses no stable family.

Review the following steps before relying on the result.

1. **At a fixed center.** Check the pressure test with the layer term on the six faces. In the distant shells the factor $2-q$ must be positive. The exponent $q$ must also exceed the dimension divided by two. Applying a projection to a spatial cutoff would spoil the required separation. The proof instead corrects divergence on a shell before applying the estimate.
2. **From spatial squares to spatial mass.** In Lemma 4.1 the derivative estimate in Lemma 3.3 is applied to the dual representing velocity and to the next spectral power. Only their gradients are summed, using a pressure adjusted by a linear function. This distinguishes the needed estimate from a global smoothing inequality. Time integration by parts then acts on the primitive of the stress.
3. **Near time zero.** In Lemma 5.1 the retarded operator is compared with one propagated from zero. The difference uses the spectral theorem, with two Schur bounds uniform in the eigenvalue. The initial part uses a dyadic mass estimate and a smooth spatial average. The test function is in the form domain. No pointwise bound on the nonstationary Green matrix is assumed.
4. **Traces in an unbounded domain.** In Section 6 check independence of the matrix representative by a shell cutoff and the use of a small positive decay exponent against the logarithmic growth of BMO means. The converse estimate uses positive-time restart in the completion of the solenoidal space in a norm based at a fixed center. Section 8 separately proves the initial trace for the nonlinear term. Section 9 tests the construction with vorticity measures. Reflected vorticity has normal component even and tangential components odd.

### F. What a force chosen after the draw must pay

[F](control.pdf) allows all solenoidal forces in spacetime $L^2$. It also treats steady controls in a separate optimization. Only the necessity of a positive cost and the upper bound on lifetime use the returning family. The estimates are pathwise on measurable events of coefficient vectors. They do not assert that the infimum is attained by a jointly measurable choice of controls.

* Check the force rescaling in (8). For integrated squared cost the conversion to the rescaled cube is $\rho/\nu^3$. For squared norm of steady force the factor is $\rho^3/\nu^4$.
* Examine the enlarged energy allowance $r^{3/2}$ in Proposition 2.1. The complementary pressure test comes from W. Four restrictions to smaller balls reduce the powers of the energy to zero. The field removed from the interior now includes a time-dependent heat response in $L^{10}$, which can be unbounded pointwise. The margin $3/200$ in Lemma 3.1 is used for summability in a mixed norm. The local tests at the initial time use a zero trace for the corrected field only.
* The one-cell test and the occupation estimate must hold at the **same** fixed radius. First fix the pattern and its shift cost. Choose the radius large enough to make the initial excess exponent dominate that cost. Only afterwards fix the maximum noise level. The exponent at the critical spectral power uses the local $L^2$ Lipschitz bound of order $\sqrt r$, despite a global bound of order $\sqrt L$.
* For the constructive upper bound the clipped path may lose incompressibility. It only enters a tensor. The actual velocity is the unmodified free solution plus a solenoidal response. Verify the derivative of the clipping factor, the projection of the difference of stresses and the cost of actually stopping the solution. The bound on the pointwise time Hilbert norm uses a dyadic band interaction with summable off-diagonal entries. Using a separate supremum bound at every time would lose the desired estimate.

### G. One event for all the prefixes

[G](prefixes.pdf) uses [Royen’s Gaussian correlation inequality](https://arxiv.org/abs/1512.08776) on symmetric convex tests. For the short scales there is one test per unit cell for a maximum over prefixes. At larger scales the cost of a maximum must be controlled without a dimension factor. Check the finite-rank spatial approximation in Lemma 2.1 and the division of increments into consecutive blocks before correlation. The threshold can shrink at inverse linear speed in the scale index because the box count drops geometrically. Variation of the coefficient multipliers is handled by summation by parts. The upper probability bound takes just the white endpoint already treated in R and hence needs the whole-space input. It does not supply a matching upper bound at the critical power alone.

### Finite checks for K, F and G

[StressBoxes.lean](StressBoxes.lean) proves a constant-four bound on any finite spatial octree with normalized Carleson masses, by a quadratic inequality instead of the maximal-function proof in K. It also checks a rectangular Schur inequality. [ControlCost.lean](ControlCost.lean) proves a necessary control budget conditional on the normalized inequalities for the selected cells, the energy recurrence and related bounds. [CutoffEvents.lean](CutoffEvents.lean) proves the weighted-prefix bound and its product variant in arbitrary real normed spaces. [check_boundary.py](check_boundary.py) tests symbolic and arithmetic consequences and compares the theorem names in the [transcript](boundary-lean-run.txt). See the [test output](boundary-check-run.txt). None of these finite arguments certifies the analytic estimates in K, F or G.

## Replaying the checks

The transcripts [lean-run.txt](lean-run.txt), [addenda-lean-run.txt](addenda-lean-run.txt), [estimates-lean-run.txt](estimates-lean-run.txt), [window-lean-run.txt](window-lean-run.txt), [rarity-lean-run.txt](rarity-lean-run.txt) and [boundary-lean-run.txt](boundary-lean-run.txt) were produced with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With Git and elan installed, begin in a clean copy of this directory and use a separate working directory for mathlib.

```sh
packet="$(pwd)"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git ../mathlib-replay
cd ../mathlib-replay
git rev-parse HEAD
lake exe cache get
lake env lean -DwarningAsError=true "$packet/StableReturns.lean"
lake env lean -DwarningAsError=true "$packet/Abel.lean"
lake env lean -DwarningAsError=true "$packet/Events.lean"
lake env lean -DwarningAsError=true "$packet/Gaussian.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$packet/Patterns.lean"
cp "$packet/GlobalBounds.lean" "$packet/FreeContinuation.lean" .
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true -R . -o GlobalBounds.olean GlobalBounds.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -DautoImplicit=false -DwarningAsError=true -R . -o FreeContinuation.olean FreeContinuation.lean'
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$packet/GaussianSlice.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$packet/Cells.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$packet/StressBoxes.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$packet/ControlCost.lean"
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true "$packet/CutoffEvents.lean"
```

All twelve Lean 4.19 invocations exited successfully. The 68 printed dependency reports list only propositional extensionality, classical choice and quotient soundness. [Abel.lean](Abel.lean) proves the scalar strip identity by polar coordinates and the fundamental theorem of calculus. Reflection and the vector-valued limit are explained in the paper. [StableReturns.lean](StableReturns.lean) assumes an abstract return and observation bound, and separately continuous realization, approximation and open-positive measures. The fluid estimates, actual spectral approximation and external hypotheses are outside these Lean proofs.

[Events.lean](Events.lean) proves continuity from persisting shrinking neighborhoods, the clipping argument for simultaneous targeting **assuming Brouwer’s fixed point theorem** on the rectangle, and the iterated logarithm limit **assuming** the exponential bounds. [Gaussian.lean](Gaussian.lean) proves an unnormalized form of the shift lower bound in (14) of the probability paper for a measurable symmetric set in any finite-dimensional real inner product space, including integrability and translation. The common normalizing factor cancels. These formal statements do not establish the probability estimates for the fluid or verify the upstream preprint.

[Patterns.lean](Patterns.lean) checks the Euclidean score estimate, counts positive scores, integrates the local-event lower bounds, converts an expectation of the square to a lower-tail estimate under two explicit concentration inputs and proves the inverse-square Borel–Cantelli step. The sum-of-squares bound for the coefficient map and the Gaussian concentration inequality are argued on paper. [GlobalBounds.lean](GlobalBounds.lean) checks the local absorption, integrates the critical term before capping the radius, and proves the contraction on a closed ball and its specialization to the quadratic map. It uses the estimates of U as hypotheses.

### Joint fixed point with the OpenAI checkout

[Simultaneous.lean](Simultaneous.lean) uses Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. It imports [one fixed-point module](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Analysis/FixedPoint/Cubical/Schauder.lean) with Git blob `d2dfed7f2b45069997985318025111c12b077fcf`, which imports only mathlib. Its [four dependency reports](simultaneous-lean-run.txt) have the same three standard axioms. This proves the scalar iteration, the closed-convex extension of Schauder and the joint fixed-point and clipping lemma, with the analytical bounds, compactness, continuity and face conditions left to the written proof. This module does not import any upstream claim about singular flows.

For a minimal replay use a separate work directory with Git, a POSIX shell and elan. Start in the packet directory. The first Lean call builds the imported fixed-point proof. The new module then uses that build on the search path.

```sh
packet="$(pwd)"
git clone --filter=blob:none --no-checkout https://github.com/openai/math.git ../oai-cube
git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4.git ../ml-cube
cd ../ml-cube
git checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
lake exe cache get
mkdir -p OAI/Analysis/FixedPoint/Cubical
f=OAI/Analysis/FixedPoint/Cubical/Schauder
git -C ../oai-cube show a2bbc6fd79ca59f967fa6599169d1e688ca75185:lean/$f.lean > "$f.lean"
test "$(git hash-object "$f.lean")" = d2dfed7f2b45069997985318025111c12b077fcf
cp "$packet/Simultaneous.lean" .
lake env lean -j1 -R . -o "$f.olean" "$f.lean"
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -DautoImplicit=false -DwarningAsError=true -R . -o Simultaneous.olean Simultaneous.lean'
```

### Symbolic checks and PDF sources

To run the separate symbolic audit from this directory, use Python with SymPy 1.14.0. The file [check-run.txt](check-run.txt) records the tested output.

```sh
python -m pip install sympy==1.14.0
python check.py
python check_addenda.py
python check_frontier.py
python check_window.py
python check_rarity.py
python check_transfer.py
python check_boundary.py
sha256sum -c SHA256SUMS
```

The audit uses free time-dependent quadratic polynomials in space to realize every derivative through the order used by the moving-frame identity. It compares Cartesian and angular integration for 16 polynomial rays with a symbolic cutoff and checks scale exponents and geometric budgets. Its transcript consistency test reads the log. Only the Lean invocations rerun the formal proofs. The checksum list uses the original file bytes, so disable automatic line-ending conversion when checking a Git checkout.

The [addenda audit](check_addenda.py) uses the Python standard library to recompute exponents and compare the new transcript with the declarations. Its [log](addenda-check-run.txt) is included. The [third audit](check_frontier.py) checks powers in M, H and U, exercises the Euclidean score bound on 15,625 pairs of dependent observations and tests 1,720 time-integral budgets using exact rational arithmetic. These finite examples and the [log](frontier-check-run.txt) are regression checks. To rebuild the typeset papers, run `tectonic` on each of `paper.tex`, `targets.tex`, `probability.tex`, `simultaneous.tex`, `typical.tex`, `global.tex`, `window.tex`, `rarity.tex`, `reduction.tex`, `endpoint.tex`, `control.tex`, `prefixes.tex`, `epochs.tex`, `after.tex`, `late.tex` and `perturb.tex` in a working copy. PDF metadata can change on rebuild.

## Next questions

Can the lower bound on the weak norm for short scaling periods in L be proved without a separate Morrey bound? Can a Gaussian in A give all sufficiently small levels after every fixed background translation, with the exceptional event allowed to depend on the background?

For E, is the sum of the separated counts times their spatial scales finite along geometric scales for every suitable solution? For D, can the marks be localized to one prescribed subregion without the global defect inequality?

At $K N^{1/6}$, does minus the log of the survival probability divided by $N$ have a limit? G supplies a common family across viscosity rays. Can one obtain matching survival exponents for the critical initial law alone, without the white endpoint? Does the least steady force in F decay exponentially in the squared viscosity ratio after normalization?

What is the leading constant in the largest singular viscosity, and do the conclusions about breakdown extend to a fixed viscosity as the cutoff grows for white initial data? The local-pattern calculation locates the threshold for one pattern only. It does not imply that this pattern is the cheapest mechanism for breakdown. A limiting optimization problem would have to consider boundary patterns too.

Can one derive the same no-slip return from a weaker hypothesis with only local control near the core and an explicit bound on the escaping tail? Proposition 3.1 currently needs small global rescaled defects. A useful first test is to replace the uniform global return by a local return together with a tail estimate stable under one rescaling. For the probability question the next target is the limiting constant in the short-time exponential cost. Independent review of the external input and the two transfers comes first.
