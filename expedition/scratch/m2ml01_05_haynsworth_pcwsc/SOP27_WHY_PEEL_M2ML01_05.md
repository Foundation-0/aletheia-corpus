# Why does a cheaper continuous edit lose after rounding?

### L0 · Observation

At 32 dimensions and two bits, fixed ridge scores 0.059131 on replay and the block rule scores 0.063819. At four bits the ordering reverses. The layer, penalty and rank-two edits stay fixed. The observation changes.

### L1 · Which term moved?

Use the undamped metric to evaluate both solutions. At two bits the difference of within-task terms is +0.459304358 and the signed cross term changes by −0.454616700. Their sum leaves +0.004687658. Reporting interference alone would hide that cancellation. At four bits the corresponding sum is −0.000712499.

### L2 · Why does the cancellation occur?

For a retained error $y$, every unrestricted best continuation obeys $Ax=-Cy$. This removes the cross term in the shifted coordinates $r=x+A^{-1}Cy$. At two bits the mean quotient changes by +0.000014480, leaving +0.004673179 in the fibre. At four bits the quotient still increases but the fibre changes by −0.000733131. The sign change is in the fibre.

### L3 · Why does the projected solution leave a residual?

The rounded first task fixes a different $y$ and the second task can only reach a finite set. Even without a grid on the solution, the replay decoder balances output distortion against the penalty, so its normal equations need not enforce the undamped lift. Penalising a pivot also changes the quotient through the inverse pivot. The only case in which that additional correction vanishes at positive scalar pressure is zero coupling.

### L4 · Why can the spectral rule fail?

The gap construction supplies a positive penalty. A trace constraint fixes its total mass and leaves the extremal eigenvalues of the sum free. In two dimensions overcompensating by more than the original spectral separation worsens conditioning. Even a strict conditioning improvement may raise bias in the weak mode. Across all six weight cells the shuffled diagonal beats the aligned block mean. This rules out an alignment advantage for this construction across these cells.

### L5 · What fixes the optimum?

Orthogonality of the least-squares residual to the data space makes the mixed term vanish. In the stochastic problem that step requires the second moments of the signal and the noise. With isotropic uncorrelated observation noise the remaining excess is a weighted square in $a-v_b/s$. A saturating grid gives neither uncorrelated errors nor the uniform cell variance by construction. The pressure assignment loses one replay cell to a cyclic exchange. The [proofs](THEOREMS.md) separate the algebra from those measurable assumptions.

## Neighbouring cases

| Change | Consequence | Witness |
|---|---|---|
| Dimension | The projection proof uses only the range of the free block. | Rational two-by-two pivots, rectangular designs and paired dimensions 32 and 64 |
| Dual coordinates | The row-space and data-space resolvents give the same decoder. | Multiply through by both shifted Gram matrices |
| Vanishing eigenvalue | A compatible null fibre leaves a family of lifts. Positive ridge removes the nullity. | Rank-one pivot with an exact zero row in the coupling |
| Another metric | Disjoint edit supports have a nonzero output cross term unless the subspace is invariant. | Two unit axes and off-diagonal $3/4$ |
| Smallest obstruction | A single mode suffices to refute the proposed pressure optimum for a profiled loss. | $(a+v)/(1+a)$ increases for $0<v<1$ |

## Local bridge adjudication and neighbour sweep

**LPI-120 · M2ML-01 and M2ML-05.** Compare [the ranking](../math_to_ml_bridge_4m/MATH_TO_ML_UNLOCK_RANKING.md), [the underlying Hessian proof](../frontier_fs04_reduced_quotient/pkg/THEOREMS_AND_PEEL.md), [the coefficient normalisation](../../cartography/crystals/coordinator_crystal.md) and [the paused draft](../sleep_paper/PAPER_DRAFT.md). The original verifier tested the reduced form and the uniform variance ratio. It never minimised the proposed profile.

* N0 covers completion of squares, Gauss–Markov, Haynsworth, Sylvester, the source Hessian identity, AM–GM and linear least squares. N1 here means the local combination of a trace-matched gap allocation, the finite-grid cost decomposition, and a paired falsification of the transfer between weight rounding and replay. There is no priority or kernel-verification claim.
* B1 preserves the signed quadratic form. The Riesz free block is negative, so its optimum is a supremum. Its signed base is outside the PSD covariance cone. Only the block calculation and the positive gap function transfer. PC-WSC uses the 0.15 mean-diagonal ridge. The hA16BG128 normalising scalar cancels in the lift. No KL follows from this fact.
* B3 preserves the filter, fixed-pressure variational excess and AM–GM peak. For the proposed profile at one unit mode with unit signal and zero retention, (a+v)/(1+a) increases for 0<v<1. The proposed positive optimum and the stated finer/coarser ratio in [3,5] both fail. Under the replacement observation model the ratio is 1/4. Keep the draft's measured fivefold shift as an observation. Do not label that shift an exact verification of the law.
* SGQ4's near-zero Euclidean cosine does not certify Fisher orthogonality. P537's output metric acts by left whitening, exactly as in Proposition 1. Neither the empirical cosine nor a retrieval result is an input to this test.
* The full bridge inventory also separates the binary storage cliff from individual logit flips, the simplex count from realised hardware cost, and Smith exponents from floating error. The eight rankings are hypotheses. The five rational controls leave the other transfers unproved. M2ML-02/03/04 require independent controls. The ten rejected transfers in the operator ledger remain rejected. There is no real-layer KL run or claim to have run the radar's proposed 64-spectrum extension here.

| Lens | Test and boundary |
|---|---|
| U-1 dimension | The Gram lift applies in any dimension. The verifier pairs 2-by-2 pivots, a 3-by-2 observation design and 32/64-dimensional layers. |
| U-2 duality | Multiplying both shifted Gram operators through the design yields identical decoders. The finite sign enumeration checks full matrix risk independently of the spectral expression. |
| U-3 degeneration | A compatible null pivot has a range inverse. An undamped null count cannot be carried across a positive shift. Half storage loses strict positivity on all 40 original covariances. |
| U-4 cross-domain | The negative Riesz fibre and positive regression fibre use the same congruence with opposite optimisation senses. The pressure rule fails under weight noise and under the proposed deterministic profile. |
| U-5 minimal counterexample | One mode kills the profile law. Two modes suffice for overshoot, cross-task interaction and a finite rounding obstruction. The cyclic assignment at d=64 and b=4 kills universal replay calibration. |

The residual and modal squares reduce to bilinear expansion and orthogonality. No further independent result is introduced in this peel.

BEDROCK_MARKER: YES
SECOND_ORDER_EMERGENCE: NONE
