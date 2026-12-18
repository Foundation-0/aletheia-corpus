# Erdős #352 — affirmative resolution

**Status is FULL_SOLVE_PROVED.** The [nine-page proof](PROOF.pdf) gives the following quantitative form for every Lebesgue measurable planar set $A$ and every $a>0$.

$$
\text{No triangle of area }a\text{ with vertices in }A
\quad\Longrightarrow\quad |A|\le 2400\cdot 2^{600}a.
$$

Thus $c=2^{614}$ is sufficient for the [stated question](https://www.erdosproblems.com/352), including equality at that threshold. We make no optimality claim. The open disk of area $4\pi/\sqrt{27}$ excludes that particular value under a non-strict size hypothesis.

**Prior solution.** [HumanFIA](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3) published an affirmative Lean proof before this investigation. The project credits Ziyang Qin in its copyright notice. The local survey and forum did not capture that solution. This work reconstructs the argument, derives an explicit constant, and checks the original formal solution and its connection to the exact statement. See [source and forum audit](SOURCES.md).

## Proof guide

A pair of points determines a parallel line such that **every point of that line** would complete the desired triangle. For an avoiding set that line has to be empty. Sections 1–2 transform pair counts into a shifted line integral on empty lines and reduce the global bound to an energy estimate for two separated strips. Sections 3–4 use oscillation in the reciprocal separation, then localize by quadratic weights to sum the high frequencies. Section 5 uses the vanishing of the original line integrals to handle low frequencies. The energies are summable over all strip scales, giving a bound independent of diameter or the number of components. Section 6 covers unbounded sets, the open disk and Koizumi's lattice model including repeated sites.

* [PROOF.tex](PROOF.tex) is the complete source. It was compiled with Tectonic 0.17.0.
* [Fixed-vertex calculation](pinned/determinant.md) proves continuity off zero and an $L^2$ estimate for the signed determinant density. Its explicit examples have a pin in the interior and arbitrarily large mass with density zero at $2$. They only obstruct a fixed-pin proof.
* [Geometric reduction](geometric/global.md), [alternative low-frequency estimates](geometric/coarse.md) and [oscillation calculation](pinned/oscillation.md) are supporting notes. The PDF stands on its own and uses one consistent set of constants.

## Formal verification of existence

The [literal theorem](formal/Literal352.lean) uses real coordinate pairs, completed Lebesgue measurability, $\ge c$, actual membership and $|\det|/2=1$. It follows from the [general avoidance theorem](humanfia/erdos/erdos_352-lean4.35.0-rc3/Erdos352/Geometry/Euclidean/Triangle/PrescribedArea.lean). Lean proves the existence of a finite uniform constant. The specified value $2^{614}$ is from the paper proof and has no Lean certification here.

The [audit](formal/REVIEW.md) records the trust assumptions. The [build](logs/build.log) and [repeat build](logs/rebuild.log) succeeded. The [axiom report](formal/literal.log) gives exactly propext, Classical.choice and Quot.sound. [Lean kernel replay](formal/replay.log) covered all 109 project modules and the bridge. [Nanoda](formal/nanoda.log) independently checked 61,371 declarations exported for the bridge, allowing the same three axioms. The [final compiler check](logs/final-lean.log) matches after a path comment was updated. There are zero proof placeholders in these sources. An optional lean4lean pilot could not read the object format. It contributes no evidence.

The complete project snapshot is under [humanfia/erdos](humanfia/erdos/erdos_352-lean4.35.0-rc3/README.md), with its original license. The source commit is `c037b16badc8e16c837b85910d387ff23b7449fc`, project tree `4128f9e76eafa5e16a890081f5098de322962bf6`. All 114 blobs matched the [Git listing](logs/upstream.git-tree). Build products and dependency caches are omitted. With Elan, Git, network access and the pinned Lean 4.35.0-rc3 toolchain, the following command from this directory reproduces the checks and regenerates the logs in formal/.

```sh
bash formal/check.sh
```

## Arithmetic and evidence checks

```sh
python3 -I -B audit.py
python3 -I -B compare_sources.py
```

The first command checks [bounds.json](bounds.json). The two Python programs use the standard library and share no implementation. [verify.py](verify.py) clears denominators, checks geometric and analytic constants, and adds a Taylor coefficient majorant for the differentiated multipliers. [pinned/oracle.py](pinned/oracle.py) uses rational arithmetic, expanded polynomials and enumerated product-rule terms. They check finite algebra and estimates. The arguments establishing the integral identities, inequalities and limit passages are in the paper.

[Audit output](logs/audit.log) records 70 distinct rejected controls per verifier, comprising 35 zero substitutions and 35 nonzero changes. These are perturbations of the finite certificate. Each verifier's successful output and its external rejection diagnostics matched byte for byte in all three modes `-I -B`, `-I -O -B` and `-I -B -W error`. Neither checker uses floating arithmetic or bare assertions.

The second command compares the downloaded problem, discussion, alias and proof-claim pages with the surrounding portal records in this workspace. This provenance check requires those existing files. Its results are in [logs/sources.log](logs/sources.log). The proofs and arithmetic checks have no dependency on the portal.
