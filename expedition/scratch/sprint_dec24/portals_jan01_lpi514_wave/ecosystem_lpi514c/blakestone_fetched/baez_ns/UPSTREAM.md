# From a stable class to failure of almost-sure regularity

Read the [seven-page reduction](reduction.pdf) for the mathematics. The result is conditional. The connected Lean proof starts with a stable class as a premise and uses three explicit groups of hypotheses about the physical system. **The no-slip instance of those three groups is a written proof.** No theorem here formalizes all of the no-slip partial differential equation. The finite-dimensional Gaussian law and the inference from the hypotheses to an open failure event are in the formal statement.

## What to inspect first

Open [Sampling.lean](Sampling.lean) at `failure_of_stable`. It is a theorem with the following inputs.

| Input | Meaning |
| --- | --- |
| `R.Stable` | A stable class in OpenAI’s whole-space formalization. The external source for its existence is [Paper V, Theorem 1.5](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/paper.pdf). This release of the conditional check uses no proof of existence. |
| [RestartLaws](CubeFlow.lean) | The initial trace, size of the error, causality of the stopped stress and propagation after stopping. The propagation identity is for **arbitrary prescribed pairs of input paths**. See Section 2 of the reduction. |
| [WallLaws](WallLaws.lean) | Size and reweighting estimates, compactness of bounded free paths and limits of the source and stress maps. The local tests can take values in ambient vector $L^4$, since restriction to a ball need not preserve divergence. See Section 3. |
| [ModeLimits](Sampling.lean) | Finite spectral approximation in the free-path norm and implantation of any smooth compact solenoidal test. See Section 5. |

The conclusion `PositiveFailure P e` quantifies over every sufficiently large $N$. It gives an open subset of the two coefficient lists of strictly positive probability under the product of independent standard real Gaussians. Every list in it precludes a solution of the physical fixed point equation in the specified path class. This is the full evolution, with the first $N$ modes used only by `synth`. The open set contains a pair with zero force. Theorems `PositiveFailure.not_ae` and `PositiveFailure.unforced` give the negation of regularity almost everywhere and the corresponding positive-probability unforced event. No measurability assumption on the set of all regular solutions is used.

In physical units choose the unit of length small enough that the **ball of radius two** lies inside the rescaled fluid. The centers have norm at most one. This leaves at least one unit of physical clearance as the zoom length tends to zero. Use the subspace of solenoidal $L^4$ fields admissible in Section 2 to include all mild paths. Taking just the form domain would already suffice to rule out classical paths. Conversion back to the given viscosity and deadline uses the invertible scaling of both coefficient lists in Section 1. The standard Gaussian law need not be invariant under that scaling. Openness and positive density suffice.

### Where the nonlinear proof happens

1. [UniformReturn.lean](UniformReturn.lean) applies the release’s basin theorem to a compact set of centered parameters. Its tube radius and rate are uniform in the launch. Time, center, dilation, flow and lifespan are all taken from the release.
2. [WallPaths.lean](WallPaths.lean) works in continuous paths in the release’s actual solenoidal $L^4$ space. It checks the stopped formula and the exact identity for the free evolution at the smaller scale.
3. [WallComparison.lean](WallComparison.lean) gives a self-contained port of the two-contraction argument to Lean 4.34.1. [WallLaws.lean](WallLaws.lean) applies it to the stopped solution, including uniqueness. [TRANSFER.md](TRANSFER.md) explains the small remainder. This step needs only local vanishing of its square.
4. [WallTransfer.lean](WallTransfer.lean) chooses the tube size, handles weak defects using the local observations and obtains a single threshold by compactness. [WallLoss.lean](WallLoss.lean) rules out an indefinitely sustained visit by a norm inequality at successively smaller scales.
5. [CubeFlow.lean](CubeFlow.lean) constructs the required histories from one hypothetical regular trajectory. It verifies the physical frame inequalities and the geometric decay of the norm budget. [Sampling.lean](Sampling.lean) then supplies the two Gaussian lists and proves the conclusion.

### Separate results from the same inputs

* [PhysicalInput.lean](PhysicalInput.lean) converts the whole-space return to a formula in ambient real $L^4$ over Euclidean three-space. Its `KernelPath` uses a Gaussian integral, a time-integrable Oseen convolution and the weak divergence condition. Check the pinned [physical kernel definitions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NavierStokes/WholeSpace/Formulation.lean) against the Fourier computation in Section 3.
* [ReturnDivergence.lean](ReturnDivergence.lean) proves divergence of the norm as a full time limit for every launch on a ball with smooth compactly supported center. [PathUnique.lean](PathUnique.lean) identifies every path satisfying the explicit kernel equation with the release’s mild solution, proves uniqueness and rules out any longer such path. These are whole-space conclusions under the return assumption.
* [DyadicLaunch.lean](DyadicLaunch.lean) constructs the smooth dyadic partition required by the release’s separate viscosity-preparation theorem and instantiates that theorem on fourth-order Sobolev targets. The result uses the reciprocal viscosity as its parameter. This check is independent of the stable-class premise and is unnecessary for the one-viscosity counterevent.
* [Simultaneous.lean](Simultaneous.lean), from the earlier release, covers the fixed point for the many-site construction. It has its own [transcript](simultaneous-lean-run.txt).

## Checking the files

The import closure uses [openai/math at a2bbc6f](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean), Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, and Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52`. The [sorted input manifest](transfer-inputs.sha256) covers 209 OpenAI modules totaling 2,888,240 source bytes. The Mathlib build is obtained separately. The conditional build does not import the root asserting existence of the stable class.

The [transfer transcript](transfer-lean-run.txt) contains 55 dependency reports. Four more are in the earlier simultaneous-events transcript. They include some ports of the same argument to a different Lean version. These counts describe compiler output. They are not a count of independent mathematical results.

The [kernel log](kernel-replay.txt) records a further check of 12 selected theorems with 73,713 declarations in their combined dependency closure. [KernelReplay.lean](KernelReplay.lean) traverses the proof terms and types, rejects unsafe or partial dependencies and accepts only `propext`, `Classical.choice` and `Quot.sound` as axioms. It calls Lean’s own kernel replay in an empty environment and verifies that all requested theorems are present. This checks the imported dependencies again using the same kernel. It does not establish the mathematical interpretation of the inputs.

### Reproduce the conditional build

Use Python 3.10 or later, Git and elan. The following commands assume a POSIX shell and begin in this packet directory. Put the checkouts and build directory in a separate work area with enough disk space for Mathlib and the imported modules. An existing clean checkout at either exact pin also works. Preserve LF line endings.

```sh
packet="$(pwd)"
base="$(mktemp -d)"
cd "$base"
git clone --no-checkout --filter=blob:none https://github.com/openai/math.git oai
git -C oai sparse-checkout init --cone
git -C oai sparse-checkout set lean
git -C oai -c core.autocrlf=false checkout --detach a2bbc6fd79ca59f967fa6599169d1e688ca75185
python "$packet/replay_transfer.py" "$base/oai" --audit-only
git clone --no-checkout --filter=blob:none https://github.com/leanprover-community/mathlib4.git ml
git -C ml -c core.autocrlf=false checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
cd ml
lake exe cache get
python "$packet/replay_transfer.py" "$base/oai" --mathlib "$base/ml" \
  --lean "$(elan which lean)" --build "$base/objects" --kernels
```

The script checks the source pins, builds the dependency graph directly from the Lean imports and verifies the source digest before compiling. It uses a single upstream worker by default. Increase `--jobs` only with sufficient memory. An interrupted local build can be continued with `--resume` if all existing products in the chosen build directory are trusted and inputs have stayed fixed. Start with a fresh directory for an independent build. The compiler invocation uses one thread, disables automatic implicit binders, and treats warnings as errors in the project files. The [offline inventory](check_transfer.py) checks the stored [report](transfer-check-run.txt) inputs without running Lean.
