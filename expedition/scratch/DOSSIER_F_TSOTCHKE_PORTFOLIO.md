# GitHub Portfolio Table: `tsotchke` (SOP-9 + SOP-10 Read-Only Snapshot)

- Total public owner repos: **17**

| Repo | Fork | Stars | Lang | SizeKB | Lean | Py | ExtraBr | OpenPR | Mirrored | Description |
|---|---|---:|---|---:|---:|---:|---:|---:|---|---|
| `eshkol` | N | 177 | `C++` | 112934 | 44 | 374 | 30 | 20 | Y | High-Performance LISP-like language for Scientific Computing and AI written in C++ |
| `moonlab` | N | 40 | `C` | 39334 | 0 | 135 | 14 | 4 | Y | High performance quantum computing simulator written in C with bindings for Python, Rust, and Typescript |
| `quantum_geometric_tensor` | N | 452 | `C` | 3653 | 0 | 0 | 0 | 0 | Y | High performance hybrid classical-quantum computing learning framework written in C |
| `classical_rng` | N | 29 | `C` | 108 | 0 | 0 | 0 | 0 | Y | Classical RNG utility written in C for computing fast and efficient non-deterministic random numbers for games and security applic |
| `asteroids` | N | 47 | `C` | 8 | 0 | 0 | 0 | 0 | Y | A simple implementation of the classic Asteroids game written in C |
| `simple_mnist` | N | 111 | `C` | 19 | 0 | 0 | 0 | 0 | Y | Minimalist MNIST implementation with two hidden layers written in C |
| `llm-arbitrator` | N | 25 | `TypeScript` | 111 | 0 | 0 | 0 | 0 | Y | MCP framework for the orchestration of multiple language models to work together intelligently, written in Typescript. |
| `homebrew-moonlab` | N | 1 | `Ruby` | 3 | 0 | 0 | 0 | 0 | Y | homebrew tap for the most current version of Moonlab |
| `rosette-wire` | Y | 1 | `-` | 1142 | 0 | 0 | 1 | 0 | N | Composable scientific computation with verifiable execution and replay across Eshkol and Moonlab. |
| `gpt2-basic` | N | 34 | `Python` | 102320 | 0 | 75 | 0 | 3 | Y | Portable machine intelligence in BASIC: a QEMU-verified DOS/486 transformer and assistant runtime with fixed-point inference, hot- |
| `homebrew-eshkol` | N | 4 | `Ruby` | 15 | 0 | 0 | 1 | 0 | Y | homebrew tap for the most current version of the Eshkol programming language |
| `tensorcore` | N | 6 | `Python` | 4019 | 0 | 195 | 2 | 0 | Y | CUDA-equivalent tensor-core acceleration for Apple Silicon. C-ABI kernel library wrapping simdgroup_matrix (M1+) and mpp::tensor_o |
| `quantum_rng` | N | 74 | `C` | 793 | 0 | 0 | 1 | 0 | Y | Semi-Classical Quantum Random Number Generator library written in C for cryptographic, simulation and generative AI applications w |
| `PINN` | N | 41 | `C` | 12 | 0 | 1 | 0 | 0 | Y | Physics-Informed Neural Network written in C |
| `libirrep` | N | 11 | `C` | 2968 | 0 | 1 | 0 | 0 | Y | High-performance SO(3) / SU(2) / O(3) / SE(3) representation-theory library written in C for equivariant neural networks and exact |
| `spin_based_neural_network` | N | 85 | `C` | 2553 | 0 | 2 | 0 | 0 | Y | Spin-Based Neural Computation Framework for simulating quantum mechanical systems written in C |
| `PIMC` | N | 10 | `Java` | 229 | 0 | 0 | 0 | 1 | Y | Path Integral Monte Carlo Simulation written in Java |

---

## `tsotchke/eshkol` (`690b8453`, `C++`, 6807 files, 112934 KiB, fork=False)
**Description:** High-Performance LISP-like language for Scientific Computing and AI written in C++
**Non-default branches:** `backup/wip-rb-562-webgpu, backup/wip-v135-ad-carriers, backup/wip-v135-ad-closure-capture, chain/elementwise-on-candidate, chain/enclosures-examples-on-candidate, chain/exact-tower-on-candidate, chore/regen-language-surface-manifest, chore/v136-examples-tooling, chore/v136-gate-housekeeping, ci/disclosure-gate, ci/mesh-primary-runners, ci/runner-capacity-v135, ci/verify-pr-855-3965b09e12, ci/verify-pr-857-f7c1727f2d, ci/verify-pr-858-467321ed3b`
**Open PRs:** `#980:Fix broken mathematics links in the example catalogue summar ; #979:Check the native stream filter sources against their Lean sp ; #978:Prove an eager lowering preserves strict stream demand ; #977:Verify binding resolution from named modules to the packed s ; #975:Add core.blc_link and check it against the Lean linking defi ; #974:Prove source-to-BLC8 correspondence for two packed stream fi ; #973:Prove BLC linking and packed byte framing ; #972:Prove the finite rational universal independent square for t ; #971:Construct and verify strict finite rational independent squa ; #969:Restore the Metal df64 tier to ~45 bits (conversion and writ`
**Key files (4937 total, showing up to 25):** `.github/workflows/lean-proof-replay.yml`, `.icc/adrs/ADR-0024-unspecified-value.json`, `.icc/ipm-proof-ledger.yaml`, `.scratch-resolve.py`, `bench/algebraic_batch.esk`, `bench/algebraic_incremental.esk`, `bench/allocation_hardening_probe.esk`, `bench/axes/01_exact_ad_reduce.py`, `bench/axes/02_ozaki_gemm_reduce.py`, `bench/axes/03_flat_rss_reduce.py`, `bench/axes/04_quantum_kernels_reduce.py`, `bench/combine_results.py`, `bench/dbsp_resident.esk`, `bench/dbsp_streaming_gradient.esk`, `bench/generate_large_single_file.py`, `bench/pgo_corpus/arithmetic.esk`, `bench/pgo_corpus/autodiff.esk`, `bench/pgo_corpus/lists.esk`, `bench/pgo_corpus/strings.esk`, `bench/pgo_corpus/tensors.esk`, `bench/vm_string_to_list.esk`, `benchmarks/activation_bench.esk`, `benchmarks/blc_eval.esk`, `benchmarks/check_blc_eval.py`, `benchmarks/competitive_suite.py`
```markdown
<div align="center">
<br>
# Eshkol
## A Programming Language for Mathematical Computing
Eshkol is a Scheme-based programming language that unifies functional programming with native automatic differentiation, providing a mathematically rigorous fou
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE) [![Version](https://img.shields.io/badge/version-v1.3.6--evolve-blue.svg)](RELEASE
**Prepared for publication:** v1.3.6-evolve. **Intended release date:** Thursday, October 15, 2026.
[Source-bound preparation](https://github.com/tsotchke/eshkol/actions/runs/38657799489) passed all 823 configured CTest cases and all 411 VM parity cases.
Publication requires exact-commit release evidence and an ICC ready/100 verdict.
See the [latest published release](https://github.com/tsotchke/eshkol/releases/latest),
[release notes](RELEASE_NOTES.md) and [upgrading guide](docs/UPGRADING.md).
**[Full documentation index](docs/README.md)** — every guide, reference, and design doc in one place.
<br>
<img alt="Eshkol" src="./site/static/img/eshkol-logo-light-transparent.png" width="320">
<br>
</div>
---
### Why Eshkol?
**Because calculus should be a compiler primitive, not a library.**
```scheme
;; Train a linear model: learn y = 2x from data
;; The compiler differentiates the loss function automatically.
(define training-data '((1.0 2.0) (2.0 4.0) (3.0 6.0) (4.0 8.0) (5.0 10.0)))
(define (predict w x) (* w x))
```

## `tsotchke/moonlab` (`cd3b2347`, `C`, 1421 files, 39334 KiB, fork=False)
**Description:** High performance quantum computing simulator written in C with bindings for Python, Rust, and Typescript
**Non-default branches:** `astra/v123-release, codex/v121-portability-fix, dynamic-qubits, feat/v121-hidden-portability-5221a46, feat/v121-portability-b74bce7, fix/browser-parity-entry, fix/macho-weak-import, fix/webgpu-native-dispatch, qgtl-vendor-local-moonlab-e578884, release-evidence/v1.2.1, repair/v1.2.0-npm, repair/v1.2.0, ulg, wasm-solvers`
**Open PRs:** `#50:fix(webgpu): make the browser WebGPU kernels actually dispat ; #48:fix(ca-mps): apply CRY with S-dagger first so it rotates by  ; #47:fix(tn): merge MPS measurement environments along the right  ; #46:fix(benchmarks): count decoder-shootout failures with the lo`
**Key files (325 total, showing up to 25):** `MATH.md`, `benchmarks/dominance/benchmark_detector_sampling.py`, `benchmarks/dominance/benchmark_estimation_accuracy.py`, `benchmarks/dominance/check_detector_joint_accuracy.py`, `benchmarks/dominance/check_sampling_reference.py`, `benchmarks/dominance/fronts/__init__.py`, `benchmarks/dominance/fronts/f3_batch_sampling_vs_stim.py`, `benchmarks/dominance/fronts/f3_clifford_vs_stim.py`, `benchmarks/dominance/fronts/f3_decoder_vs_pymatching.py`, `benchmarks/dominance/fronts/sampling_statistics.py`, `benchmarks/dominance/harness.py`, `benchmarks/dominance/run_dominance.py`, `benchmarks/dominance/tests/test_batch_sampling_gate.py`, `benchmarks/dominance/tests/test_detector_joint_accuracy.py`, `benchmarks/dominance/tests/test_estimation_accuracy.py`, `benchmarks/results/ca_mps_oracle_proof_2026-04-28.json`, `benchmarks/surface_code_scale_stim.py`, `bindings/docs/assets/Examples-6HsLBxOF.css`, `bindings/docs/assets/Examples-C2ATobSo.js`, `bindings/docs/assets/Examples-C2ATobSo.js.map`, `bindings/docs/assets/Gallery-BEodmmC6.css`, `bindings/docs/assets/Gallery-CU2nqn1_.js`, `bindings/docs/assets/Gallery-CU2nqn1_.js.map`, `bindings/docs/assets/Gallery-N66qO90P.js`, `bindings/docs/assets/Gallery-N66qO90P.js.map`
```markdown
# Moonlab Quantum Simulator
[![Version](https://img.shields.io/badge/version-1.2.1-blue)]() [![Bell Test](https://img.shields.io/badge/CHSH-violates%20classical-success)](https://en.wikipe
> **Full-stack quantum simulation + quantum-safe cryptography: dense
> state vector (32 qubits), tensor networks, Clifford tableau,
> topological QC, chemistry / VQE with native autograd, error
> mitigation, a Bell-gated and SHAKE256-conditioned hybrid random-byte
> engine, and a FIPS 203 post-quantum KEM seeded by that engine.**
## Community And Commercial Use
This repository is the public **Moonlab Community Edition**. It remains a
useful MIT-licensed simulator/runtime for local use, research, education,
public integrations, and commercial embedding. Commercial Moonlab/QGTL products
should build around this public core with hosted execution, private provider
overlays, enterprise deployment, billing/audit hooks, support, and certified
packages.
See [COMMUNITY_EDITION.md](COMMUNITY_EDITION.md) for the public/private product
boundary.
## Current release: v1.2.1 (2026-08-22)
Version 1.2.1 adds attributable seeded control-plane shots and a complete
logical closed-system transverse-field quantum annealer. The annealer accepts
Ising or full-matrix QUBO objectives, evolves the real statevector under
linear, quadratic, or cosine schedules, and returns deterministic samples plus
exact optimum, degeneracy, final problem gap, residual energy, and success
probability. Control protocol v1.1 carries and returns the effective non-zero
uint64 SHOTS seed so work can be attributed and replayed bit-for-bit.
```

## `tsotchke/quantum_geometric_tensor` (`770994aa`, `C`, 770 files, 3653 KiB, fork=False)
**Description:** High performance hybrid classical-quantum computing learning framework written in C
**Key files (70 total, showing up to 25):** `docs/BEGINNERS_GUIDE.md`, `docs/BENCHMARKING.md`, `docs/DATA_LOADING.md`, `docs/DATA_PREPARATION.md`, `docs/DISTRIBUTED_COMPUTING.md`, `docs/ERROR_CORRECTION.md`, `docs/ERROR_HANDLING.md`, `docs/ERROR_HANDLING_AND_DEBUGGING.md`, `docs/EXAMPLES.md`, `docs/FAQ.md`, `docs/HARDWARE_ACCELERATION.md`, `docs/IMPLEMENTING_LEARNING_TASKS.md`, `docs/INSTALLATION.md`, `docs/LEARNING_EXAMPLES.md`, `docs/MEMORY_MANAGEMENT.md`, `docs/MEMORY_REFACTORING.md`, `docs/MONITORING.md`, `docs/NUMERICAL_BACKEND.md`, `docs/PERFORMANCE.md`, `docs/PERFORMANCE_OPTIMIZATION.md`, `docs/PERFORMANCE_TUNING.md`, `docs/PRODUCTION_MONITORING.md`, `docs/QUANTUM_COMPUTING.md`, `docs/QUANTUM_DISTRIBUTED.md`, `docs/QUANTUM_EMULATION.md`
```markdown
# Quantum Geometric Tensor Library (QGTL)
**Version 0.777 Beta**
## Abstract
The Quantum Geometric Tensor Library (QGTL) is a comprehensive computational framework that unifies differential geometry, algebraic topology, and quantum infor
This library provides the mathematical and computational infrastructure for:
- Geometric quantum error correction with quadratic error suppression
- Natural gradient optimization on quantum state manifolds
- Hardware-aware circuit compilation exploiting processor topology
- Fault-tolerant distributed training for quantum-classical hybrid systems
- Tensor network methods with hierarchical compression
QGTL supports execution on IBM Quantum (127-433 qubits), Rigetti (80+ qubits), and D-Wave (5000+ qubits) systems, with comprehensive classical simulation capabi
---
## Theoretical Foundation
### The Quantum Geometric Tensor
The quantum geometric tensor (QGT) is a fundamental mathematical object that encodes both the metric and topological properties of quantum state space. For a pa
```
Q_μν = ⟨∂_μψ|∂_νψ⟩ - ⟨∂_μψ|ψ⟩⟨ψ|∂_νψ⟩
```
The real part of Q_μν yields the Fubini-Study metric tensor, which defines the natural geometry of quantum state space. The imaginary part yields the Berry curv
1. **Optimal Parameter Updates**: The Fubini-Study metric defines geodesics on quantum state space, enabling natural gradient descent that follows the intrinsic
2. **Topological Error Protection**: The Berry curvature and associated Chern numbers provide topologically protected subspaces where certain classes of errors 
3. **Efficient State Representation**: The manifold structure enables compression schemes that exploit the low intrinsic dimensionality of physically relevant q
### Geometric Error Suppression
Classical quantum error correction treats errors as perturbations to be detected and corrected. QGTL's geometric approach instead encodes information in topolog
```

## `tsotchke/classical_rng` (`b9c2a109`, `C`, 66 files, 108 KiB, fork=False)
**Description:** Classical RNG utility written in C for computing fast and efficient non-deterministic random numbers for games and security applic
**Key files (15 total, showing up to 25):** `docs/README.md`, `docs/api-reference.md`, `docs/bit_distribution.md`, `docs/deterministic-prng.md`, `docs/example_applications.md`, `docs/getting-started.md`, `docs/guarantees.md`, `docs/implementation_details.md`, `docs/learning-guide.md`, `docs/mathematical_principles.md`, `docs/performance_analysis.md`, `docs/portability.md`, `docs/references.md`, `docs/secure-randomness.md`, `tests/test_cpp_header.cpp`
```markdown
# classical_rng
[![CI](https://github.com/tsotchke/classical_rng/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/tsotchke/classical_rng/actions/workflows/ci
`classical_rng` is a C11 random-number library built around the project’s
original two-part architecture:
- `game_rng` is a reproducible generator whose output incorporates exact
  roundoff residues from 200-fractional-digit fixed-point representations of
  pi and e.
- `crypto_rng` obtains secret randomness from the operating system and retains
  the project’s random-prime/number-theory layer with portable 64-bit
  arithmetic.
Version 2 makes the high-precision constant machinery operational and
observable, fixes the integer-range crash reported in
[PR #1](https://github.com/tsotchke/classical_rng/pull/1), consistently
namespaces the public API, and adds portable builds for GCC, Clang, and MSVC.
It preserves the recognizable game/crypto split and the constant-based
architecture rather than replacing it with a generic PRNG wrapper.
## What the constant engine does
For either mathematical constant `k`, define `S = 10^200` and
`C = floor(kS)`. The game generator stores `C` as a nonnegative big integer in
base `10^9`. On every draw it:
1. advances a xoshiro256** state seeded through SplitMix64;
2. derives state-dependent 32-bit divisors;
3. divides both high-precision constants limb by limb;
4. captures exact Euclidean remainders discarded by fixed-point quotient
```

## `tsotchke/asteroids` (`a84fa160`, `C`, 4 files, 8 KiB, fork=False)
**Description:** A simple implementation of the classic Asteroids game written in C
```markdown
# Asteroids Game in C
## Overview
This is a simple implementation of the classic Asteroids game, written in C. The game runs entirely in the terminal, allowing players to navigate a spaceship, s
## Technical Qualities
- **Self-Contained**: The entire game is self-contained with no external dependencies. It uses standard libraries, making it easy to compile and run on any syst
- **Vector Graphics**: The game utilizes basic vector graphics techniques for rendering the spaceship, asteroids, and bullets. Functions are provided to draw pi
- **Efficient Game Loop**: The game loop is designed to run smoothly, updating the game state and redrawing the screen at a controlled frame rate (20 FPS). User
- **Collision Detection**: Basic collision detection is implemented to manage interactions between the spaceship and asteroids, as well as between bullets and a
- **Scoring and Timing**: The game tracks the player's score and the elapsed time, providing feedback on performance. The timer stops upon game over, displaying
## Features
- **User Controls**:
  - Use arrow keys to maneuver the spaceship.
  - Press the spacebar to fire bullets.
  - Press 'q' to quit the game.
  - Press 'r' to restart after game over.
- **Dynamic Gameplay**: Randomly generated asteroids move around the screen, and the player must navigate and shoot them down while avoiding collisions.
- **Terminal-Based**: The game operates entirely within the terminal, making it lightweight and easy to compile and run on various platforms.
## Installation and Usage
### Prerequisites
- A C compiler (like `gcc`) installed on your system.
### Compilation
To compile the game, open your terminal and navigate to the directory containing the source code file. Then run the following command:
```bash
gcc -o asteroids asteroids.c -lm
```

## `tsotchke/simple_mnist` (`19824248`, `C`, 10 files, 19 KiB, fork=False)
**Description:** Minimalist MNIST implementation with two hidden layers written in C
```markdown
# 🔢 Simple MNIST Neural Network
A sophisticated yet minimalist implementation of a pure feedforward neural network for MNIST digit recognition, written entirely in C. This implementation achie
## ✨ What Makes This Implementation Special
Most high-accuracy MNIST implementations today rely on convolutional neural networks (CNNs), which have built-in spatial inductive biases. This implementation t
- **Pure Feedforward Architecture**: Achieves CNN-like performance using only fully-connected layers
- **Optimized Neuron Allocation**: Strategic distribution of neurons across layers (784→512→256→10) balances capacity and generalization
- **Modern Optimization Stack**: Incorporates research-backed techniques typically found in deep learning frameworks
  - Conservative learning rate (0.01) with cosine annealing
  - Effective regularization (L2 weight decay: 2e-5)
  - Efficient batch processing (128 images per batch)
- **Minimal Dependencies**: Relies only on standard C libraries and math.h
- **Readable Implementation**: Clean, well-documented code that serves as an educational resource
- **Performance-Focused**: Optional SIMD optimizations for ARM processors
## 🔬 Technical Deep Dive
### 🧩 Network Architecture
The network architecture has been meticulously designed to extract hierarchical features from digit images:
1. **Input Layer (784 neurons)**
   - Represents the flattened 28×28 pixel images
   - Each neuron corresponds to a single pixel intensity value
2. **First Hidden Layer (512 neurons)**
   - Captures low-level features like edges, curves, and line segments
   - Size carefully chosen to provide sufficient representational capacity without overfitting
   - ReLU activation enables learning of non-linear patterns
   - He initialization ensures proper gradient flow during early training
```

## `tsotchke/llm-arbitrator` (`5672fbda`, `TypeScript`, 56 files, 111 KiB, fork=False)
**Description:** MCP framework for the orchestration of multiple language models to work together intelligently, written in Typescript.
**Key files (3 total, showing up to 25):** `docs/ARCHITECTURE.md`, `docs/DECISION_FLOW.md`, `docs/WHITEPAPER.md`
```markdown
# 🧠 LLM Arbitrator
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)
[![TypeScript](https://img.shields.io/badge/TypeScript-4.9-blue.svg)](https://www.typescriptlang.org/)
[![MCP: Compatible](https://img.shields.io/badge/MCP-Compatible-brightgreen.svg)](https://github.com/modelcontextprotocol)
[![LM Studio](https://img.shields.io/badge/LM%20Studio-Compatible-blueviolet)](https://lmstudio.ai/)
[![Ollama](https://img.shields.io/badge/Ollama-Compatible-orange)](https://ollama.ai/)
> 🔮 Created by [tsotchke](https://github.com/tsotchke) - Transforming multi-model workflows through intelligent coordination.
<div align="center">
<h3>Why choose one AI model when you can have the best of all?</h3>
LLM Arbitrator is your AI orchestra conductor, seamlessly coordinating multiple language models to tackle complex tasks with unprecedented intelligence.
```
✨ The right model for the right job, automatically ✨
Combining the best models for the job, so you don't have to choose.
```
</div>
## 💡 What is LLM Arbitrator?
LLM Arbitrator is a brilliant framework that:
- 🔄 **Combines multiple AI models** to work together like a team of specialists
- 🎯 **Automatically routes tasks** to the models that will handle them best
- 🔍 **Preserves reasoning chains** so you can see exactly how decisions are made
- 📊 **Manages context intelligently** to maximize what each model can understand
- 📁 **Handles file context** for code files, documentation, and any other text-based files
- 🖼️ **Supports images and multimedia** in multimodal contexts for capable models
- 🔗 **Integrates perfectly with Claude/Cline** through MCP protocol
```

## `tsotchke/homebrew-moonlab` (`96506422`, `Ruby`, 2 files, 3 KiB, fork=False)
**Description:** homebrew tap for the most current version of Moonlab
```markdown
# homebrew-moonlab
Homebrew tap for [Moonlab](https://github.com/tsotchke/moonlab).
Once a stable formula is published:
```sh
brew tap tsotchke/moonlab
brew install moonlab
```
Formula updates are managed by Moonlab release automation.
```

## `tsotchke/rosette-wire` (`bb34bbe7`, `-`, 737 files, 1142 KiB, fork=True)
**Description:** Composable scientific computation with verifiable execution and replay across Eshkol and Moonlab.
**Non-default branches:** `eshkol/dialect-rational-float-ad`
**Key files (203 total, showing up to 25):** `docs/architecture.md`, `docs/interop.md`, `docs/quickstart.md`, `docs/release-model.md`, `docs/systems.md`, `src/math/algebra/exact/linear/exact-linear-subquotient/LICENSE`, `src/math/algebra/exact/linear/exact-linear-subquotient/README.md`, `src/math/algebra/exact/linear/exact-linear-subquotient/exact-linear-subquotient.asd`, `src/math/algebra/exact/linear/exact-linear-subquotient/src/core.lisp`, `src/math/algebra/exact/linear/exact-linear-subquotient/src/package.lisp`, `src/math/algebra/exact/linear/exact-linear-subquotient/tests/tests.lisp`, `src/math/algebra/smith/normal/smith-normal-form/LICENSE`, `src/math/algebra/smith/normal/smith-normal-form/README.md`, `src/math/algebra/smith/normal/smith-normal-form/smith-normal-form.asd`, `src/math/algebra/smith/normal/smith-normal-form/src/homology.lisp`, `src/math/algebra/smith/normal/smith-normal-form/src/package.lisp`, `src/math/algebra/smith/normal/smith-normal-form/src/smith.lisp`, `src/math/algebra/smith/normal/smith-normal-form/tests/tests.lisp`, `src/math/categorical/ccc/ccc/LICENSE`, `src/math/categorical/ccc/ccc/README.md`, `src/math/categorical/ccc/ccc/ccc.asd`, `src/math/categorical/ccc/ccc/src/core.lisp`, `src/math/categorical/ccc/ccc/src/package.lisp`, `src/math/categorical/ccc/ccc/tests/tests.lisp`, `src/math/categorical/chain/chain-complex/LICENSE`
```markdown
# Rosette Wire
**Give computations a contract that other tools can execute and check.**
Rosette is a component protocol and runtime toolkit for building scientific
software. Describe an operation's inputs, outputs, effects, capabilities, and
required evidence; connect operations into a workflow; then execute it and
verify the resulting receipt.
Use Rosette when you're **building a tool, adapter, or execution backend** that
needs to cooperate with other implementations. For an experiment workbench and
visual inspection, start with
[Rose Workbench](https://github.com/RichardHoekstra/rose-workbench).
## The contract
A **Component** declares what an operation accepts, produces, and needs.
A **Composition** connects components through typed ports and declares the
execution bounds. A **receipt** records what happened. Registered verifiers
check the required evidence against that composition.
These contracts give an application and its agents a common boundary: explicit
inputs and permissions, structured failures, and results that can be checked
again. Implementations stay in their owning projects.
## Try the protocol
Requirements: SBCL with ASDF, GNU Make, and Bash. From this checkout:
```sh
sbcl --script examples/verified-program.lisp run /tmp/rosette-demo
bin/rosette describe /tmp/rosette-demo/composition.json
bin/rosette validate /tmp/rosette-demo/composition.json
```

## `tsotchke/gpt2-basic` (`f1d51a48`, `Python`, 1282 files, 102320 KiB, fork=False)
**Description:** Portable machine intelligence in BASIC: a QEMU-verified DOS/486 transformer and assistant runtime with fixed-point inference, hot-
**Open PRs:** `#49:Fix lab/reference build so it cross-compiles to DOS again ; #48:Fix 32-bit fixed-point multiply to use a correct 64-bit inte ; #47:Fix log-quantizer to encode the full range in O(1) instead o`
**Key files (86 total, showing up to 25):** `data/assistant_pack_notes/portable/old_hardware_proof.txt`, `docs/assistant-intelligence-roadmap.md`, `docs/dosbox.md`, `docs/hardware-validation.md`, `docs/marketing/promo-kit.md`, `docs/marketing/public-demo-script.md`, `docs/marketing/video-plan.md`, `docs/pack-shell-parity.md`, `docs/public-launch.md`, `docs/releases/v0.1.0-preview.md`, `docs/substrate-portability.md`, `qemu/fat_image_put.py`, `qemu/make_dos_staging.py`, `scripts/architecture_profile_sweep.py`, `scripts/assistant_pack_contract.py`, `scripts/audit_exported_models.py`, `scripts/benchmark_assistant_recall.py`, `scripts/build_adapted_curriculum.py`, `scripts/build_assistant_capability_report.py`, `scripts/build_assistant_kdb.py`, `scripts/build_assistant_showcase_video.py`, `scripts/build_domain_curriculum.py`, `scripts/build_dosbox_bundle.py`, `scripts/build_gold_curriculum.py`, `scripts/build_hardware_transfer.py`
```markdown
```
#####################################################################
#      _____ ___  ______      ___     ___   ___    ____ ____ _____  #
#     / ___// _ \/_  __/____ |_  |   / _ ) / _ |  / __//  _// ___/  #
#    / (_ // ___/ / /  /___// __/   / _  |/ __ | _\ \ _/ / / /__    #
#    \___//_/    /_/       /____/  /____//_/ |_|/___//___/ \___/    #
#    ____  ___   ____    __ _____ ____   __  ___ ___   ___  ______  #
#   / / / ( _ ) / __/  _/_// ___// __ \ /  |/  // _ \ / _ |/_  __/  #
#  /_  _// _  |/ _ \ _/_/ / /__ / /_/ // /|_/ // ___// __ | / /     #
#   /_/  \___/ \___//_/   \___/ \____//_/  /_//_/   /_/ |_|/_/      #
#####################################################################
```
# GPT2-BASIC: Portable Machine Intelligence in BASIC
GPT2-BASIC is a fixed-point transformer and assistant runtime implemented in
BASIC for DOS-class machines. It is not a web frontend, an API wrapper, or a
mock terminal demo. The release build compiles under DOS FreeBASIC, loads local
model artifacts from disk, performs GPT-style inference with integer arithmetic,
switches hot-loadable assistant packs, and uses local indexed knowledge files for
fast recall on constrained systems.
The project is built around a practical claim: language-model inference and
useful local assistant behavior are portable algorithms. With appropriate
quantization, storage layout, tokenizer design, and retrieval indexes, the same
core ideas can run far below the hardware floor normally associated with modern
LLMs.
```

## `tsotchke/homebrew-eshkol` (`7cc5d130`, `Ruby`, 2 files, 15 KiB, fork=False)
**Description:** homebrew tap for the most current version of the Eshkol programming language
**Non-default branches:** `fix/homebrew-fetchcontent`

## `tsotchke/tensorcore` (`553823c7`, `Python`, 575 files, 4019 KiB, fork=False)
**Description:** CUDA-equivalent tensor-core acceleration for Apple Silicon. C-ABI kernel library wrapping simdgroup_matrix (M1+) and mpp::tensor_o
**Non-default branches:** `diloco-state-serialization, feature/tc-cuda-p0`
**Key files (328 total, showing up to 25):** `bench/bench_devices.py`, `bench/bench_phase4.py`, `bindings/pytorch/setup.py`, `bindings/pytorch/tensorcore_torch/__init__.py`, `bindings/pytorch/tensorcore_torch/autograd_ops.py`, `bindings/pytorch/tensorcore_torch/execution.py`, `bindings/pytorch/tensorcore_torch/phase_attention.py`, `bindings/pytorch/tensorcore_torch/poincare.py`, `bindings/pytorch/tensorcore_torch/riemannian_adam.py`, `bindings/pytorch/tensorcore_torch/sparse_24.py`, `bindings/pytorch/tensorcore_torch_ext.cpp`, `bindings/pytorch/test_tensorcore_torch_dispatch.py`, `bindings/rust/tensorcore-rs/build.rs`, `bindings/rust/tensorcore-rs/examples/manifold_quickstart.rs`, `bindings/rust/tensorcore-rs/src/ffi.rs`, `bindings/rust/tensorcore-rs/src/lib.rs`, `bindings/rust/tensorcore-rs/tests/substrate_smoke.rs`, `docs/README.md`, `docs/api_overview.md`, `docs/api_reference.md`, `docs/architecture.md`, `docs/attention.md`, `docs/benchmarks.md`, `docs/campaigns/tensorcore-finish-20260824/README.md`, `docs/campaigns/tensorcore-full-capability-20260714/README.md`
```markdown
# tensorcore
**A cross-platform tensor runtime, with Metal as its flagship backend.**
`tensorcore` is the missing software layer that turns the matrix units on
M-series GPUs into a training-grade foundation. It does for Metal what
cuBLAS + cuDNN + CUTLASS + NCCL + ggml-quants combined do for CUDA: one
hardware-aware library and one C ABI. Version 0.1.23 is release-qualified on
Apple Metal, portable macOS/Linux/Windows CPU targets, Jetson CUDA 11.4, and
Blackwell CUDA 13. M5/Metal 4 and HIP source paths remain experimental until
physical runtime evidence exists.
## Release status — 0.1.23
| Surface | Qualification |
|---|---|
| Apple Metal | Full 53-test representative M2 Ultra run |
| Portable CPU | arm64 local suite plus Windows x64/MSVC build, tests, install, and Python DLL smoke |
| NVIDIA CUDA | Jetson `sm_72` and RTX PRO 6000 Blackwell `sm_120`; explicit CUDA backend/kernel evidence |
| DiLoCo | Capability discovery, deterministic v1/v2 state, SHA-256 v2 integrity, mixed-version tests |
| Bindings | Python, Rust, Swift, WebAssembly, PyTorch, Eshkol, C, C++, CMake, and pkg-config contracts |
| Not qualified | Physical M5 TensorOps, HIP/chipStar, Ampere release evidence, Windows CUDA |
See **[the complete 0.1.23 release notes](docs/releases/0.1.23.md)** for the
support matrix, ABI changes, upgrade guidance, artifacts, evidence, and known
limitations. “Implemented” is not treated as “supported” without a qualifying
runtime receipt.
```
                          ┌──────────────────────┐
```

## `tsotchke/quantum_rng` (`1a77e77f`, `C`, 174 files, 793 KiB, fork=False)
**Description:** Semi-Classical Quantum Random Number Generator library written in C for cryptographic, simulation and generative AI applications w
**Non-default branches:** `main`
**Key files (15 total, showing up to 25):** `docs/HEALTH_TESTS.md`, `docs/HEALTH_TESTS_QUICK_START.md`, `docs/INTEGRATION_GUIDE.md`, `docs/PRODUCTION_READY.md`, `docs/README.md`, `docs/api_reference.md`, `docs/example_applications.md`, `docs/examples/FINAL_SHOWCASE_SUMMARY.md`, `docs/examples/GROVER_DEMONSTRATION_PLAN.md`, `docs/examples/QUANTUM_SHOWCASE_GUIDE.md`, `docs/performance_analysis.md`, `docs/quantum_principles.md`, `docs/quantum_rng.md`, `src/quantum_rng/matrix_math.c`, `src/quantum_rng/matrix_math.h`
```markdown
# Quantum RNG
A random number generator built on a real simulation of quantum measurement, wrapped in a production-grade secure generator with hardware entropy and continuous
Most software that calls itself a "quantum" random number generator is a conventional algorithm dressed in physics vocabulary. This one is different in a way yo
If you are new to this: randomness matters because the security of nearly everything digital — keys, passwords, secure connections — depends on numbers an adver
> 🌙 **Lineage.** The quantum-simulation and Bell-verified-RNG work begun here is carried forward in [Moonlab](https://github.com/tsotchke/moonlab), a full quant
## What makes it real
- **A genuine quantum state-vector engine.** Superposition via the Hadamard gate, entanglement via controlled-NOT, and interference via the phase and T gates, a
- **Verified quantum behavior.** A real Clauser-Horne-Shimony-Holt (CHSH) Bell-inequality test in `src/quantum_rng/bell_test.c` — the same experiment used to ru
- **Grover's search algorithm.** A working amplitude-amplification implementation (`src/quantum_rng/grover.c`, with SIMD and multi-core variants), used both as 
- **Hardware entropy.** The unpredictability that drives measurement is drawn from the operating system and CPU: RDSEED and RDRAND on x86, RNDR on ARM, `getrand
- **NIST SP 800-90B health tests.** The Repetition Count Test and Adaptive Proportion Test run continuously on the entropy stream to detect a failing or degrade
- **A production secure generator.** A unified, thread-safe interface integrates every layer above, offering four operating modes (fast, quantum, hybrid, verifi
- **GPU acceleration.** Batched state-vector kernels on both **Apple Metal** (`src/quantum_rng/metal/`) and **NVIDIA CUDA** (`src/quantum_rng/cuda/`) — Hadamard
## Performance
Measured on an Apple M2 Ultra; reproduce with the `make` targets shown.
| Path | Throughput |
|------|-----------|
| Secure generator, quantum mode (hardware entropy + health tests + quantum mixing) | about 4.6–5.3 MB/s |
| Quantum core, direct measurement | about 6.9 MB/s |
| Grover-amplified generation | about 18.7 MB/s |
| Metal GPU batch (M2 Ultra) | run `make metal` |
These are honest single-run figures on one machine, and every one is reproducible with the commands above. The throughput reflects what the generator is actuall
## Building
```bash
```

## `tsotchke/PINN` (`8ec29363`, `C`, 13 files, 12 KiB, fork=False)
**Description:** Physics-Informed Neural Network written in C
**Key files (1 total, showing up to 25):** `visualization.py`
```markdown
# Physics-Informed Neural Network (PINN)
## Transforming Physics with Neural Networks
Welcome to the **Physics-Informed Neural Network (PINN)** project, where the realms of deep learning and the fundamental principles of physics converge to tackl
## Why Physics-Informed Neural Networks?
Traditional numerical methods for solving differential equations can be computationally intensive and often fall short in terms of accuracy, especially in high-
## Key Innovations
- **Advanced Loss Functions:**
  Implementations of physics-informed loss functions that directly align with well-established physical equations, allowing for:
  - **Schrödinger Equation:** Modeling quantum systems.
  - **Maxwell's Equations:** Understanding electromagnetic fields.
  - **Heat Equation:** Analyzing thermal dynamics.
  - **Wave Equation:** Capturing wave propagation phenomena.
  - **Navier-Stokes Equations:** Solving fluid dynamics challenges.
- **Dynamic and Flexible Architecture:**
  A customizable neural network framework supports a diverse range of activation functions:
  - **Tanh:** Enhanced with numerical stability techniques to mitigate overflow issues.
  - **ReLU and Leaky ReLU:** Optimized for sparse data and ensuring gradient flow.
  - **Sigmoid:** For scenarios requiring probabilistic outputs.
- **State-of-the-Art Numerical Stability:**
  With advanced numerical techniques integrated, our PINN framework ensures robust performance, even under challenging conditions where traditional methods may 
- **Multi-Dimensional Input Capabilities:**
  This project is designed to handle inputs in multiple dimensions, allowing researchers to explore intricate systems and phenomena beyond conventional boundari
- **Seamless Model Persistence and Experimentation:**
  Easily save and load model states, enabling quick iterations and facilitating comprehensive experimentation with minimal overhead.
```

## `tsotchke/libirrep` (`6c6acab7`, `C`, 408 files, 2968 KiB, fork=False)
**Description:** High-performance SO(3) / SU(2) / O(3) / SE(3) representation-theory library written in C for equivariant neural networks and exact
**Key files (24 total, showing up to 25):** `docs/API.md`, `docs/DESIGN.md`, `docs/METHODS.md`, `docs/MIGRATION_FROM_E3NN.md`, `docs/MOONLAB_INTEGRATION.md`, `docs/PHYSICS_APPENDIX.md`, `docs/PHYSICS_RESULTS.md`, `docs/REFERENCES.md`, `docs/qec_research_roadmap.md`, `docs/qec_scoping.md`, `docs/tutorials/01_rotations.md`, `docs/tutorials/02_spherical_harmonics.md`, `docs/tutorials/03_clebsch_gordan.md`, `docs/tutorials/04_wigner_d.md`, `docs/tutorials/05_tensor_products.md`, `docs/tutorials/06_equivariant_nn.md`, `docs/tutorials/07_kagome_nqs_substrate.md`, `docs/tutorials/08_materials_search.md`, `docs/tutorials/README.md`, `examples/bdg_skyrmion_theorem_3_1_demo.c`, `scripts/bench_vs_e3nn.py`, `src/nequip_spec.c`, `tests/fuzz/fuzz_nequip_from_spec.c`, `tests/test_nequip_from_spec.c`
```markdown
# libirrep
> **Status: pre-release — `v1.5.0`.** Public API guarded by an ABI
> hash and a regression gate. Numerical kernels at machine precision across
> every documented `j` regime. **54 public headers, 64 test suites, 0
> Doxygen warnings, ASan + UBSan clean.** Active downstream consumer:
> `spin_based_neural_network` (SbNN) pins `LIBIRREP_MIN=1.3.0-alpha`
> and links via `src/libirrep_bridge.c` against the multiset / NequIP /
> spherical-harmonic / CG / Wigner-d API surfaces. The v1.4.0 cycle
> added an 18-module quantum-error-correction substrate (toric, surface,
> color, BB qLDPC, hypergraph + lifted product, honeycomb + CSS
> Floquet, 3D toric, X-cube fracton, HaPPY perfect tensor, single-shot
> meta-checks, Bacon-Shor subsystem, Steane⊗Steane concatenation). The
> v1.5.0 cycle adds the **BdG-skyrmion zero-mode finder** (Theorem 3.1
> substrate from the T_skyrmion paper: 2|Q| Majorana zero modes from a
> charge-Q skyrmion on a 2D s-wave superconductor).
A pure-C11 library of SO(3) / SU(2) / O(3) / SE(3) representation-theory
primitives — spherical harmonics, Wigner-D rotation matrices, Clebsch–
Gordan coupling, e3nn-style tensor products — with a stable ABI, no
runtime dependencies beyond `libc` + `libm`, and runtime-dispatched
NEON / AVX2 kernels on the hot paths.
### What's validated, what's experimental
| layer | maturity | notes |
|---|---|---|
| Rotation conversions, SH, CG, Wigner-D | **production** | machine precision through `j ≥ 80`, SIMD-accelerated, tested against analytical references |
```

## `tsotchke/spin_based_neural_network` (`9e8f2d0c`, `C`, 349 files, 2553 KiB, fork=False)
**Description:** Spin-Based Neural Computation Framework for simulating quantum mechanical systems written in C
**Key files (28 total, showing up to 25):** `benchmarks/results/nqs/kagome_3x3_e0_sector_spectrum.json`, `benchmarks/results/nqs/kagome_sector_spectrum.json`, `docs/architecture_v0.4.md`, `docs/benchmarks.md`, `docs/berry_phase.md`, `docs/classical_models.md`, `docs/coordination/libirrep_1_2_clarifications.md`, `docs/coordination/libirrep_1_2_round2_handoff.md`, `docs/coordination/libirrep_pr5_nequip_layer_from_spec.md`, `docs/coordination/libirrep_pr6_point_group.md`, `docs/cross_project_integration.md`, `docs/engine_integration.md`, `docs/libirrep_1_2_coordination.md`, `docs/majorana_zero_modes.md`, `docs/nqs.md`, `docs/physics_loss.md`, `docs/quantum_mechanics.md`, `docs/reinforcement_learning.md`, `docs/research/kagome_KH_plan.md`, `docs/testing.md`, `docs/topological_entropy.md`, `docs/topological_features.md`, `docs/toric_code.md`, `docs/training.md`, `docs/visualization.md`
```markdown
# Spin-Based Neural Computation Framework
A pure-C research framework for quantum spin systems, built around four
pillars:
1. **Neural Network Quantum States (NQS)** — variational wavefunctions
   (MLP, RBM, complex RBM) trained by stochastic reconfiguration on
   TFIM, Heisenberg, XXZ, J1-J2, Kitaev-Heisenberg (brick-wall
   honeycomb), and kagome Heisenberg Hamiltonians. Sample-based
   diagnostics (χ_F, kagome bond-phase), excited-state VMC, and
   full-basis Lanczos refinement for machine-precision exact
   references at N ≤ 24.
2. **Topological quantum computing** — Berry phase, Chern / TKNN /
   winding numbers, Hilbert-space Majorana braiding (order-8
   non-Abelian statistics), toric-code QEC with greedy MWPM baseline,
   Kitaev-Preskill topological entanglement entropy.
3. **Classical spin models** — 3D Ising, anisotropic Kitaev, disordered
   / continuous-spin models; used as substrates for statistical
   mechanics, Monte Carlo training, and as reference Hamiltonians for
   the NQS pillar.
4. **Physics-informed neural networks** — PDE residual losses (heat,
   Schrödinger, Maxwell, Navier-Stokes, wave) and energy-driven
   reinforcement learning on spin lattices.
Target audiences: researchers in strongly-correlated quantum magnetism,
topological phases, quantum error correction, and physics-informed ML.
Pure C11, ARM NEON SIMD kernels, SDL2 for live visualisation, no Python
```

## `tsotchke/PIMC` (`39222e86`, `Java`, 5 files, 229 KiB, fork=False)
**Description:** Path Integral Monte Carlo Simulation written in Java
**Open PRs:** `#2:Fix halved potential weight in the Metropolis changePath act`
```markdown
# Path Integral Monte Carlo Simulation (PIMC)
## Overview
The **PIMC** (Path Integral Monte Carlo) project simulates quantum particle dynamics using Feynman’s Path Integral formulation, a fundamental approach in quantu
## Features
- **Flexible Potential Selection**:
  - Harmonic Oscillator
  - Morse Potential
  - Double-Well Potential
  - Anharmonic Oscillator
- **Monte Carlo Simulation**: Implements the Monte Carlo method to accurately sample particle paths and calculate quantum properties like wavefunctions and grou
- **Real-Time Visualization**: Watch the quantum paths evolve and observe how the system adapts over time.
- **User-Controlled Parameters**: Modify the number of segments, total simulation time, displacement range, and potential type to explore various quantum scenar
## User Interface
The graphical interface is built with the Open Source Physics (OSP) library, offering a responsive environment for controlling and observing the simulation. The
### Path Frame
The **Path Frame** visualizes the particle’s quantum path as a connected line across discrete segments. This graph provides a dynamic representation of the part
### Probability Distribution Frame
The **Probability Distribution Frame** depicts the ground state probability distribution, \( P(x) \). This graph shows the likelihood of finding the particle at
### Wave Function Frame
The **Wave Function Frame** plots the ground state wavefunction density, \( |Ψ_0(x)|^2 \). This visualization represents the particle’s spatial probability, hig
### Energy Frame
The **Energy Frame** tracks changes in the particle’s ground state energy \( E_0 \) as the simulation progresses. It offers insights into how the energy varies 
### Control Panel
The **Control Panel** lets you adjust simulation parameters to explore various quantum behaviors. Parameters include:
```
