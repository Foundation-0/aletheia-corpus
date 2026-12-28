# LOCAL42 CPU receipt

The runnable block and replay instructions are in [deliverable/README.md](deliverable/README.md).
The CPU run used empty CUDA visibility, two OpenMP threads and disabled bytecode writes.
No PyTorch imports, model downloads or accelerator runs occurred.

## Results

- NumPy and C++17 passed a clean rebuild with identical per-length results. GCC used -Wall -Wextra -Werror.

- All 4,081 integer lengths from 16 through 4,096 passed. Each task had 4,144 trials, including 4,136 longer than 16.

- Pointer destinations, S₅ prefixes, GF(2) boundaries and decimal sums matched every reference. Both engines rejected all 4,144 corrupted chains.

- The S₅ decoder learned from 60 labeled length-16 sequences. The other programs used supplied typed inputs. Exact execution does not establish learned reasoning.

- Worst central difference error was 2.284e-9 rounded up. Maximum cross-engine discrepancy on gradient fixtures was below 4.45e-16.

- The saved width-32, degree-four native profile at 8,192 rows measured 523,337 forward tokens/s and 5,048,072 array bytes. Timing varies across runs.

- Lean 4.37.1 passed lake build --wfail and fresh verbose leanchecker replay. All 28 theorems import only Init through one module. No custom axioms or proof holes.

- The strict APROS duplicate check passed all four package documents without warnings. All 31 SHA256SUMS entries verified.


## Limits

Signed relative transport composes globally. Bounded two-way damping composes on monotone paths.
The latency lower bound counts synchronous rounds under fixed fan-in. It does not predict wall time.

The exact attention separation assumes order blindness. The position-aware bound requires a fixed margin and bounded logits.
Lean covers the algebraic core. Real geometry, numerical kernels and asymptotic arguments have separate proofs or tests.

The 58,232,972-parameter RTX 3080 and M1 Max ablation is specified for post-pause research in the [training plan](deliverable/POST_PAUSE_PYTORCH_TRAINING_PLAN.md).

Manifest digest is 201f9988e01c46d94b2b13781a7ec9984883d0cc9ac4c44999db3449ac5cf7c6.
