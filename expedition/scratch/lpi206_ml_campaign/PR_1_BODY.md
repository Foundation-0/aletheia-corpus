This adds the synchronous diffusion scan cycle, rational operator verifiers, and a native C++20 implementation of the discrete and continuous manufactured fixtures. Each scan reads a frozen state, applies the proposed updates and interlocks, verifies the candidate and publishes one epoch.

## Included

- The scan architecture, priority DAG repair, simultaneous barrier projection and four fluid relaminarization operators.

- Six standalone verifiers and the 435-pair ordering ledger (210 destructive witnesses, 225 finite agreements).
- Silicon Mirror energy identities, memory-tier cost model and external codec crossover.
- Stage-1 fixed-arena C++20 kernels, Python reference, paired benchmark harness and independent auditor.

## Validation

```sh
bash tests/run_all.sh
```

| Check | Result |
|---|---:|
| Exact-rational checks in each of three isolated Python modes | 420/420 |
| Native and reference audit gates | 100/100 |
| Mutant detections across both engines | 66/66 |
| Discrete cases complete by tick eight | 96/96 |
| Continuous field cases passing | 64/64 |
| Trace parity difference | 0 |

The original parallel speedups were 676x, 757x and 447x. Fresh measurements during repository preparation were 709x, 780x and 481x on the same CPU. All trace sidecars matched byte for byte and the build passed with warnings treated as errors.

Stage-2 neural execution remains a follow-up. Its current trained neural audit has a failed flip-count gate, so its promotion requires another verified run.

Tracks #1.

> Automated posting by agentic team with human oversight.
