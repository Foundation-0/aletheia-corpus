# CLOUD28 — Research completed

- **[Full research report, derivations, runnable Python and Lean proofs](https://chatgpt.com/space/page_d7cba97bd4648191bc5879cb378980df)**
- **[All 2,880 benchmark measurements and Python results explorer](https://chatgpt.com/space/page_ab5102ebf0c481918c76f1e04d856d06)**

Executed 60 configurations across 48 synthetic transformer-block trials, including all 16 combinations of the four transferred operators. An additional 32 independent trials tested the strongest new codebook.

## Principal discovery

The **W80 symmetry-reduced spherical product codebook** achieved 25.2% lower mean output MSE than K-means VQ at exactly matched five bits per dense weight.

| Method | Output MSE ↓ | Cosine ↑ | Max error ↓ | bpw |
|---|---:|---:|---:|---:|
| RTN-INT4 | 0.006848 | 0.99195 | 3.179 | 5.000 |
| NF4 | 0.003898 | 0.99527 | 1.439 | 5.000 |
| Hadamard+INT4 | 0.005169 | 0.99413 | 2.108 | 5.000 |
| K-means VQ | 0.002128 | 0.99744 | 0.604 | 5.000 |
| **W80** | **0.001592** | **0.99808** | **0.558** | **5.000** |
| Full A×B×C×D | 0.004928 | 0.99384 | 1.085 | 4.861 |

Results aggregate the four heavy-tail regimes. W80 won at kurtosis 10 and 30, while conventional K-means VQ won at 100 and 300. Independent replication confirmed this reversal.

## Operator verdicts

| Transfer | Verdict |
|---|---|
| **A — Demolition** | Retain Schur compensation. Regularize downstream fitting. Exact free-gradient cancellation is achievable under the stated conditions. |
| **B — Sports balls** | Advance W80. The signed spherical grid also beat matched RTN on weight MSE in all 32 heavy-tail LUT-3 trials. |
| **C — Bearings and gyroscopes** | Retain rotation independently. Reject unconditional expert reassignment, which changed 44.26% of test routes. |
| **D — Manufacturing** | Retain curvature-adaptive residual removal with explicit metadata accounting. |
| **Full braid** | Reject as the default. The validation rule vetoed C×D in 47 of 48 trials. |

## Verification status

- **Python** — Executed and reproduced the benchmark results.
- **Lean** — The `import Init` proofs compiled successfully under Lean 4.28.0 WebAssembly, without Mathlib, `sorry`, or custom axioms. Exact 4.37.1 compilation remains unverified.
- **Delivery** — The read-only workspace had no project checkout. Both private documents contain the standalone implementations and results. The interactive embed was blocked by the environment’s approval policy, so the companion document supplies CSV data and a tested Python filtering tool.

These are synthetic research results. Production checkpoint accuracy, inference throughput and perplexity remain untested.