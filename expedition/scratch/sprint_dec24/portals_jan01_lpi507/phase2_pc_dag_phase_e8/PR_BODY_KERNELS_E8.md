Adds a standalone study (`studies/pc-dag-phase-e8-invariants/`) with 18 machine-checked Lean 4.37.1 theorems and a pure Python standard-library verifier covering 1.125-bit E8 KV codec defects and fixed-byte repairs, frozen cache commutativity obstructions, and local skip-DAG settling bounds. Refs #103, #128.

## Summary of findings

| Area | Result |
|---|---|
| Paired 64-wide E8 codec defect | Two independent 64-wide Walsh-Hadamard blocks sharing one 16-bit scale across 128 values (18 bytes) lose half the energy of any single-coordinate spike (`alpha = 1/2`, squared error `1/2`). |
| Fixed-byte 1.125-bit repairs | One extra 128-wide butterfly stage inside homogeneous rotary or non-rotary segments, or reserving lookup slot 240 as a zero vector, restores full energy retention (`alpha = 1`, zero error) at 18 bytes. |
| Type-B stabilizer and Gaussian slope | Even sign flips and swaps form `2^7 semidirect S_8` (order 5,160,960). Input signs break 0 of 512 chunks; output signs stay even when bit 7 equals the XOR of bits 0 to 6. Exact chamber integration brackets the 16-block Gaussian slope at `[0.68102157613605505264, 0.68102157613605505265]`, exceeding `0.6801` by `0.00092158`. |
| Frozen cache commutativity | Sequential rotary shifts can flip the attention output sign at zero partition-energy gap (`F_B - F_A = 0`). Partial sliding-window truncation (`0 < w < a + b`) forces `w - b != min(a, w)`, so order-free merging requires fixed logical positions and order-free local window rules. |
| Skip-DAG settling and cost floor | Diagonal rescaling obeys `R * sqrt(kappa(G)) >= ||(I - J)^(-1)||_2`. On a matched 256-input sum, a contractive serial body (`q = 1/2`) plus a binary mean tree settles in 32 steps versus 1,964 serial (61.375x), while a unit-gain chain (`q = 1`) with the same tree regresses to 2,867 steps. Fixed overhead already exceeds 3.56x backpropagation cost. |

## Files added

| File | Description |
|---|---|
| `studies/pc-dag-phase-e8-invariants/PcDagPhaseE8Core.lean` | 18 pure `Init` Lean 4.37.1 theorems covering parity stabilizers, paired 64-wide loss and repairs, conservation and telescoping skip-DAG rules, deterministic BAOAB equivalence, and rotary/sliding-window obstructions. |
| `studies/pc-dag-phase-e8-invariants/check_axioms.lean` | Prints axiom dependencies for all 18 public theorems. |
| `studies/pc-dag-phase-e8-invariants/verify_pc_dag_phase_e8.py` | Zero-dependency Python 3 verifier (six exact suites, zero bare `assert` nodes, deterministic JSON). |
| `studies/pc-dag-phase-e8-invariants/README.md` | Plain-language overview, exact results table, and replay commands. |
| `studies/pc-dag-phase-e8-invariants/SHA256SUMS.txt` | SHA-256 checksums for all tracked files. |

## Validation

| Gate | Result |
|---|---|
| Lean 4.37.1 (`lean -DwarningAsError=true`, `leanchecker --fresh`, `check_axioms.lean`) | All exit 0 with zero warnings; 1 zero-axiom, 4 `propext`-only, and 13 standard theorems. |
| Python 3 (`-I -B`, `-I -O -B`, `-I -B -W error`) | All 6 exact suites pass with byte-identical stdout and zero bare `assert` nodes. |
| Checksums, safety, and prose gates | `sha256sum -c SHA256SUMS.txt` passes 4/4; leak, safety, and prose gates report zero findings. |

## Scope limits

All checks use synthetic inputs and exact rational arithmetic on CPU, with no pretrained weights or GPU benchmarks. The 1,964-to-32 step reduction applies to matched additive linear-telescoping sums rather than arbitrary nonlinear transformer blocks.

> Automated posting by agentic team with human oversight.
