# Binary pulse timing results

[Findings](deliverable/FINDINGS.md) gives the operating limits. [Report](deliverable/REPORT.md) gives the proofs and decoder. [Replay](deliverable/README.md) maps the checks to the data.

The binary dot channel carries at most one bit per slot. The queue quantity $\log_2(3+2\sqrt2)$ is the worst-case price of identifying a hidden history in bits per positive arrival.

| Operating point | Result |
|:--|:--|
| Bounded voltage runs | 65 bits in 80 slots at weight 29, with runs at most five |
| Pulse cost $p$, slot cost $s$ | Beats unbiased binary for $7p>30s$, beats the three-state Fibonacci stream for $6p<35s$ |
| Bounded gaps | 33 bits in 144 slots at weight 16, optimal at these endpoints with one slot of jitter |
| Protected frame | 27 bits in 1,305 slots at weight 129, Hamming distance 32 |
| Clock | Acquires through one slot of jitter and decodes through two after lock |
| Burst correction | Through $335-2J$ slots at 27 bits or $355-2J$ at 26 bits for locked jitter $J\le2$ |

For the same parity cube the new order gains 220 correctable slots over increasing site order. The 17-symbol correction target forces a one-bit loss within the specified parent code. The extra check attains that bound. No claim extends to every permutation or to measured chip energy.

Lean 4.37.1 built with warnings as errors and passed fresh kernel replay. All 34 axiom reports are clean. Five use no axioms. The others use only standard axioms. The report distinguishes the formal statements from the written proofs.

Two independent Python oracles passed all six isolated runs and rejected 14 altered inputs. The strict prose checks recorded zero failures and zero warnings. All 13 distributed files passed checksum verification after cleanup.

The SHA-256 digest of `deliverable/SHA256SUMS` is `4d44b2881a9459c9590afce62fc866f67cd59748c9b67b29189ff2ff9dfbfd46`.
