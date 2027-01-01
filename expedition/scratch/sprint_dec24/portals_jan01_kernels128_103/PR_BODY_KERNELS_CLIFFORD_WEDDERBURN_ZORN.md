Adds standalone Lean 4.37.1 proofs, exact Python verifiers, and single-machine laptop GPU and CPU end-to-end benchmarks covering algebraic matrix multiplication (addressing #128) and selective conceptual-graph query amortization (addressing #103), with zero overlap against #130, #131, and #132.

## Changes

All files live under `studies/clifford-wedderburn-zorn-e2e/`:

| File | Role |
|---|---|
| `CliffordWedderburnZornCore.lean` | 32 public theorems importing only core `Init` (zero external libraries, zero warnings, zero `ofReduceBool` or `native_decide`). |
| `check_axioms.lean` | Prints axiom dependencies for all 32 public theorems (6 zero-axiom, 1 `[propext]`, 25 standard `[propext, Classical.choice, Quot.sound]`). |
| `verify_clifford_wedderburn_zorn.py` | Pure standard-library exact integer and rational verifier with zero bare asserts and byte-identical output across isolated, optimized, and warning-as-error runs. |
| `bench_clifford_wedderburn_zorn_sm86.py` | Reproducible GPU and CPU stage-split benchmark with independent Python integer exactness verification on every cell. |
| `RECEIPT_SM86_CPU_E2E.json` | Recorded laptop GPU and CPU receipt (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, 93 GPU cells and 7 CPU context lengths). |
| `README.md`, `SHA256SUMS.txt` | Study guide, reproduction commands, boundaries, and checksums. |

## Key results

| Area | Proven or measured result |
|---|---|
| Amortization crossovers (`T1` to `T7`) | Exact cleared-rational bounds for `N*_cold`, `R*_reuse`, `L*_cold`, and `L*_amort`; 16-world paired sign test gives `p_raw = 1/65536` and Holm-6 `p_adj = 3/32768 < 0.0001`. |
| Wedderburn Dirac splitting (`T8` to `T16`) | `Cl(1,3) (x) Z/mZ ~= M_4(Z/mZ)` across all 53 odd prime-powers up to 256 (24 Tier-A `b=0`, Hensel lift `13 -> 169`, top-9 product `> 2^68`, 4x MAC collapse `256 -> 64 N^3`). |
| Cl(0,6) Kronecker-Pauli butterfly (`T17` to `T24`) | 6 explicit generators biject 64 blades to signed Pauli triples with `Gram = 8`, cutting pack/unpack `512 -> 192` adds (0 muls, 0 tables), proving the exact `2^24` FP32 ceiling at `N=512`, and absorbing `L1=8` modulo any odd `m`. |
| Non-associative Zorn and Chebyshev pool (`T25` to `T32`) | Explicit associator witness, universal width-`4K` 8-GEMM equivalence (2x MAC collapse), sharp `int32` ceilings `K_max = 8,256 / 32,767 / 33,286`, exact mod-256 centering (`0 ppm` transfer regret at `512^3` 24-bit), and 54-channel Chebyshev `362`-bit pool (`2,027,025x` lift over `256` plus odd primes). |

## Validation

| Check | Result |
|---|---|
| `lean --root=. -M 2048 -j 1 -DwarningAsError=true` | Exit 0 (32 public theorems, zero warnings) |
| `leanchecker --fresh CliffordWedderburnZornCore` | Exit 0 |
| Uncached transitive axiom audit (`--all --compare-lean-cache --fail-on-cache-bug`) | 611 roots, 4,463 exact / 4,586 hardened nodes, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Python 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout SHA-256 `24dd4efebb73e47e186d88963986711c9e467181f0c67202a69b1398eb57d135`, `0` AST asserts |
| Laptop GPU (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, RTX 3080, TF32 off) | 93 cells: 84 exact (`max_abs_err = 0` via independent Python `int`), 9 lossy FP32 controls flagged and excluded; `0 B` PyTorch leak, `2 MiB` post-exit VRAM, `0` compute apps |
| Real CPU stage curve (`L = 16..1024`, `RAPL` unreadable without root) | Cold losses at `L = 128..512` (`0.67x` to `0.75x`), cold crossover at `L = 1024` (`1.20x`, `506x` lower peak RAM), 4-query reuse wins `2.60x` to `8.60x`; zero-shot Swahili lower bound `48/96` vs multilingual ceiling `96/96` |

## Measured wins and losses (uncontrolled laptop)

| Regime | Measured outcome |
|---|---|
| Real `low_exact` / `wide_42b` | Native INT8 wins `low_exact` (2.34x dev at `N=1024`). 9-ch RNS loses at `N<=256` (7.27x slower at `N=64`) and wins at `N>=512` (3.17x vs FP64 and 1.89x vs Ozaki FP32 at `N=1024`). |
| Dirac `wide_64b` / `mod_241` | 9-ch INT8 wins every `N=32..512` (4.35x to 7.65x dev, 3.06x to 5.93x cold). 1-ch mod 241 hits `1.14 ms` dev at `N=512` but is PCIe-bound when cold (`8.44 ms`). |
| Cl(0,6) `low_exact` / `wide_64b` | Direct INT8 wins every `N=16..256` (2.35x to 5.61x dev). 9-ch loses cold/dev at `N=128` (1.11x slower on 4x-reload packing despite 7.53x faster GEMM) and wins at `N=256` (1.32x dev, 1.74x stationary-B). |
| Zorn `low_24b` / `wide_64b` | Direct 24-bit INT8 wins every `N=32..512` (3.65x dev at `N=512`). 9-ch loses at `N<=128` (72 sequential launches) and wins at `N>=256` (3.50x dev at `N=512`). |
| CPU graph vs attention (`L=16..1024`) | Cold graph compilation loses to BLAS attention at `L=128..512` (`0.67x` to `0.75x`), crosses over at `L=1024` (`1.20x`, `506x` lower peak RAM), and wins `2.60x` to `8.60x` under 4-query reuse. |

> Automated posting by agentic team with human oversight.
