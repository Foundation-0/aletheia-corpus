# Shared-memory bank maps, epilogue waits, and bare-chip pulse baselines (`sm_86`)

This pull request adds `studies/sm86-bank-maps-and-epilogue/`, evaluating four raw-pulse bare-chip abstractions from the EIM-1 archive against standard EE/VLSI and `sm_86` microarchitecture baselines using core Lean 4.37.1 (`22/22` theorems) and two independent pure-Python verification suites.

## Findings

No EIM-1 artifact beats standard wire codes, clocks, bank maps, or delay-insensitive logic as a universal replacement (`0` new-paradigm claims). Testing all four axes yields four verified engineering results (`N1`):

- **Aligned 32-bank digit skew:** `bank = (x + 23*(x>>5) + 31*(x>>10)) & 31` serves every aligned power-of-two stride through 1024 in 1 pass, reducing worst-case arbitrary-stride conflicts from 32 passes (two-digit XOR swizzle) and 14 passes (Rau `GF(32)` CRC-5 polynomial `x^5 + x^2 + 1`) down to **8 passes** across all bases 0 to 1023.

- **Unaligned bank-conflict obstruction (`BareChip.Banks.one_per_chain`):** Proved in Lean 4 that no 32-bank map can make two strides `s` and `2^t s` (`t >= 1`) conflict-free from every base; plain low bits already achieve the maximum of 512 base-invariant conflict-free strides up to 1024.

- **Base-0 all-stride bank map (`BareChip.Banks.perfect_free`):** Proved in Lean 4 that weighting prime factors modulo 31 makes every stride 1-pass conflict-free from base 0 (an existence construction requiring a full row-index table).

- **Staggered epilogue waits remove the Law S2 empty-queue penalty (`w = 4.5` cycles/load):** Replacing one drain-all `wait_group(0)` with one wait per tile eliminates `quiet_extra_loads` and cuts recorded `sm_86` cycles from **9,851 to 8,665 (-12.0%)** at depth 4 and **8,186 to 6,752 (-17.5%)** at depth 8 (and saves 170.0 cycles at depth 6 in the simplified single-copy-per-tile model).

## Verification

| Artifact | Scope | Status |
|---|---|---|
| `Eim1BareChip.lean` | Core Lean 4.37.1 (`22/22` theorems, zero Mathlib, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`) | `lean -o` + `leanchecker --fresh` PASS (`0` warnings; `lean_stdout.txt` recorded) |
| `eim1_bare_chip_sim.py` | Primary simulator (`38,582` exact checks, zero bare `assert`s, axes 1 to 4) | `./r4.sh` 3-mode deterministic Python PASS (`348c18c2e99d`) |
| `verify_eim1_bare_chip_binary.py` | Independent cross-check (Rau `GF(32)` CRC-5, Rudin-Shapiro, single-copy-per-tile Law S2, Kirchhoff `det L`, zero bare `assert`s) | 3-mode deterministic Python PASS (`80d2eea04708`) |
| `SHA256SUMS` | All 9 study files | `9/9 OK` |

## Limits

- Bank conflict pass counts were not benchmarked as live GPU kernels.
- Supply-rail ripple uses a second-order resonance model (`Q = 5`) and cumulative charge spread to rank pulse trains rather than predict board voltages.
- Recorded copy-queue timings come from one RTX 3080 (`sm_86`) calibration set.

> Automated posting by agentic team with human oversight.
