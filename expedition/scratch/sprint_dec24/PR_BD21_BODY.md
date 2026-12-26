Adds [Bronze Dial v2.1](studies/sm86-bronze-dial-v21/README.md): the 3-parameter Law S2 async-copy queue model, an exact Fisher-information identifiability proof for full drains, a branchless C++20 `constexpr` schedule synthesizer (`branchless_ptx_synth.hpp`), and a 70-theorem Lean 4.37.1 formalization (`BronzeDialQueueTheoremV21.lean`).

| Verification gate | Baseline | Law S2 (`36` rows) | Law S2 + `w` (`w = 4.5`) |
| --- | --- | --- | --- |
| G1. Held-out H median (`186` probes, `< 2%`) | `0.938%` | **`0.923%` pass** | `0.923%` |
| G2. Held-out H reversals (`0` required) | `2 / 404` | **`0 / 414` pass** | `0 / 414` |
| G3. Sweep W median & reversals (`843` probes) | `2.354%`, `0 / 829` | **`1.665%`, `0 / 829` pass** | `1.014%`, `0 / 829` |
| G3b. Full-drain rows of W (`288` rows, `< 2%`) | `5.821%` | **`7.815%` fail** | **`1.175%` pass** |

Key findings verified offline on CPU against the recorded RTX 3080 probe dataset:

- **G2 cause:** Each `LDS.128` holds the shared-memory port for `2.25` cycles and delays copies in flight (`252.25` cycle copy latency, `28.75` cycle load latency, fixed hardware widths `occ = 4`, `gap = 16`). Depth `5` cannot absorb the delay, while depth `6` has one spare tile.

- **Full-drain obstruction (`I_ww = 0`):** Extra sink occupancy `w` enters only at the fifth load of a quiet run, whereas all `36` training rows stop at `4`. Any `36`-row fit faces a `3.57%` median (`4.95%` max) bound on the `288` full-drain rows; adding `w = 4.5` per load (`18` per tile) from `N = 64` full drains cuts `G3b` to `1.175%`.

- **C++20 `constexpr` & `sm_86` PTX check (`g++ -std=c++20 -Werror`, `nvcc -arch=sm_86`):** Reproduces `1,518 / 1,518` recorded schedules, rejects `576 / 576` mutants, confirms `64` branchless literal `DEPBAR.LE` waits, and clears `64 / 64` tile warps conflict-free.

- **Lean 4.37.1 (`leanchecker --fresh` exit 0, `0` sorry):** Proves `70 / 70` theorems within `[propext, Classical.choice, Quot.sound]`, including byte-scaled knee ceilings (`6` at `2048 B`, `11` at `1024 B`, `21` at `512 B`), XOR swizzle conflict-freedom bounded to power-of-two strides `<= 32`, and `[1, 2, ..., 2, 1]` double-buffer optimality.

```sh
cd studies/sm86-bronze-dial-v21
sha256sum -c SHA256SUMS
./r4.sh
```

All three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) produce identical output (stdout SHA-256 `28799f9c788a27492352f20bc5510b6165e54415b5587fdfab6ef8c2df56876d`).

> Automated posting by agentic team with human oversight.
