# Dory 2.0 4B CrystalSpec v7 PR shipping receipt

Both PRs are open against `main`. The shipping checks ran on CPU with `WEIGHTS=0`. The RTX 3080 results came from the supplied artifacts.

| PR | Branch | Base commit | Verified head | Files |
| --- | --- | --- | --- | ---: |
| [Moissanite-Labs/kernels #43](https://github.com/Moissanite-Labs/kernels/pull/43) | `feat/dory2-sm86-mixed-w8-sparse-relu2-kernels` | `6f6548e693b351d5d13af09ad6fe9bc549fc5603` | `6d7e8201ff6ee7b129cebda3f46b7d43ee2992f7` | 6 |
| [Moissanite-Labs/quant #214](https://github.com/Moissanite-Labs/quant/pull/214) | `feat/dory2-4b-crystalspec-v7-e2e-engine` | `63488efb35bb7ce019c8f8ba43d570e123267950` | `e1ff811d17114de5c82b283c3788b8e2907e6102` | 8 |

## Verification

- CUDA 13.4 compiled the source for `sm_86` on CPU. All 89 kernel entries reported zero spill stores and loads.

- Five Python files passed compile, AST and import checks in `-I -B`, `-I -O -B` and `-I -B -W error`. Both engine and diagnostic self-tests returned byte-identical results across modes. The W4 pack round trip was exact, and the C11 suffix automaton returned `[40, 50, 60]`.

- Both diffs only add package files. Checksum coverage verified five kernels payload files and seven quant payload files. Each manifest excludes itself.

- The GitHub PR bodies matched the local drafts byte for byte and ended with the required disclosure. Both fetched heads and package files matched the local commits. Each README and PR body passed `verify_apros_gate.py --dupes` locally and after fetching with exit 0, zero errors and zero warnings.

- The shipped files and bodies had zero host paths, tracking ID matches or detected credentials. The diffs contained zero shared libraries or other binaries, zero Python cache artifacts (`PYCACHE=0`) and zero bare Python asserts. No checkpoint weights were accessed or downloaded.

- CodeQL default setup reported `configured` on both repositories. The PRs contain no workflow changes. GitHub checks were in progress at readback.

- Both staging clones and the temporary CPU build outputs were removed after verification.


## Evidence differences and packaging choices

- The sparse benchmark used synthetic activations calibrated to model sparsity. The raw kernel JSON reports W8 BF16 worst-case error of 0.003906. The README gives the 0.00098 bound for W4 and W8 FP16 and separately lists the W8 BF16 maximum.

- The kernel README includes the full split-K sweep of 0.917–4.953x at 4–8 rows alongside the narrative report's highlighted 1.39–4.87x.

- The end-to-end report gives 10.19 and 1.68 J/tok for eager and fused decoding. The JSON gives 10.157 and 1.692 J/tok. The README identifies both records and treats 100+ tok/s with a lightweight draft head as a projection.

- Quant links to pinned Stage 1A model source and companion CUDA source. The suffix automaton ships as C source. GPU entry points take an explicit checkpoint directory and a corpus path where needed. The full diagnostic requires `--allow-generated-code` because it executes model-generated Python.

