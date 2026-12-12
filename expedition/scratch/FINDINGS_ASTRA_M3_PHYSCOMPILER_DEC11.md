# Verge-Phys · Astra M3 · 11 Dec 2026
Local astra-m3-physcompiler commit `8d015c8e4a071aabd3c4ffd2db4d57fc18f04459` · clean tree · no push or PR.
Run `python3 -I -B reproduce.py build/replay`. Measured bundles remain under `build/final/`.
Three synthetic systems, 1,601 samples each, Δt 0.02, seed 12345, independent SO(3) frames and Gaussian σ 1e−5 per axis.
Gram lift and equivariant tensor fit on 1,067 rows, residual checks on 534 held out. Exact Q Lie-kernel nullities 2, 5, 1.
Max absolute coefficient errors before snapping were 1.940e−6 top, 2.341e−5 orbit, 7.745e−6 joint. All snapped errors 0.
Top and joint axis chord errors modulo signs ≤6.61e−7 and ≤2.30e−7. Euler shift gauge fixes min inverse inertia at 1.
Exact mode checked 24 rational discrete endpoint pairs per system with zero residual and produced the identical certificate.
Seed 55, σ 1e−4, changed fractional laws also recovered exactly. Joint gain changed from 4 to 3.
Each suite passed locked Lean 4.36.0 `lake build` and `leanchecker --fresh GeneratedCert` RC=0.
Pure Init, 7 generated application theorems + 29 helpers, 36/36 [] axioms, 67/67 Prop binders used. Lean rejected 3/3 altered statements.

Default noisy run · 100,000 equal-h steps per method · GCC C11 -O3 -march=native · long double · CPU clock including statistics.
| System and h | Peak relative drift or positive rise | RK4 | C ns/step | RK4 ns/step |
| --- | --- | --- | ---: | ---: |
| Euler top 0.4, H and Casimir | 9.661e−17, 8.100e−17 | 0.573361, 0.754848 | 554.01 | 67.59 |
| Quartic orbit 0.25, H and worst angular component | 1.968e−17, 2.937e−17 | 0.992158, 0.984281 | 1833.99 | 160.14 |
| Cubic joint 0.0125, maximum V rise | 0 | 0 | 142.70 | 32.08 |
Both joint runs reached V ≤ 1e−12 V₀ at step 1097. Midpoint feedback torque −4(p+P)/2 gives ΔV = −2h(p+P)².
At h/4 and matched final times, RK4 peak H drift was 0.109713 top and 0.092147 orbit. Both discrete laws stayed below 5e−17.
R5 modes `-I -B`, `-I -O -B`, `-I -B -W error` matched byte for byte, zero bare asserts.
Each rejected 134/134 compiler challenges and 27/27 runtime faults (100% of corpus), with 1,536 independent decimal C transition checks.
Law-4 scope covers exact algebra for endpoints satisfying the generated steps. No proof of solver existence, C rounding, physical safety or phase accuracy.
Family-limited synthetic identification and bounded Newton benchmarks cannot exclude all false laws or establish hard real-time deadlines.
K-06 exception during development · first broad-import probe peaked at 1,611,828 KiB (>1.5 GiB). Narrowed imports and added RSS guard.
Final suites used one Lean worker, CUDA disabled, sampled child-tree peak 1,022,320 KiB.

### SHA-256
- `GeneratedCert.lean` `cbab6a140e11edf3e7b1078eef0bc1b062353f5abc89b44d5515d5baf4238d85`
- `evidence/summary.json` `98f893112aaaf62d7eb5c296e0dc0dd29966620a1fdd4dded9519e858e3e25e4`
- `evidence/CHECKSUMS` `0c4e10616f5fe8f5a8fd5ddc4266b440ce1f16319b4813f9e21b97badba9ce00`
- `build/final/noisy/top/controller` `be6d5f7070d86213334243c3694a132b0014dd6cd22eeebdc1bb8dfce3bfd73d`
- `build/final/noisy/orbit/controller` `b1add08d173222bfed8f6fcc6cbf0bdf58f6f9d2a0fe9347fcb62edba251da05`
- `build/final/noisy/joint/controller` `7f76cd9bb4134f321866877d58372a4a044c2dd6f6c1008ee842903d36de56d4`
