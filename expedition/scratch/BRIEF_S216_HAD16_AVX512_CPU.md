# Brief: `s216-had16-avx512-cpu` — Track S216 (`EXP-Q99b`, Smith `4.9200`): `Sloane Had.16.3 x D H_16` Anti-Collapse RHT (`trymirai/uzu`) + `AVX-512` Split-Scale Exact-16 Kernel (`llm.asm` -> `Moissanite-Labs/silikernels`)

## Objective (Strictly CPU-Only, Zero GPU/PyTorch, Zero Claude)
Execute **`EXP-Q99b`** (`$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, `WAVE23_UNIFIED_CONVERGENCE_MAP.md` — inspect via bounded `rg -n` + `<=120L` slices!) in `$HOME/Projects/expedition/track-s216-had16-avx512-rht/`:
1. **Exact Anti-Collapse Randomized Hadamard Transform (`Sloane Had.16.3 x D H_16` vs Standard `H_16`):**
   - `Track S203` (`Foundation-0/math0#55`) proved in pure-`Init` Lean `4.36.0` that `SLOANE_HAD_16_3_INT` achieves exact max off-diagonal coherence `-3/7 < -1/3`, strictly beating Sylvester `H_16` on adversarial coherent outlier inputs (connecting `trymirai/uzu` block-RHT + `SiliQuant` outlier-smoothing!).
   - Build an exact pure-$\mathbb{Q}$ (`int`/`Fraction`) + C11 (`-O2 -Wall -Wextra -Werror`, plus `-fsanitize=address,undefined` UBSan/ASan 0-error!) verification suite comparing `Sloane Had.16.3` (16x16 inequivalent Hadamard class 3) vs standard Sylvester `H_16` under:
     - Exact orthogonality (`H^T H = 16 I`, `0` drift, exact integer arithmetic!)
     - Worst-case adversarial coherent outlier vectors (Sylvester Walsh-row traps where standard `H_16` collapses ALL energy into 1 coordinate `||H_16 x||_inf / ||x||_2 = 4.0`, vs `Sloane Had.16.3` anti-collapse dispersion!)
     - Post-quantization INT4/INT8 SQNR & clipping-error reduction on heavy-tailed / Walsh-coherent synthetic & real-distribution activation blocks (strictly `cal/eval` seeded splits + R5 shuffled/non-orthogonal decoy controls!).
2. **Exact-16 Split-Scale `AVX-512` / Portable C11 Kernel (`llm.asm` `VPMADDUBSW` `u<=128` Safety + `Moissanite-Labs/silikernels` Parity):**
   - Inspect `$HOME/Projects/expedition/track-s202-*` (bounded `<=120L` slices) for the verified `u<=128` `VPMADDUBSW` overflow guard & `GF(2^61-1)` Freivalds/SECDED conventions.
   - Implement a clean portable C11 + runtime-detected `AVX-512` (or clean `AVX2`/scalar fallback checked via `__builtin_cpu_supports`, ZERO illegal-instruction SIGILL on host CPU — check `lscpu` flags first!) split-scale `Had.16.3` / `H_16` INT8/INT16 dot-product kernel with:
     - Exact bit-identical agreement (`max_abs_err = 0`) between SIMD kernel, scalar C11 reference, and pure-Python exact integer oracle!
     - Explicit `u<=128` / `INT16_MAX` overflow proof & runtime guard (zero UB under `-fsanitize=address,undefined`!)
     - Deterministic CPU throughput micro-benchmark + R5 must-fail controls (broken sign bit, non-orthogonal decoy matrix, `u=129` saturation overflow injection caught cleanly!).

## Mandatory Verification Gates
1. Lock `PREREGISTRATION.md` first (with `gate_verification_scope`, kill gates `KG-1..KG-4`, R5 must-fail controls).
2. Compile & test C11 binaries cleanly in a temporary dir (DO NOT leave compiled ELF binaries in the tracked folder — zero ELF files per `SOP-14`!), verifying `0` warnings under `-Wall -Wextra -Werror`, `0` errors under `-fsanitize=address,undefined`, and exact `0`-error parity with Python exact oracle!
3. Build `verify_s216_exact.py` (`--write`, `--check`, `--test`, `3x -I` bit-identical parity, strict JSON typing, `>= 15` R5 must-fail controls, `aletheia mutate` targeting `100%` kill rate!) + `STAGE1_VERDICT.json` + `STAGE1_REPORT.md`.
4. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s216-had16-avx512-rht" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`/`mutate`!; confirm `0` ELFs, `0` `__pycache__`, `0` leaks!).
5. Keep context `<300K`.

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Verdict (`PROMOTE_TO_STAGE2` / `PARTIAL_UNLOCK` / `FALSIFIED`), `KG-1..KG-4`, exact worst-case crest-factor & INT4/INT8 SQNR gains of `Had.16.3` vs Sylvester `H_16`
- C11/SIMD + UBSan/ASan parity (`max_abs_err=0`, `0` UB, `0` ELFs left behind), `R5` kill count, `aletheia mutate` %, `3x -I` SHA-256, `audit-check` status, and file paths/SHAs
- Immediately call `swarm_wait` in the same final turn.
