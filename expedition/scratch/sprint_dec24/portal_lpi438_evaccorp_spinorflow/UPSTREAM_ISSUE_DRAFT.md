While running an independent CPU-only verification and cross-pollination check against commit `3cb46d2b`, connected to our Loxo-Rel vs. RoPE study and our earlier Spinor/HexODE operator notes, a handful of concrete reproducible build bugs, exact mathematical counterexamples, and planner and benchmark catches surfaced. Sharing them here in case they are useful.

All observations below are CPU-only (no CUDA launches) and verified with independent exact rational checks.

## CPU build and ISA portability catches

**AVX-VNNI vs AVX-512-VNNI SIGILL.** `Makefile:64-65,78-79,85-86` passes `-mavxvnni` unconditionally, and `tools/autotune_cpu_backend.py:161,916-917` conflates the AVX-512 VNNI and AVX VNNI feature bits.

On CPUs with AVX-512 VL/VNNI but without VEX AVX-VNNI (tested on an i9-11900H), the emitted V2 Go9 W-cycle W8A24 code traps with `SIGILL` on VEX `vpdpbusd`. Replacing `-mavxvnni` with `-mno-avxvnni` resolves the trap.

**Python 3.14 argparse crash.** `tools/spinor_autotune.py:1781` has an unescaped `%` in an argument help string, which fails parser construction with exit 1 on Python 3.14.8 before tuning starts. Doubling the percent (`%%`) avoids the crash.

**GCC 16 -Werror build breaks.** `make cpu` and `make test` hit `-Werror=array-bounds` (`include/spinorflow/spinor_ir.h:162-172` via libstdc++ `stl_algobase.h:949`) and `-Werror=stringop-overflow` (`include/spinorflow/codegen_llglab_cpu.h:1074` via `stl_algobase.h:923`).

With `-mno-avxvnni -Wno-error=array-bounds -Wno-error=stringop-overflow` and Python 3.13, all 15 CPU test files passed (2,144 explicitly counted checks across the Make targets and supplemental C++ suites), and `make portable-test` passed 134/134 unmodified.

## Exact mathematical counterexamples and repaired bounds

**Type 12 sphere denominator lower bound** (`include/spinorflow/ctrl_gpu_evaluator.cuh:113`). The stated `1/4` lower bound on $d = a^2 + \|p\|^2 + 2a(p\cdot x)$ fails at $p = \frac{3}{5}e_1$, $x = -e_1$, where $d = 2401/10000 < 1/4$.

The exact sharp bound on the unit sphere is $d \ge (a - \|p\|)^2 = (1 - \|p\|/2)^4 \ge 1/16$. The Cayley rotation factor (`ctrl_spec.h:2090-2103`) is exact proper orthogonal algebraically ($\det = 1$, $R^T R = I$).

**Type 13 Poincare ball strict trapping bounds** (`include/spinorflow/ctrl_spec.h:61-68,2625-2626`, `ctrl_gpu_evaluator.cuh:269`). Starting from zero state with $c = 1/16$ and repeated $B = (4795200/1999)e_1$, the exact axial recurrence reaches $r_7^2 \approx 0.917801286 > 0.9178$ at step 7 (host FP32 reproduces `0.91780138`).

At step 8, $1 - u_*^2 < 0.2909$, and reversing the 8th drive gives $D_0 \approx 0.244774497 < 0.2448$.

A slightly widened invariant does hold rigorously from the bounded stem: $r \le 0.95805$ implies $r'^2 < 0.91786$ and $1/D_0 < 4.09$. Separately, a finite extreme field $10^{20}e_1$ overflows the FP32 squared norm so the effective field vanishes, and infinite inputs yield NaNs.

**Board `loxo` fused-vs-reference diagonal discrepancy** (`include/spinorflow/mobius_fused_ptx.cuh:1133-1148,1167-1175,1198-1216,2844-2858`). At distance $d = 0$ the reference path takes the original scaled dot product while the fused route still uses the clipped $nu$ for the first key component.

When clipping binds ($\epsilon = 10^{-12}$, $k_0 = (1-\epsilon)/2$, other components zero), $nu \ne k_0$ gives a source-level deficit around $5 \times 10^{-7}$ before rounding.

## Loxo-Rel cross-pollination note

The codebase implements two distinct operators under the `loxo` name: (i) the board Mobius key-boost with key-direction-dependent mass $\log m$ (`ctrl_spec.h:277-297`, `mobius_ir.h:526-552`), and (ii) the causal LLGLAB $2\times 2$ Hermitian matrix-exponential head-coupled kernel $W_j = D_K \exp(H) D_K$, $S = (\sum_j W_j)^{-1/2}$ (`codegen_llglab_ptx.h:1350-1453`).

Neither reduces to plain RoPE + ALiBi in general: the board mass varies with key direction at zero query, and the causal kernel couples heads through a noncommuting matrix exponential.

Our public Loxo-Rel + avian sync + graph co-layer study is at https://github.com/Moissanite-Labs/weft-loom/pull/81, with our earlier Spinor/HexODE operator notes at https://github.com/Moissanite-Labs/weft-loom/pull/91. We are exploring clean-room convergences between these operators and will share any matched ablation or invariant findings that surface.

## SMEM liveness, bridge validation, and autotuner notes

**SMEM formula** (`docs/COMPILER_SCALE_REVIEW.md`). An independent 16-byte-aligned phase-max liveness model matches all 22/22 C++ host layout probes exactly, whereas the published summary expression undercounts all 11 displayed rows.

Separately, `ctrl_gpu_evaluator.cuh` and `ctrl_spec.h:198-203,850-865` reject multi-layer $L > 1$ fixtures that unified CPU import accepts.

**Autotuner spill parser and FP32 top-1 spread** (`tools/spinor_autotune.py:164-228,1044-1069`). Missing assembler spill lines default silently to `0`, a fail-open possibility with no evidence it occurred in these winners.

In `reports/ptx_fusion_bench_v2.json` and `reports/best_config_chess_64k_w1.json`, all 34 accepted entries report `0` spills and `100%` precision-matched top-1, while 25/34 fall below 98% diagnostic FP32 top-1 agreement (minima `57.812%` and `70.312%`). Making missing per-symbol assembler logs fail-closed and promoting an explicit FP32 agreement gate would tighten selection.

**Minor doc and import checks.** `codegen_llglab_ptx.h:1125-1145` loads the $64\times 64$ per-head bridge without a Gram orthogonality or determinant check, so a non-orthogonal matrix like $2I$ or a reflection passes shape validation.

Board types 12 and 13 do avoid RMSNorm, LayerNorm and RoPE as stated, though both still execute a gated SwiGLU FFN.

Posted via an automated research workflow on behalf of ahrazzle.
