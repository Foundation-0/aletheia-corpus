# ASTRA-79 · SpinorFlow compiler audit and operator transfer

**LPI-438 | Pilot the byte planner and numerical checks. Withhold speed, superiority and universal stability claims.**  
Target `evaccorp/spinorflow` at `3cb46d2b99c83a5321d8b992242ffe33dbe2439f`. Header locations below are relative to `include/spinorflow/`. All tests were local and CPU-only. GPU figures are observations about supplied JSON.

* **Reproducibility.** Stock native targets failed. A compatibility rebuild passed all 15 CPU test files across Make and supplemental runs. The stock scalar path passed separately.
* **Scale.** All 22 host layout totals agree with the independent model. The published expression undercounts every row. Only five displayed sizes round correctly with loxo disabled, two with it enabled. A legal planner label can point at an unavailable backend.
* **Math.** The Cayley factor is proper orthogonal. The stated sphere denominator and several ball bounds fail. Both geometric board types still execute a gated MLP. Two distinct mechanisms use the loxo name.
* **Evidence.** All 34 accepted benchmark records show zero stack and spill counts. **25 of 34** fall below 98% top-1 agreement with FP32. None measures large-language-model throughput.

## 1 · CPU replay and failure isolation

`CPU_REPLAY.json` records expanded commands, per-attempt exits, group counts, diagnostic totals, log digests and numerical probes. Raw logs, headers, models and binaries remained disposable. Host was an i9-11900H with AVX2, AVX-512 VL/VNNI and no AVX-VNNI. Tools were `g++ (GCC) 16.2.1 20260810`, GNU Make 4.4.1 and Python 3.14.8, with local Python 3.13.18 for recovery. Used `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `ulimit -c 0` and `TMPDIR=$PWD/build/tmp` after copying the clone to `/tmp/astra79_sf_build`. No CUDA compiler, device launch or external fetch. PTX generation tests emit text.

| Attempt in the copy | Exit | Observation |
|---|---:|---|
| `make cpu` and `make test` | 2 each | First compiler target fails under `-Werror`. GCC flags inlined signed-byte vector resizing at `spinor_ir.h:162–172`, libstdc++ `stl_algobase.h:949`. |
| `make portable-test` | 0 | 134/134, generic scalar with AVX disabled. |
| `make CXX='g++ -Wno-error=array-bounds' test` | 2 | Both compilers built. Unified tests passed. V2 emitted code died by SIGILL. GDB located VEX `vpdpbusd` in Go9 W-cycle W8A24. `Makefile:64–65,78–79,85–86` forces AVX-VNNI. `tools/autotune_cpu_backend.py:161,916–917` also conflates the two VNNI feature bits. |
| Stream Makefile with `-mno-avxvnni` replacing `-mavxvnni`, same warning override | 2 | V2 and V3 standalone passed. LLGLAB E0 compilation stopped at `-Werror=stringop-overflow` in `stl_algobase.h:923` via the temporary vector at `codegen_llglab_cpu.h:1074`. Neither GCC diagnostic alone proves a runtime memory error. |
| Also demote `stringop-overflow`, or append all three overrides via a local compiler wrapper | 2 each | All five Make C++ tests and first two Python tests passed. Both CLI scripts independently exit 1 on Python 3.14.8. An unescaped percent in argument help fails parser construction before tuning, `tools/spinor_autotune.py:1781`. |
| Wrapper plus `make PYTHON="$PY13" test` and `make -B PYTHON="$PY13" test` | 0 each | Full rerun and forced rebuild passed. Rebuild had two array-bounds warnings, one string-overflow warning and the expected clone metadata notice. Wrapper appended `-mno-avxvnni -Wno-error=array-bounds -Wno-error=stringop-overflow` to system GCC. No edits to upstream files. |

**Count reconciliation.** `Makefile:39–91` runs unified 134, V2 19, fusion 38, standalone three families, LLGLAB 12 planning cases plus four 10M executions and one C ABI case, Python planner four cases, smoke three and two CLI scripts. The hygiene shell check also passed. Separately ran `tests/test_clean_release.py` and five C++ tests with `-std=c++20 -O2 -pthread -Wall -Wextra -Wpedantic -march=native -Iinclude -Iinclude/spinorflow -Ibuild`. Chess 46, Go9 1,404, Hex9 200, MCTS 279 and generated AVX2 24 passed, all exit 0. One pedantic `__int128` warning at `go9_bitboard.h:23`. Chess's optional external validation data were absent (`tests/test_chess_bitboard.cpp:114–122`). **2,144** is the subtotal from eight explicitly counted suites, excluding the repeated 134 and suites reporting groups only. Both CUDA test files were excluded.

**Parity boundary.** E6 prefill vs decode differed by up to 6.98e−10, or 4.66e−10 at four loops. E0/E2/E5 reported zero. These are 12-byte synthetic inputs with a 1e−4 gate (`tests/test_llglab_v3_compiler.cpp:138–195,221–285`). V2 W8A8 reached 8/8 top-1 per small case with up to 6.53e−5 logit error. W8A24 has a separate exact thread-count comparison (`tests/test_v2_avx2_compiler.cpp:110–134`, `codegen_avx2_cpp.h:487–489,518–566,592–606`). No inference about GPU parity follows.

## 2 · Byte accounting and the two different thresholds

### Independent liveness calculation

Let $A(x)=16\lceil x/16\rceil$ and $[x,y,\ldots]=A(x)+A(y)+\cdots$. Write $p=A(D)$, $f=A(d_{\rm ff})$, $h=4$ for heads divisible by four with $H\ge8$, otherwise $h=H$. Define $a=h\,d_h$, $o=2(A(a)+8)$, $U=2N(p+8)$, $Y=2Np$. Let $C$ be input channels, $r$ squeeze width, $q$ the maximum of one and the readout widths, and $\ell$ the loxo bit.

* Type 12 reserves $T=2ND$ except at $D\ge144$ or $(N\ge81,D\ge96)$, where it moves to global memory. Other types have $T=0$.
* Only mode 3 has $M>0$ here. Split $4MD=P+G$ between persistent $P$ for $D<144$ and temporary prefix $G$ otherwise. The macro count is 16 at 8×8 and 9 on the other supported grids.
* The persistent extent is $[4ND,T,P,U,4C]$. Add the largest **one** of these simultaneous sets.

| Live phase | Byte extent |
|---|---|
| spatial / attention / gating | $[Y]+\max([U],[6Na,8Nh\ell,No\,\mathbf1_{H>h}],[16D+4r])$ |
| feed-forward | $[2N(f+8)]$ |
| stem | $[NC]$ |
| readout | $[G,12D+4q]$ |
| macro | $[G,2Mp,6Ma,Mo]$ |

This describes dynamic storage relative to the arena base. The offsets round independently. The raw array declaration at `mobius_fused_ptx.cuh:833` has no explicit 16-byte qualifier. Device base alignment, launch allocation granularity, static resources and occupancy remain unmeasured. See `mobius_fused_ptx.cuh:398–519,834–855,2584–2611,2709,2880–2881` and `ir.h:509–565`. The printed formula at `docs/COMPILER_SCALE_REVIEW.md:29–31` drops $4C$, byte rounding, the squeeze alternative, input, readout and coarse peaks. It retains width padding and the eight extra half elements. The verifier evaluates both expressions independently.

### Row-by-row reconciliation

Rows refer to `docs/COMPILER_SCALE_REVIEW.md:43–53`. Entries show **loxo off / on**, collapsed when equal. Δ is allocation minus displayed binary-unit value in **bytes**, including fractional bytes from the printed precision. A star means ordinary rounding at that precision explains the difference. No displayed value equals the exact allocation.

| Line · N×D | Printed equation B | Actual layout B | Δ B | GPU policy · CPU policy |
|---|---:|---:|---:|---|
| 43 · 81×30 | 33,048 / 34,992 | 33,072 / 35,024 | −2,768 / −816 | A · 1 |
| 44 · 81×48 | 49,680 / 52,272 | 49,696 / 52,288 | +32* / +2,624 | A · 1 |
| 45 · 64×60 | 55,040 / 58,112 | 55,120 / 58,192 | +28.8* / +3,100.8 | A · 1 |
| 46 · 121×48 | 73,360 / 77,232 | 73,376 / 77,248 | −44.8* / +3,827.2 | A · 2 |
| 47 · 64×96 | 75,776 | 75,856 | −22.4* | A · 2 |
| 48 · 64×144 | 98,304 | 98,384 | −22.4* | A · 2 |
| 49 · 64×192 | 141,312 | 141,392 | −3,401.6 | B · 2 |
| 50 · 144×192 | 389,376 / 396,288 | 389,392 / 396,304 | +85,878.4 / +92,790.4 | B · 2 |
| 51 · 256×256 | 794,624 / 802,816 | 794,640 / 802,832 | −44,220.8 / −36,028.8 | B · 2 |
| 52 · 1,024×768 | 11,042,816 | 11,042,880 | −491,456 | B · 2 |
| 53 · 4,096×4,096 | 218,234,880 | 218,234,944 | −10,354,624 | C · 2 |

**Assumptions and cross-check.** The table omits loxo and several widths. I used type 15 where $M$ is stated and type 13 elsewhere, input channels (4,4,18,3,18,18,18,4,4,16,16), squeeze widths (12,16,16,16,24,32,32,24,32,0,0) and $q=16$ as a nonbinding upper bound for board readouts. Hex9's three channels give the same aligned result as Go9's four. The tenth row uses illustrative sequence channels. For nonbinding input scratch, a change from $C$ to $C'$ shifts the result by $A(4C')-A(4C)$. Row 43 needs eight bytes for state alignment and another eight with loxo. The aligned channel vector accounts for the remaining differences from the equation, including 8 bytes of padding for chess and 4 for Hex11.

In the temporary copy, a C++ host probe evaluated only the layout declarations at `mobius_fused_ptx.cuh:398–520` with CUDA attributes erased and byte-equivalent 2/8-byte scalar/vector surrogates. It compared each result to the real `PlanExecutionRegime`. All **22/22** totals matched both the planner and Python. Only the first six are compiled geometries. The last five are arithmetic projections with no corresponding fused launch (`mobius_fused_ptx.cuh:799,2140–2166`). No hidden kernel is assumed.

**Preset drift.** `ctrl_spec.h:659–676,1814,1831,1858,1880,1902,1919,1926,1934–1946` and `tools/make_synthetic_ctrl1.py:59–104` give different defaults. The 16 KiB builder starts at FF width 78, the fixture uses 44. Some smaller fixtures use four ticks. Hex9 and Hex11 W-cycle presets start at 98 and 94. The 4 MB test uses $D=252,H=6$ with loxo, giving **831,504 B**, distinct from line 51. The 10 GB test specifies 16 input channels and exactly 10 GiB of weights. `tests/test_unified_ir_and_scale.cpp:257–317` tests regime labels and coarse ranges. CPU workspace at lines 46–48 is 266,240 / 281,600 / 402,432 B, all beyond 262,144 B (`ir.h:567–574,611–625`). Thus the CPU column also fails there.

### Resource cliffs

**A → B.** With the requested sm_89 limit $S=101376$ B, line 48 has **2,992 B free**. Its 56,400-byte prefix plus 41,984-byte FF peak wins over the 18,176-byte coarse phase. Keeping $M_{\rm cur}$ permanently would require 107,600 B. Instead 9,216 B are written out and reloaded, **18,432 logical global bytes per board**, with no guaranteed L2 hit (`mobius_fused_ptx.cuh:1819–1835,2997–2998`). This refutes unconditional zero activation traffic at `docs/COMPILER_SCALE_REVIEW.md:27,56–57`. The explicit buffer is distinct from register spills. At this geometry FF 336 gives 100,432 B and 337 gives 102,480 B. No universal weight-size cutoff follows.

**B → C.** `ir.h:331–333,468–479,574–607` defaults to a 72 MiB RTX 4090 profile. Use the specified 32 MiB for the 8 GB Laptop 4060. If the descriptor omits packed size the planner uses a parameter estimate plus truncated 1/32 overhead. It selects C first for $W>4C_{L2}$, otherwise B if $L>1$ or $S_{\rm requested}>101376$, otherwise A. Kernel availability is a separate bit. Carveout and CTA counts are estimates. `DiagnoseSupport` uses a different approximation (`mobius_fused_ptx.cuh:2169–2201`).

| Assumed device | Ideal whole-weight capacity | Last byte before policy C | 86 MiB, L=12 | 160 MiB, L>1 |
|---|---:|---:|---|---|
| 4060 Laptop | 33,554,432 | 134,217,728 | B, over capacity | C |
| 4090 | 75,497,472 | 301,989,888 | B, over capacity | B, over capacity |

At 55,120 B per CTA the real host planner returned A for both 33,554,433 and 134,217,728 weight bytes on the 32 MiB profile, then C one byte later. **Four times L2 is a software rule.** For a live set $W+X$, exceeding capacity rules out simultaneous residency. Fitting does not guarantee hits. Replacement, contention, KV and execution order matter. Weight streaming can occur on either side of the label. Ada's off-chip memory is GDDR, with “HBM” used here only as the generic regime name.

**Backend gap.** `ctrl_gpu_evaluator.cuh:1724` calls the loader in `ctrl_spec.h:2008–2067`. Its hybrid classification (`ctrl_spec.h:198–203,225–229,850–865`) requires $L=1$ and manifold triples. CPU probing that loader accepted 9/11 synthetic checkpoints and rejected **both** multi-layer fixtures for tied depth. Unified CPU import accepted both. `mobius_ir.h:1428–1429` is separately restricted. Fallback attention stages whole K/V rows, with at most 32 channels per head in the shown dispatch (`ctrl_gpu_evaluator.cuh:908–945,2523–2562`). At $N=2048$, 32-wide FP32 K/V alone costs 524,288 B per block before positional data. Unsupported head widths cannot be treated as a verified tiled LLM path. LLGLAB separately allocates a dense per-stage cache (`codegen_llglab_ptx.h:1912–1925`).

**Separate compiler.** `tools/spinor_codegen_ptx.py:1267–1278,1457–1487,1524–1595,1715–1724` budgets an older model format with a 99,840-byte safe target, 101,376-byte opt-in maximum, phase maxima and optional CTA splitting. The tiers successively offload intermediate storage and stream weight chunks. They do not implement the three unified regimes. The benchmark files exercise this older family.

### What tying actually buys

For an explicit full-width model with four attention projections and three gated FFN matrices, let $P=4D^2+3Dd_{\rm ff}$, $W=wP$ bytes, and $F=2BNK(P+2ND)$ FLOPs for dense bidirectional attention including QK and AV, with multiply-add counted twice. Exclude elementwise work, scales and side branches. This is a declared model. Exact board costs additionally require attention width, squeeze weights, macro structure, quantization metadata and per-tick fields (`mobius_ir.h:408–427`, `spinor_ir.h:148–159`).

For one cold fill per distinct block into L2, common traffic $X$ and equal work,

$$I_{\rm tied}=\frac F{W+X},\quad I_{\rm untied}=\frac F{KW+X},\quad
\frac{I_{\rm tied}}{I_{\rm untied}}=\frac{Kw(4D^2+3Dd_{\rm ff})+X}{w(4D^2+3Dd_{\rm ff})+X}.$$

The weight-only gain is exactly $K$ under those assumptions. For one FP16 input and output, $X=4BND$. If weights travel **from L2 to SMs** each tick, both transfer $KW$ under the same tiling and the weight-only ratio is **1**. A CTA holding weights locally, or repeated evictions, changes that count. The six variables cannot determine measured cache traffic.

At $N=D=2048,d_{\rm ff}=8192,K=8,B=w=1$, $W=64$ MiB, eight untied copies cost 512 MiB. Ideal intensities are 36,864 vs 4,608 FLOP/B, gain $33/5$ including 16 MiB common I/O. One block fits only the larger cache before other traffic. The FP32 state alone is 16,777,216 B, **over 165×** the CTA cap. The 10.1 GiB table estimate even exceeds the 8 GB device before KV. The single-CTA execution opportunity disappears. No numerical speed-collapse factor can be deduced.

## 3 · Exact operators and counterexamples

### Rotation, sphere and ball

**Cayley.** For $A x=\omega\times x$, $A^3=-\|\omega\|^2 A$ yields $R=I+2(A+A^2)/(1+\|\omega\|^2)$. Since $A^\top=-A$ and the factors commute, $R^\top R=I$. Both $\det(I\pm A)=1+\|\omega\|^2$ give $\det R=1$. No finite real pole exists. The excluded half-turn is approached at infinity. The independent quaternion action satisfied the linear solve, Gram and determinant checks on 28 rational axes. `ctrl_spec.h:2090–2103` and `ctrl_gpu_evaluator.cuh:100–111,306–321` implement this factor in floating arithmetic for $\omega=c_\omega B$. Type 11 then adds a componentwise scaled field, which can change norm. Type 12 omits rotation. Starting at $e_1$ with $(0.1,0.2,-0.3)$, the CPU factor alone had signed squared-norm defects −2.51e−8, +7.68e−7 and +5.77e−6 after 1, 128 and 10,000 applications without reprojection.

**Type 12.** Put $p=\tanh(\|B\|/2)\widehat B$, $a=1+\|p\|^2/4$, $z=p\cdot x$, $d=a^2+\|p\|^2+2az$. The implemented projective action is

$$y=\frac{(a^2-\|p\|^2)x+2(a+z)p}{d},\qquad
\|y\|^2-1=\frac{(a^2-\|p\|^2)^2}{d^2}(\|x\|^2-1).$$

Thus a unit input stays unit exactly, and applying the opposite field inverts the sphere action. Its effective ball parameter is $p/a$ with limiting radius $4/5$. This saturates. The antipode stays fixed. For $\|x\|=1$, $d\ge(a-\|p\|)^2=(1-\|p\|/2)^4\ge1/16$. The 1/4 lower bound at `ctrl_gpu_evaluator.cuh:113` fails already at $p=3e_1/5,x=-e_1$, where $d=2401/10000$. The stem divides by $\sqrt{\|z_0\|^2+10^{-8}}$, so a zero stem remains zero and even nonzero finite stems start inside the sphere. The identity propagates this defect.

`mobius_ir.h:475–490`, `ctrl_spec.h:2130–2136,2554–2569`, `ctrl_gpu_evaluator.cuh:243–263` and `mobius_fused_ptx.cuh:79–86,234–254,924–940` use a small-field series below $10^{-4}$, finite-precision tanh otherwise, and approximate reciprocal on the optimized PTX route. For $x=e_2$, fields $20e_1$ and $100e_1$ gave the same CPU pair (0.97560972, 0.21951219), near $(40,9)/41$. At finite $10^{20}e_1$ the FP32 squared norm overflowed and the effective field vanished. Infinite input gave NaNs. These are CPU observations.

**Type 13.** With $c=\sigma(\kappa)/4$, $u=x/(1+3c\|x\|^2/20)$ and $v=B/\sqrt{1+25c\|B\|^2/9}$, put $D_0=1+2c\,u\cdot v+c^2\|u\|^2\|v\|^2$. Then

$$y=\frac{(1+2c\,u\cdot v+c\|v\|^2)u+(1-c\|u\|^2)v}{D_0},\qquad
1-c\|y\|^2=\frac{(1-c\|u\|^2)(1-c\|v\|^2)}{D_0}.$$

The ball is invariant. Even zero field damps nonzero states. $\sqrt c\|v\|<3/5$ gives saturation. The CPU extreme-field probe again lost the finite field at $10^{20}$ and returned NaNs for infinity. See `mobius_ir.h:495–524`, `ctrl_gpu_evaluator.cuh:272–300,2241` and `mobius_fused_ptx.cuh:256–286`.

**Strict bounds falsified.** Use zero initial state, $c=1/16$, repeated $B=(4795200/1999)e_1$. Set $t=999/1000$, $v_*=(6/5)t/(1+t^2)$, $r=\sqrt c\|x\|$, $u_*=r/(1+3r^2/20)$. The exact axial recurrence is $r'=(u_*+v_*)/(1+u_*v_*)$. The step-seven $r^2$ starts **0.917801286**, above 0.9178. At step eight $u_*^2$ starts **0.709113743**, so $1-u_*^2<0.2909$. Reversing the eighth drive gives $D_0=(1-u_*v_*)^2$ starting **0.244774497**, below 0.2448. Host FP32 produced 0.91780138 for step seven. This defeats the strict bounds in `ctrl_spec.h:61–68,2625–2626` and `ctrl_gpu_evaluator.cuh:269`. From the bounded stem a corrected invariant holds. In particular, $r\le0.95805$ implies $r'^2<0.91786$ and $1/D_0<4.09$. The defect identity maximizes radius for parallel vectors. The scalar envelope increases in both radii here and maps the endpoint with $v_*=3/5$ strictly inward. The antiparallel denominator gives the reciprocal bound. All comparisons use fractions.

### Bridge and the two loxo operators

**LLGLAB bridge.** At subsequent core-loop entries each head maps row $x_h$ to $x_h U_h$. A proper Procrustes fit for paired matrices $X,Y$ would take $X^\top Y=P\Sigma Q^\top$ and $U=P\,{\rm diag}(1,\ldots,\det(PQ^\top))Q^\top$. The code loads, transposes and multiplies 4,096 coefficients per head. There is no fit, Gram test or determinant test here (`codegen_llglab_ptx.h:1125–1145,1766–1775,2297–2306`). A supplied $2I$ doubles norms and a reflection passes a shape check. Even a valid FP32 rotation can drift. Synthetic tests construct Givens pairs (`tests/test_llglab_v3_compiler.cpp:95–105`). The verifier checks a rational 64-dimensional example and a scaling counterexample.

The LLGLAB vertical step is a separate family. `codegen_llglab_ptx.h:1154–1178,1193–1245` applies half-angle pair rotations around a rational gyro step and a capped boost. With $J$ a quarter-turn per plane and $P_\perp$ projecting off the field and its $J$ image, the gyro is Cayley on $J P_\perp$ with scalar $\omega_g\,dt\,\|f\|^2/(2\sqrt{\|f\|^2+10^{-6}})$. The sphere branch uses the standard unit-offset boost with default cap 0.4 (`fusion_ir.h:325`). The ball variant translates in the reversed operand order and adds radial dynamics and a smooth trap (`codegen_llglab_ptx.h:1292–1313`).

**Board loxo, Stage A.** For grid displacement $(i,j)$ let $d^2=i^2+j^2$ plus $ij$ on hex grids. Two per-head softplus outputs $\eta,\delta$ give $\phi=\min(8,\eta d)$, $z=e^{-\phi}$, $t=(1-z^2)/(1+z^2)$ and $s=2z/(1+z^2)$. Form $n=\sqrt{k^\top k+10^{-12}}$, $u={\rm clip}(k_0/n,\pm0.999999)$ and $g=1+ut$. Use the transformed key

$$k'=\big(n(u+t)/g,\ s k_{\perp}/g\big),\qquad m=g(1+z^2)/2.$$

**Stage B.** For $d>0$ the logit is $q^\top k'/\sqrt{d_h}-\delta d+\log m$. Row softmax mixes **unchanged** values. At zero distance the reference takes the original scaled dot. With loxo disabled the alternative uses a learned relative table. The SMEM indicator pays for $(n,u)$ per key and active head. See `ctrl_spec.h:277–297,2086,2834–2863`, `mobius_ir.h:526–552` and `ctrl_gpu_evaluator.cuh:929–1002,2172–2186`.

**Fusion discrepancy.** The fused route absorbs $g$ into an online softmax weight, algebraically equivalent away from zero. Its neutral distance bin still uses $nu$ for the first key component (`mobius_fused_ptx.cuh:1133–1148,1167–1175,1198–1216,2844–2858`). For a positive nearly axial key where clipping binds, $nu\ne k_0$. For example take $\epsilon=10^{-12}$, $k_0=(1-\epsilon)/2$, all other components zero and $n=(1+\epsilon)/2$. Even before rounding the deficit is about $5\times10^{-7}$. This is a source-level counterexample to diagonal equality. Half storage and approximate exponentials add separate errors.

**Causal LLGLAB loxo, Stage A.** Modes 2–4 rotate both Q and K in 32 planes by absolute phase $p\omega_r$ using paired-head frequencies, including zero-frequency heads. For lag $\tau$ let $\lambda_r=\gamma_0+2\alpha\omega_r+\delta_r$ with positive learned coefficients, $l=\min_r\lambda_r$, $a_r=e^{-(\lambda_r-l)\tau/2}$, and $p_r=(\|k_r\|^2+\epsilon^2/32)/(\|k\|^2+\epsilon^2)$. For each key head $j$ compute $T_j=\sum p_r a_r^2$, $K_j=e^{-l\tau}T_j$ and $s_{ij}=\sum_r a_{jr}\langle q_{ir},k_{jr}\rangle/\sqrt{T_j}$ with rotated inputs. The implementation floors $T$ at $10^{-30}$. Grouped heads share KV. Mode 3 quarter-turns the partner K and V, mode 4 duplicates them.

**Stage B.** For each key position, form a Hermitian logit matrix with diagonal $\beta_i s_{ii}$ and off-diagonal
$\sqrt{\beta_1\beta_2}[\kappa_x(s_{12}+s_{21})-\mathrm i\kappa_y(s_{12}-s_{21})]/2$.
Here $\beta_i$ is eight times softplus or defaults to eight. Preserve the scalar part and cap the traceless spectral radius $r>3$ to $3+\tanh(r-3)$, giving $H$. With $D_K={\rm diag}(\sqrt{K_1},\sqrt{K_2})$, the real-arithmetic target is $W_j=D_K\exp(H)D_K$, $S=(\sum_j W_j)^{-1/2}$, $y=\sum_j S W_j S v_j$. The emitter uses shifted exponentials, small-radius polynomials and determinant floors. See `codegen_llglab_ptx.h:1350–1453,1467–1476,1536–1648,1823–1836` and `fusion_ir.h:281–285,1435–1477`. The exact tests use rational attenuation and mass factors, including a noncommuting two-weight normalization example. They do not evaluate transcendental functions as rationals.

**Comparison.** RoPE alone gives relative orthogonal phase. ALiBi adds a distance slope, and a relative table adds a displacement-only constant. With zero query, board mass still varies with key direction at fixed distance. It therefore cannot generally be any of these alone. A vanishing boost recovers a distance penalty. Equal plane rates remove the differential attenuation in the causal operator. Without head coupling and clipping, that case reduces to scaled rotary content with linear decay. No supplied matched training, quality or extrapolation trial establishes novelty or **loxo-rel > RoPE**.

### Norm-free claim

| Route | Normalization and position | Feed-forward |
|---|---|---|
| Board type 7 | Pre/final RMSNorm, relative table or board loxo. No LayerNorm or RoPE found. | SwiGLU |
| Board type 12 | No RMSNorm, LayerNorm or RoPE found. Triple normalization at stem, signed gains and diagonal tether. Same position choices. | SwiGLU |
| Board type 13 | No RMSNorm, LayerNorm or RoPE found. Radial squash, damping and gains. Same position choices. | SwiGLU |
| LLGLAB | Independent enums. Manifold 0 has RMSNorm. Attention 0 uses Q/K RMS and RoPE, other modes use grouped unit norms and rotations, optionally normalizing attention output too. | Two input projections, gated or bilinear activation, output projection and optional linear branch |

Evidence spans `ctrl_spec.h:101–107,191–197,813–820`, `ctrl_gpu_evaluator.cuh:2462–2498,2637–2653,2672–2683,2747–2780`, `mobius_fused_ptx.cuh:884–944,1347–1383,1412–1473,1491–1542,1643–1648`, `mobius_ir.h:973–996` and `codegen_llglab_ptx.h:130–132,1104–1122,2188–2231,2241–2274`. **Zero RMSNorm survives for board types 12/13. Zero MLP fails for both.** LLGLAB cannot certify those type IDs.

## 4 · Benchmark integrity and evidence lineage

`reports/ptx_fusion_bench_v2.json` has **21 trials, six checkpoint names, 14 distinct IDs**. Use (checkpoint, ID) as identity. There are 19 passes, one early rejection with stack/store/load 184/180/180 B and no performance, and one FP16 failure at 96.875% top-1 (lines 9–48, 3159–3229). No winner is designated. `reports/best_config_chess_64k_w1.json` has **15 accepted and five FP8-TC rejects** at 87.5% (lines 2492–2515,2666,2817,2968,3119). The winner duplicates the first candidate. It maximizes $0.65\,{\rm peak}_{pipe}+0.35(32\cdot10^6/t_{32,\mu s})$ as required by `tools/spinor_autotune.py:1243–1255`.

* **Gate reconstruction.** All accepted entries have positive compilation times and register counts, split counts where applicable, zero reported stack/stores/loads, zero ring differences and 100% precision-matched top-1. All 40 timed trials use synthetic validation. Checked resource fields, both SMEM requests, parity, rounded latency/rate consistency, peak selection and ranking. Default gates are top-1 ≥98%, value MAE ≤0.005 for FP16 or ≤0.01 otherwise, ring difference ≤1e−6 (`tools/spinor_autotune.py:662–680,722–746,939–943,1148–1164`). FP32 agreement is diagnostic. In the two accepted sets, 15/19 and 10/15 miss 98% against FP32, with minima 57.812% and 70.312%.
* **Spill evidence is incomplete.** No accepted entry reports a spill or explicit execution fallback. The files lack raw per-symbol assembler logs and a binding to the actual binary. The Python parser defaults missing fields to zero. A CPU-only synthetic parser probe with 44 registers and a compile time but no spill line produced three zeros. An empty transcript produced no kernels. Target selection can substitute the first entry, skip a missing split, or reduce an empty collection to zeros. The spill switch can also disable rejection (`tools/spinor_autotune.py:164–228,1044–1069,1782`). This is a fail-open possibility, with no evidence that it occurred in these winners.
* **Different tuner.** `schedule_autotuner.h:492–530,586–618` compares estimated registers, SMEM, constants and YMM use to budgets. `fusion_ir.h:661–700` similarly derives spill flags from counts. Neither constitutes an assembler audit. V1 passes reaching 182 registers do not violate a separate V3 estimate limit.
* **Rate context.** The selected FP8 E4M3, four-way, four-slot graph entry is $N=64,D=54,K=8$ with a 31,831-byte 8-bit weight estimate. It reports 128 registers, 73,904/70,576 B SMEM and 70.312% FP32 top-1. B=64 gives **348,378.7** ordinary vs **816,674.3** pipelined boards/s. Peak **849,002.6** is at **B=256** (`reports/best_config_chess_64k_w1.json:7–65,104–230`). The fastest pipeline in that sweep reaches 872,695.1 at B=256 (line 528). In the fusion file the maxima at B≤64 are 348,840.7 ordinary and 842,318.2 pipelined, with B=1 only 9,386.7 ordinary. Its best pipeline rises to 852,774.2 at B=256, while the 256k-named trials peak at 336,418.8 (`reports/ptx_fusion_bench_v2.json:100–905,1388–1870,1871–1993,2300`).

These files cover small board models. They do not establish strict <256 KiB, all stated N/D ranges, or B≤64 as universal limits. Filenames do not certify packed sizes. No paired cuBLAS/PyTorch baseline supports **10–25×**, and no LLM row supports extrapolation. The 500k–850k range is selective and pipeline-dependent. The claimed bandwidth model is computed from I/O and tier assumptions (`tools/spinor_autotune.py:853–872`). No counters were supplied.

**ASTRA-08 comparison.** `../../codex_ultra_blitz_dec29/astra08_evaccorp_spinor_hexode/ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md:3–19,125–163,297–331` reports fixed-field identities but also a deployed HexODE Stage 2B pair expanding 1.81× despite directional gain 0.709. That result comes from the prior audit. `../PORTAL_SPINORFLOW_DIGEST.md:40–47,66–73` records the LLM-generated paper disclaimer. Here we reproduced CPU compilation with overrides, import, scheduling, emission and limited numerical tests. No evidence here validates general contraction, acceleration, a BAOAB training process, paper quality metrics or superiority of the positional scheme.

## 5 · SOP-27 and clean-room design note

Applied the local four-test interpretation at `../../portal_lpi436_n0sys_weft96/SOP27_WHY_PEEL_LPI436.md:33–42`. Test capacity, representation and the inverse claim before naming a physical limit.

| Test | Persistent → tiled | Tiled → off-chip / fabric |
|---|---|---|
| T1 · Implementation | Recompute concurrent live bytes, check dispatch and test loader acceptance. Missing head specializations and tied-only loaders are repairable. | Override the 4090 default. Demand per-symbol spill evidence and separate actual cache traffic from model output. |
| T2 · Representation | Re-evaluate widths, padding, aliasing and macro lifetime. Moving 9,216 B changes eligibility and adds transfer cost. | Compare packed bytes including scales, KV and workspace at fixed precision and quality. Distinguish cold fills, L2 reads and pipeline rates. |
| T3 · Invert the claim | Hold model weights fixed and change sequence length. Tile rows or replay a phase. Conversely a tiny unsupported shape can fit and still fail dispatch. | Separate weight tying from residency by varying reuse distance and batch. A 160 MiB stack changes planner labels across devices while exceeding both caches. Compare equally provisioned routes. |
| T4 · Certificate | A required simultaneous set over 101,376 B cannot reside in one such CTA. A 16 MiB state alone proves this case. The certificate applies to that schedule and storage format. | A set over physical cache capacity cannot all be hot. Neither the four-cache threshold nor multi-chip necessity is a theorem. A communication schedule must respect injection, directed cuts and dependency latency. |

**Recommended implementation order.** These are original design proposals for our stack. No stack or issue was modified.

1. **HoloEmit / SiliKernels / SiliQuant — certify the live set before tuning.** Represent each allocation by lifetime, extent, alignment, precision and alias class. Emit an independently checkable peak and explicit global transfers. Separate layout feasibility, available specialization, compiled resources and measured performance. For the 4060 profile start at 101,376 B and 32 MiB, subtract observed concurrent KV, scales and scratch. Reject unknown binaries, missing base/split logs, any spill under a zero-spill objective, or disagreement with a declared FP32 quality gate. Sweep FF 336/337, input tails, cold/warm cache and batch. Promote only after matched end-to-end latency improves.
2. **SiliKernels / Weft — fuse a bounded triple update and streamed relative attention.** Keep FP32 state, scale inputs before forming norms, and expose the key-dependent mass with an exact identity path at zero distance. Tile keys with an online maximum and normalized value sum. Compare plain rotary, slope, table and boost variants at matched width, compute and seeds. Reject nonfinite outputs, broken antipodes or identity, excessive drift, and quality regressions. Keep the dense bridge optional and validate its Gram matrix and orientation at import.
3. **Weft / weft-loom#96 / kernels#113 — make movement explicit.** Preserve local tied weights across ticks when possible. Emit dependency-tagged per-tile messages for reduce-scatter, all-gather and routed experts. First simulate the LPI-437A 432-node directed graph (three outgoing, three incoming, diameter six) against degree-matched Kautz and fixed MoE routing. Count actual serialized bytes including scale metadata, link load, queue peaks, p99 completion and fault reroutes. Require a deadlock-free channel dependency certificate. For fixed traffic use $T\ge\max(\max_e b_e/C_e,\max_U b_{\rm required}(U)/C_{\rm out}(U),T_{\rm critical})$ with directed cut obligations after permissible aggregation. Delay hardware work until the trace beats matched baselines with identical results. A graph diameter is insufficient, and loop tying alone does not eliminate collectives.

Local anchors are `../../portal_lpi437_brainstorm5/raw/moissanite-labs_kernels_113.md:5–11`, `../../portal_lpi437_brainstorm5/cayley_fabric_work/INTERFACE_CONTRACT.md:43–48,110–129` and `../../codex_ultra_blitz_dec29/astra77_weft96_graph_pilot/ASTRA77_WEFT96_REPORT.md:3–12`. The latter reports a 512/512 tie with fixed MoE. The interconnect's Cayley graph and the rotation's Cayley transform have different roles.

## 6 · Reproduction and boundary certification

Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` and `sha256sum -c SHA256SUMS.txt` here. `--write` regenerates receipts. The R4 runner reads the historical CPU record and independently checks all 22 totals. It does not rebuild the deleted clone. It hashes all 68 tracked files, checks commit and cleanliness, and runs both scripts with `-I -B`, `-I -O -B` and `-I -B -W error`. All six exited zero, stderr empty and stdout byte-identical per script. Three-file AST audit found zero bare assertions and zero inexact literals or casts. JSON decimals are parsed directly as fractions. Exact checks cover algebra after the transcendental parameterization. Empirical FP32 observations are separate.

**Mutations.** 30 in-memory computation changes plus 29 altered report records. **59/59 assigned kills, zero survivors, zero misattributions.** Unexpected exceptions receive no credit. The suite checks clean baselines before and after. The receipt includes each expected and observed failure identifier. SHA-256 below binds the code, observations and R4 results. The manifest also covers this report and excludes itself.

**Clean-room certification.** I reviewed the restricted source under the requested MITNC-1.0 boundary (`LICENSE:7–30,32–63`). The independent verifier and transfer design contain no imported vendor code, verbatim implementation or reproduced prose. Only mathematical analysis, factual measurements, identifiers, commands, hashes and source locations are retained. Temporary compilation and layout isolation occurred solely inside the disposable copy. No network, GPU work, redistribution or edits to `repo/`, `raw/`, `cartography/` or `verification/`. The temporary build directory was removed and the checkout and audit directory checked for bytecode.

| File | SHA-256 |
|---|---|
| `verify_smem_and_operators.py` | `b1020336152ac64590404111c158ffb3bdad1adbe189371667ded55784bc2471` |
| `mutate_audit.py` | `4706e732cb5eb1308d2061d47d08bcf053c68a9a7d01eef0aa8d2e4b48611c52` |
| `run_r4.py` | `49cf09027f6b7316282bfea851ed6facde8b680cad248a54009f1bf37bc19e93` |
| `CPU_REPLAY.json` | `3b20821bd9c50764b1aee0f21203396efdf6d39393068d5e869dbed1f35aad21` |
| `R4_RECEIPT.json` | `4d2b8b120e7c9e5f499afd720cdf22d9685e6d0763ca6f9e5c1c683844c02b22` |
| `PORTAL_SPINORFLOW_DIGEST.md` | `8c565a2d998ed29f05e1452e98862909750578accd4445c23feb2eb166680720` |
| `ptx_fusion_bench_v2.json` | `a2509adabbb0dc1e0b4e900f3833f9e8d13525efa6b3653aa62248ea508659df` |
| `best_config_chess_64k_w1.json` | `69d1d6d4b15aafd695a792d8eebd4c33c81eeece658a007fe2c1ded8554ef2b7` |
| `ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md` | `50ee9523ca2d14b035e1b8e86a91d1699da13307da838d983f88bd9a4c072ed5` |
