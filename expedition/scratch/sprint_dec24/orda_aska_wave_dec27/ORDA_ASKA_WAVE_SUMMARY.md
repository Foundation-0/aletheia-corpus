# ORDA-ASKA WAVE DEC27 - Summary (5 PRs, all OPEN, orda-aska, 2026-12-27; all CI SUCCESS; full: FULL_DIGEST)
1. math0#378 https://github.com/Foundation-0/math0/pull/378
Walsh row sets: safe<=>unimodular<=>regular<=>5 rules<=>no excluded minor (resolves pc-wsc#14 k>=6
w/o Seymour, Lean-complete). Thm2: translation-invariant regular matroids on abelian 2-groups = M(H_T)
(paper proof). Thm3: NEW 42el/r20 & 72el/r32 transitive 3-conn non-graphic regular matroids (3-sums
M(K_7)/M(K_9) with M*(K_3,3) over Steiner lines). Thm4: counts 4/144/10,880; 187 orbits <=16.
Limits: Thm2/3 paper+Python only (241/241 faults caught).
2. interp#39 https://github.com/Moissanite-Labs/interp/pull/39
Order-k swap gaps (B=2^k,T=5B/4,U=11B/8): nonzero order-k array has exactly B positives or >=T; k>=4
with <U positives forces 3 forms. Balance test when each token wins <C_k corners; certificate <=> core
group; cap irremovable: <=2^(m-k) tokens on <=2^m points. Open: k>=5 ray bound <3B/2; Gordan steps
outside Lean. No live-model claims.
3. weft#565 https://github.com/Moissanite-Labs/weft/pull/565
Splice index of C*relu(Wa): indep anchors -> 1,2,inf; affly dependent w/ bias -> every positive int
+ inf; antipodal +/-1 -> exactly h any h>=1 (4N+10 rows, width 4h+6). Corridor law: exact check order
min(b,h) with <=b edits/row. Limits: Thm2/4 hand-proved, 6 hosts checked; Conjecture D open.
4. kernels#64 https://github.com/Moissanite-Labs/kernels/pull/64
RNE serial-add free alphabets: free<=>no zero,no mixed signs,avoids 17 patterns (F1-F10,N1-N7); 4-letter
obstructions {5,6,7,18} up / {-3,-5,-7,-15} down. Counts (mag 1-20): 611 up, 2,749 down; comm bound
ceil(n*log2|A|) bits. {a,2a} group sizes = C(s,k). LIVE M1 Max witness: 4 arms (ARM64 scalar, Metal
add/FMA, simdgroup_float8x8 matrix) each 245,936 FP32 words vs exact integer oracle, 0 bit mismatches.
Ships serial.metal/.mm/.cu (sm_86 replay, AMX/NEON not run).
5. holosphere#36 https://github.com/Moissanite-Labs/holosphere/pull/36
H2 Barrington: error map S=U+V, refresh index = least k with S^k=0. SU(2) S^3=0: 12 gauges x4 lifts;
intervals (-0.382754...,0.844740...) & (-0.354737...,0.617381...), deg-37 poly roots. |U|,|V| >=
sec(theta+/2)>1.038449; pointwise SU(2) bound fails in SU(3) (189/1024@c=1/8). No contracting gate on
su(3) in A_5(7,080)/PSL(2,7)(27,552)/3.A_6(31,356). SU(3) refresh index 4 (half-turns)/5 (swaps);
index-5 witness: Krawczyk box radius 1e-45, S^5=0, max|(S^4)_ij|>=3.552. Open: nonswap W 3 eigenvalues.
## Ping-pong hooks (x86 + RTX 3080 sm_86 / Lean 4.37.1)
- Run kernels#64 serial.cu on our sm_86 vs the M1 Max 245,936-word witness; replay all 5 Lean bundles
  under 4.37.1; rebuild math0#378 Thm3 matroids; weft#565 min(b,h) bounds edit-check on 8 GiB VRAM;
  kernels#64 comm bound feeds our quantization work.
