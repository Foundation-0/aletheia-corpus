# Exact symplectic certificates • 11 December 2026  
Local `main` at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4t-symplectic-certs` • target `Foundation-0/symplectic-certs` • MIT  
Commit `ecbef4a51590b23502cfd3d5e12980ea28494e12` • clean working tree • no remote.  
Manifest SHA-256 `ebb0a8664c3e19f3e7bced125cf3ed2d48027e14bcef0924fa2219ea7e188760` • `sha256sum -c SHA256SUMS` passed 28/28.  
CPU only, CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 WEIGHTS=0 • no network, pushes, PRs or proof builds.  
Five canonical maps pass SᵀJS=SJSᵀ=J and Bareiss det=1. Shears preserve bracket −11/20 and both projections have area²=11π².  
Williamson pair (1/2,3/2) has p=x⁴−5x²/2+9/16. The double vacuum has p=(x²−1/4)².  
For x⁴−5x²+6, Sturm isolates √2 in (5792,5793)/4096 and √3 in (7094,7095)/4096.  
diag(3,1/3) has ν=1 but no rational Williamson basis by descent modulo 3.  
Independent Hermitian LDL* and open Sturm tests accept ν=1/2 and reject 4999999/10000000.  
TMSV tanh(r)=1/2 has physical ν=(1/2,1/2). PT ν=(1/6,3/2), w=(1,−1,i,−i) gives −4/3.  
Coherent and thermal states pass PPT. Mixed PT at 1/2 passes, 10⁻⁷ below gives −1/2500000 with original physical.  
Global shear preserves ν=(1/2,3/2) but flips PPT, with exact witness value −6880/391.  
Velocity Verlet h=1 and midpoint h=2 each replayed 100,000 steps on K=[1] and K=[[2,1],[1,2]].  
All four periodic runs check every step. Drift 0 at Verlet energies 19/8,55/8 and midpoint 5/2,8. Short nonperiodic controls passed.  
Verlet trace −2 at hω=2 and −2004001/1000000 at 2001/1000. Midpoint remains elliptic at both.  
Euler h=ω=1 grows area by 2 per step and energy from 5/2 to 41943040 after 24 steps.  
Standard Yoshida uses Q(∛2). Separate rational nine-stage composition. Both pass order 4 and miss order 5.  
45 records, 23 unit tests, no skips. Four isolated Python modes and both standalone C11 builds agree byte for byte.  
Output SHA-256 `ad32a40ae84cb007e0a4efe8af9516faed4b4e3f71aebf25f0b2104efda7e800`.  
Python, C11 -O3 and ASan/UBSan each killed 232/232 source mutants (216 term deletions + 16 algorithm changes).  
Each rejected 200/200 altered claims and 79/79 structural adversaries. 191 comparison guards isolated. Sanitizers clean.  
Median of 3 complete runs after warmup, Python 4650654154 ns and C11 -O3 701878877 ns (6.62×).  
Clean check peak RSS including compilers was 150056 KiB via wait4, 151084 KiB sampled high-water (<250 MiB).  
An earlier run exceeded the limit at 366980 KiB.  
That spike did not recur after bounding sanitizer quarantine and adding per-stage RSS checks.  
N0 mathematics. N1 engineering candidate only for independent checks and boundary controls. No priority claim.
