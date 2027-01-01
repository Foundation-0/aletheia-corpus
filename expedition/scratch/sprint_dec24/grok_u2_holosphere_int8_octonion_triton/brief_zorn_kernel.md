# Worker Brief: `zorn-int8-fused-kernel` (Priority #1 U-2 Depth-2: Mixed-Radix 2^8 Zorn + Odd-Prime Silicon Engine)

You own `mixed_radix_zorn/` in Swarm AB (`grok-u2-holosphere-int8-octonion-triton`).

## Breakthrough Mathematical Target
We proved that **Coxeter $E_8$ integral octonions** $\mathbb{O}_{E_8}$ have **ZERO ramified primes in $\mathbb{Z}$**: $\mathbb{O}_{E_8} \otimes \mathbb{Z}_2 \cong \mathrm{Zorn}(\mathbb{Z}_2)$ splits cleanly at $p=2$, giving **exact `uint8` hardware `& 0xFF` wraparound (`m = 2^8 = 256`) with ZERO Barrett/Montgomery modular reduction**, whereas Hurwitz quaternions $\mathcal{O}_{D_4}$ ramify at $p=2$ ($\mathcal{O}_{D_4}/(2)$ has a 4-element nilpotent radical $\mathfrak{p}/(2)$).

## Deliverables (Zero-Stub, Zero-Assert, R4 3-Mode Verified)
1. `mixed_radix_zorn/mixed_radix_zorn_crt.py`:
   - Exact pure-Python (`int`, `fractions.Fraction`, ZERO bare `assert`s) **Mixed-Radix RNS-CRT Octonion & Clifford Matrix-Multiply Engine** combining:
     - **The FREE 8-bit `m_0 = 256` (`& 0xFF`) Zorn channel** (ZERO modular division!) with
     - **Odd prime channels $p_i \in \{251, 241, 239, 233, \dots\}$** (Buckmaster `REAL_MODULI` subset) via exact Garner / mixed-radix CRT lifting to **64-bit, 128-bit, 180-bit, and 256-bit exact octonion GEMM**!
   - Explicitly compute the exact **channel savings & dynamic range gain** from adding the free `m_0 = 256` channel (`+8.00` free exact bits -> drops 180-bit octonion CRT from 24 to 23 moduli, 64-bit from 9 to 8 moduli, with zero modular reduction on channel 0!).
   - Explicitly implement & verify exact signed-centered INT32 overflow bounds `K_BLOCK_MAX` across all 4 engines:
     - Scalar RNS: `K_BLOCK_MAX = 131056` (`131056 * 128^2 < 2^31`)
     - Hurwitz $D_4$ ($M_2$): `K_BLOCK_MAX = 65528` (odd primes only; prove explicitly why $m=256$ FAILS for $D_4$ because of the 4-element nilpotent radical mod 2!)
     - Dirac $\mathrm{Cl}_{1,3}$ / $\mathrm{Cl}_{3,1}$ ($M_4$): `K_BLOCK_MAX = 32764`
     - `Spin(6)` $\mathrm{Cl}_{0,6}$ ($M_8$): `K_BLOCK_MAX = 16382` (signed centered `[-125, 125]` -> exact bound `17180`)
     - Coxeter $E_8$ Zorn mod-256 (8-GEMM `4K` / cross-product formulation): exact signed & unsigned `K_BLOCK_MAX` verified by hitting `K_BLOCK_MAX` (safe) and `K_BLOCK_MAX + 1` (overflows `2^31 - 1` on worst-case inputs)!
   - Verify exact round-trip `0` discrepancies against naive exact integer Coxeter $E_8$ octonion matrix multiplication (`M=8, N=8, K=16`, random 64-bit & 180-bit integer inputs, deterministic seed)!
2. `mixed_radix_zorn/MIXED_RADIX_ZORN_SPEC.md`: Clear specification of the fused CUDA/Triton PTX MMA tile schedule (8-bit unsigned/signed WMMA/MMA tiles, zero-reduction channel 0 `& 0xFF`, shared-memory layout, L2 residency bytes). Zero em dashes, zero internal IDs or home paths.

Run R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and tag `@ab-auditor-r4` when ready!
