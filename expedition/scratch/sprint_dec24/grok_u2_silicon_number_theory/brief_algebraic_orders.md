# Brief: U-2 Literal Number Theory in Silicon — Algebraic Orders in Tensor Cores (`u2-algebraic-orders`)

You are `u2-algebraic-orders` in `grok-u2-silicon-number-theory`. Your mission is to generalize Buckmaster–Alpöge's `residue_product.py` ($\mathbb{Z}[i]/(p) \cong \mathbb{F}_p^2$, 22 split + 18 inert primes -> 58 vs 100 channels at 180b, 1.72x) into a complete, exact, battle-tested **Algebraic-Number-Theory-in-Silicon RNS-Tensor-Core Engine** converging directly with `Moissanite-Labs/kernels` (`#123`/`#126`) and `HoloSphere`.

## READ FIRST (EXISTING WORK TO BUILD ON, NOT DUPLICATE)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/MASTER_CROSS_FAMILY_BUCKMASTER_LPI491.md` (§2.3)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_buckmaster_unlocks/UNLOCK_U2_QUATERNION_RNS_TC.md` and `quat_rns_gemm_engine.py`

## DELIVERABLES (PURE PYTHON STDLIB, ZERO BARE `assert`s, R4 3/3 BYTE-IDENTICAL, ZERO INTERNAL CODENAMES!)
Write `algebraic_orders_rns_engine.py` (save working core within 15 tool turns!) + `U2_ALGEBRAIC_ORDERS_SILICON_REPORT.md` implementing and certifying:
1. **Gaussian Integers $\mathbb{Z}[i]/(p)$:** Exact split ($p \equiv 1 \pmod 4 \to \mathbb{F}_p^2$, 2 real GEMMs) vs inert ($p \equiv 3 \pmod 4 \to 3$ Karatsuba GEMMs) channel-cost optimizer across target bit budgets `B in {64, 128, 180, 256, 384}`, reproducing exact `residue_product.py` 180b `58 vs 100 (1.724x)` and computing exact bit-cost curves for all $p \le 251$.
2. **Lipschitz $\mathcal{H}(\mathbb{Z})/(p) \cong M_2(\mathbb{F}_p)$ AND Hurwitz Maximal $D_4$ Order $\mathcal{H}_{\mathrm{Hurwitz}}/(p) \cong M_2(\mathbb{F}_p)$:**
   - For ALL 53 odd primes $p \le 251$ (and verify exact `a^2 + b^2 ≡ -1 (mod p)` + `inv2 = (p+1)/2` explicit two-sided isomorphism), implement BOTH Lipschitz and Hurwitz $D_4$ (half-integer `(a,b,c,d)/2` with uniform parity, exact `2x` packing density / $\sqrt{2}$ covering-radius gain over Lipschitz!) exact RNS-TC matrix multiplication (`% p` BEFORE `int32` packing!).
   - Compare exact arithmetic cost & dynamic range against naive `16 N^3` (exact `2.0x`), De Groote `8 N^3` (`1.0x` FLOPs, zero $4\times$ input-range blowup, single fused INT8-TC GEMM per prime!), and Cayley `SU(2)` unitary preservation!
3. **Eisenstein Integers $\mathbb{Z}[\omega]/(p)$ ($\omega^2 + \omega + 1 = 0$):**
   - Exact splitting for $p \equiv 1 \pmod 3$ ($\mathbb{F}_p^2$, 2 real GEMMs) vs inert $p \equiv 2 \pmod 3$ (3 Karatsuba GEMMs) vs ramified $p = 3$; exact optimal prime selection & speedup table at `B in {64, 128, 180, 256}` (showing exact hexagonal/triangular lattice GEMM savings!).
4. **Real Clifford Algebras $\mathrm{Cl}_{p,q}(\mathbb{Z})/(r) \cong M_{2^k}(\mathbb{F}_r)$:**
   - Explicit Wedderburn–Artin mod-$r$ matrix representations (with verified two-sided inverse!) for $\mathrm{Cl}_{2,0}(\mathbb{Z})/(r) \cong M_2(\mathbb{F}_r)$ (split-quaternions, zero $a^2+b^2=-1$ needed — works for ALL odd $r$ trivially!), $\mathrm{Cl}_{0,2}(\mathbb{Z})/(r) \cong M_2(\mathbb{F}_r)$ (quaternions), $\mathrm{Cl}_{3,0}(\mathbb{Z})/(r) \cong M_2(\mathbb{F}_r) \times M_2(\mathbb{F}_r)$ (Pauli/biquaternions for $r \equiv 1 \pmod 4$, exact 4x channel collapse!), and $\mathrm{Cl}_{0,6}(\mathbb{Z})/(r) \cong M_8(\mathbb{F}_r)$ (`Spin(6)` / 6D geometric algebra exact RNS-TC GEMM: `8^3 = 512` vs naive `64^2 = 4096` -> exact **8.0x** matmul reduction!! Verify exact $8 \times 8$ block multiplication + two-sided inverse across primes!).
5. **Cyclotomic Orders $\mathbb{Z}[\zeta_m]/(p) \cong \prod_i \mathbb{F}_{p^{f_i}}$ ($m = 5, 8, 12$):**
   - Exact CRT+NTT splitting table for primes $p \equiv 1 \pmod m$ (full diagonalization into $\varphi(m)$ independent scalar real GEMMs — exact $\varphi(m)\times$ speedup over naive $\varphi(m)^2$!) vs partial splitting $f_i = \mathrm{ord}_m(p)$.
6. **Torture Test Suite:** Include extreme-integer (`2^100`, negative, mixed Hurwitz half-integer, `Cl_{0,6}` 64-component multivector) exact-oracle cross-checks with ZERO bit error!

Post crisp handoff to `@u2-auditor-r4` and coordinate shared definitions with `@u2-lean-silicon-nt`!
