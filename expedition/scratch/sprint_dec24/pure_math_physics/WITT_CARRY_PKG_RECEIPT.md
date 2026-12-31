# WITT CARRY PKG RECEIPT
Package: allprime_witt_carry_obstruction. Date: 2026-12-31.

## Theorems verified (exact integer arithmetic, stdlib only)
1. Binary 28-term Fano witness in 3x7x7 over F_2: tangent rank 146/147,
   dual pairing 9 = 1 (mod 2), carry weight 90, carry outside tangent
   span, tangent = ker(Lambda), complementary fibers (135+12=147),
   identical global union (budget 28 >= 21).
2. Odd-prime (10p+2)-term construction in 3x(2p+2)x(2p+2): tangent
   deficit exactly 1, dual pairing -1 mod p, carry outside tangent
   span, unique nonzero incident dot product = -p.
3. Length-seven vanishing: 139 support patterns all disconnected.
4. Thin-mode vanishing (dim <= 2): 2048 binary pencils lift consistently.
5. Converse refutation: both global loci full despite nonzero carry.
Primes tested: p in {2, 3, 5, 7, 11}.
Independent verification: zero shared defs, zero shared lines >=30 chars.
Sparse dict + Bareiss elimination confirms all results.
Mutation suite: 32 mutations (10 logic, 11 data, 4 boundary, 4 prose,
3 refusal). Killed 32/32 (28 semantic + 4 prose). Crash-as-kill: 0.
Survivors: 0.
SHA256SUMS.txt: ed1c6de613bfb7101a98fa5e5c0fba7b048018ea7a7bfc2dce1876e3054cbe7f
apros --dupes --strict: 0/0. PYCACHE=0 confirmed.
run_r4 --write: PASS. run_r4 --check: PASS. sha256sum -c: 7/7 OK.
Byte-identical stdout across 3 interpreter modes.
