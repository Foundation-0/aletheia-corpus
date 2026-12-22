# Wave 3B independent audit receipt
Directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/`
- `./verify_6doors_why_peel.py` SHA-256 `e31d4d511cb2f74e00c4e2b528c66420bcdf06854ac1907dcb23575a319ed547`
- `./ASTRA_LPI294_6DOORS_WHY_PEEL.md` SHA-256 `818c4e814d8d91922bda44b74743a0401a3e4d3d046fbb2d5e8d38e8c4c2aebd`
- R4 passed under `-I -B`, `-I -O -B`, `-I -B -W error` with 0 bare assertions.
- Byte-identical stdout including newline SHA-256 `b1c12944e8bcf14b377a6b0e27d3c5d23f15fce084890b96ae0ba47a798d3b06`
- `--tamper-test` rejected 10/10 in all modes. Identical SHA-256 `973e6e6b63a0f45e6f65b72005122623d238c9190030545b19739dd90b508ad9`
- Holm counts were 0/1062 for tags and 7/308 stratified, with 5 affine maps verified.
- A found 514/729 irreducible, C3 18/514, S3 496/514, positive p² or p⁴ 18/514, one polynomial prime 158/514, one field prime 188/514.
- A found 0/514 repeated among irreducibles and 21/729 overall (18 double, 3 triple). Counts at Δ=49,81,169 were 8,6,4.
- B checked 18 polynomials. Conductors 7 and 9 separate. Seven-cycle exact, affine and field matches were 1,6,8 per 514. Seven double roots give 1 affine class and 4 marked ratios.
- C checked 20 rank pairs and 3,881 shifts. Ranks p and D+1 with enough rows. At p=2,D=4 the two-digit binomial rank is 4 instead of 5. Differences at p give 0 and 1 mod p.
- D checked 84 modes and 12 rotated matrices through j=8. For [1,4] both tie at 3/5, then Chebyshev 9/41, Cayley 9/25, Neumann 9 at j=2. The asymptotic power is 1/9.
- `audit_hygiene.py` returned `ok=True words=3450 bytes=23548 home=[] id=[] priv=[] dash=0`.
