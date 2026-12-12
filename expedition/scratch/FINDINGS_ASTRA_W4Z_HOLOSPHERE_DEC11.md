# Exact quaternion holonomy and spherical codes

- Local clone `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4z-holosphere`, branch `feat/exact-su2-hopf-polytope-cert`.
- Commit `90a6153268cbf50f79969ce1f3124c18577fe9a8` directly on cached main `bc7ee8a11e69d4aba21afd454cd52e0128ff35d9`.
- Manifest SHA-256 `9d6f2064ca4e4a64fede0046c977e244e01223c200134120c7fee9a79057a8d6`. All 137 entries passed `sha256sum -c SHA256SUMS`.
- CPU only, one thread, WEIGHTS=0. No network, pushes, PRs or Lean builds. The source checkout stayed unchanged.
- Polynomial interpolation certifies norm, associativity, Euler–Rodrigues composition, orthogonality, determinant +1, antipodes and right Hopf invariance. [i,j] = −1.
- The real double cover has two rational lifts per rotation in its rational image. 224 rational points × 16 phases passed 3,584 fiber checks.
- Horizontal transport gives Ω/2. The octant has phase (1+i)/√2, inherently irrational. A second right triangle gives (4+3i)/5.
- 2T closes on 24 units in 576 ordered products, with dots {±1, ±1/2, 0}. Its 24 facets and 24 Voronoi cells are octahedra.
- 2I closes on 120 units in 14,400 ordered products over ℚ(√5), with additional dots ±φ/2 and ±1/(2φ). Its 600 tetrahedral facets correspond to 600 Voronoi vertices and 120 dodecahedral cells.
- Sharp covering cos²ρ equals 1/2 and (7+3√5)/16 for these codes. Packing optima are 1/2 for 24 antipodal sites and φ/2 for arbitrary 120 sites.
- C11 signed 128-bit checks passed. Optimized and ASan/UBSan builds agree. AVX-512F matched scalar bitwise at 65,536, 131,072 and 262,144, with 0 ULP and identical indices.
- At 262,144, five-run median speedups were 2.10× Hamilton, 2.99× Hopf, 12.18× nearest 24 and 15.64× nearest 120. Full timings in `exact_holonomy/README.md`.
- Fixed two baseline failures in the binary32 range predicate and site atlas. Each isolated full suite passed 71/71, zero skips.
- Python, C11 -O3 and ASan/UBSan each killed 130/130 paired source mutants. Edit-list SHA-256 `ac4fdfe10a7d35d0b21d4f91ff00d21edeca90ce2277efa1c70ecbeb81cdd1f9`.
- Three clean staged replays matched byte for byte. Combined output SHA-256 `e5d3e64c21d4db2993d22b2b2e34a7817c25616d0d609621534a14470cdad918`.
- Final verification peak RSS 168,652 KiB per process. A preliminary sanitizer compile with debug symbols reached 270,740 KiB, exceeding 250 MiB. The final build omitted debug symbols.
- N0 for the mathematics. N1 for the local exact certificates, native cross-check and vector implementation. No unrestricted covering optimum or priority claim.
