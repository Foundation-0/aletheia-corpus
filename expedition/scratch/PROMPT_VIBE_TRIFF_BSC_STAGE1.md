Build an independent, zero-shared-code exact-Z/Q Python verification suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding/` for two discrete coding / Fourier-moment pillars targeting `Foundation-0/gfq-codes` (NO bare `assert`s — use explicit `if not cond: failures.append(...)`; deterministic `0` RNG or seeded only; pure stdlib `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`; NO internal IDs or `[REDACTED_SECRET:unix_home_path]` paths inside generated scripts/certs).

Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding/verify_trifference_bsc_coding.py` writing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding/TRIFF_BSC_CODING_CERT.json` and checking ALL THREE exact pillars:

1. **Pillar 1 — Trifference F_2^2-Subspace Weighted 4th-Moment Fourier Bound (`1/3 <= t <= 1`):**
   - Embed ternary symbols `{0, 1, 2}` into `F_2^2 = {(0,0), (1,0), (0,1), (1,1)}` via `0 -> (0,0), 1 -> (1,0), 2 -> (0,1)` with XOR addition and character `chi_v(x) = (-1)^<v, x>` (`|v|` = number of nonzero `F_2^2` coordinates).
   - For any code `C subset {0,1,2}^n` and weights `a : C -> Z`, let `S(v) = sum_{x in C} a_x chi_v(x)`.
   - Verify the exact **quadruple-pairing kernel identity** for EVERY `(a,b,c,d) in {0,1,2}^4` (`81/81` quadruples):
     `Phi_t(a,b,c,d) = sum_{v in F_2^2} t^{|v|} (-1)^{<v, a^b^c^d>} = 1 + 3t` iff `(a,b,c,d)` splits into two equal pairs (even symbol multiplicities), and `= 1 - t` otherwise (NEVER `1 + 3t` when 3 distinct symbols appear!).
   - Verify the exact Fourier-to-physical 4th-moment identity `sum_{v in (F_2^2)^n} t^{|v|} |S(v)|^4 = sum_{x1,x2,x3,x4 in C} prod_i Phi_t(x1_i,x2_i,x3_i,x4_i)` on:
     (a) `n = 1`, `C = {0,1,2}`, `a = (1,1,1)`: verify exact polynomial `81 + 3t` and at `t = 1/3`: `82 <= 216 = 9*(2 + 2t)^1 * 9`.
     (b) Ternary tetracode `n = 4, M = 9` (`{(a, b, (a+b)%3, (a+2b)%3) : a,b in F_3}`): verify it is trifferent (for ALL `C(9,3) = 84` triples, there exists a coordinate with `{0,1,2}`), verify exact distance distribution (`A_0 = 1, A_3 = 8`, MDS `[4,2,3]_3`), verify exact weighted 4th moment at `t = 1/3` equals `8208` and satisfies `8208 <= 36864 = 9 * (2 + 2/3)^4 * 9^2` (`ratio = 8208/36864 = 57/256`), and verify across rational grid `t in {1/3, 1/2, 2/3, 3/4, 1}` that `sum t^{|v|} |S(v)|^4 <= 9 * (2 + 2t)^n * (sum a_x^2)^2` holds for uniform AND non-uniform integer weights `a` on the tetracode AND on maximal trifferent codes of lengths `n = 1, 2, 3, 4` (`M = 3, 4, 6, 9`).
     (c) **Structural sharpness / non-trifferent falsifier:** verify on full `{0,1,2}^n` (`n = 4`, NOT trifferent) that `((81 + 3t)^4) / (9 * (2 + 2t)^4 * 81^2)` EXCEEDS `1` at `t = 1/3` (`82^4 / (9 * (8/3)^4 * 6561) = 45212176 / 2985984 = 15.1415 > 1`), proving the trifference hypothesis is essential!
     (d) Verify the exact 1-coordinate rank-2 subspace contraction inequality (test directly what exact quadratic/quartic inequality on `(a_0, a_1, a_2)` underlies the factor `9 (2+2t)^n` and report exact rational margins).

2. **Pillar 2 — Exact Pythagorean-Rational BSC Pair-Energy & Bhattacharyya / ML Decoding Bounds:**
   - Parametrize exact rational BSC crossover probabilities via Pythagorean pairs `(u, v)` with `0 < u < v`: `p = u^2 / (u^2 + v^2)`, `1 - p = v^2 / (u^2 + v^2)`, so the Bhattacharyya parameter `Z = 2 * sqrt(p*(1-p)) = 2*u*v / (u^2 + v^2)` is **EXACTLY RATIONAL** in `Fraction`!
   - Use `(u, v) in {(1, 2), (1, 3), (1, 4), (2, 3), (1, 5)}` (`p in {1/5, 1/10, 1/17, 4/13, 1/26}`, `Z in {4/5, 3/5, 8/17, 12/13, 5/13}`).
   - On linear binary codes: repetition `R_3`, `R_5`, `R_7`; `[7,4,3]` Hamming; `[7,3,4]` Simplex; `[8,4,4]` Extended Hamming:
     (a) Compute EXACT maximum-likelihood block error probability `P_e^{ML}(C, p) in Fraction` by exact enumeration over all `2^n` received noise vectors `e in {0,1}^n` (breaking ties symmetrically / conservatively so `P_e^{ML}` is exact!).
     (b) Compute EXACT pairwise Bhattacharyya sum `B(C, p) = (1/|C|) * sum_{x != x' in C} Z^{d(x,x')} = sum_{w >= 1} A_w Z^w` and exact pair-energy ratio `P_e^{ML}(C, p) <= B(C, p)` (verify EVERY `(C, p)` satisfies `P_e^{ML}(C, p) <= B(C, p)` strictly, AND for odd-distance repetition codes `R_{2k+1}` compute the exact binomial-tail `P_e^{ML}` vs `Z^{2k+1}` and `Z^{2k+1} / sqrt(2k+1)`!).
     (c) Verify exact **MacWilliams dual identity** for ALL 6 binary codes AND the ternary tetracode `[4,2,3]_3`:
         For binary `[n, k]` code `C`: `W_{C^perp}(x, y) = (1 / 2^k) * W_C(x + y, x - y)`, hence the Bhattacharyya pair energy satisfies the exact dual identity:
         `1 + B(C, p) = W_C(1, Z) = (1 / 2^{n-k}) * W_{C^perp}(1 + Z, 1 - Z)`!
         For ternary tetracode `[4, 2, 3]_3` (self-dual!): `W_C(x, y) = (1 / 9) * W_C(x + 2y, x - y) = x^4 + 8 x y^3` identically for all tested `(x, y)`!

3. **Pillar 3 — Exact Cross-Pillar Bridge (Self-Dual Weight Enumerator & Subspace Pair-Energy Equivalence):**
   - For the ternary tetracode `[4, 2, 3]_3`, compute the exact closed-form rational polynomial `F_tetra(t) = sum_{v in (F_2^2)^4} t^{|v|} |S(v)|^4` in `Q[t]` (degree 4 polynomial in `t`: find its exact integer coefficients `c_0 + c_1 t + c_2 t^2 + c_3 t^3 + c_4 t^4` via exact Lagrange interpolation over 5 rational points AND verify exact agreement across 10 rational `t` values, confirming `F_tetra(1/3) = 8208`!).
   - Verify the exact closed-form formula for the binary extended Hamming `[8,4,4]_2` Bhattacharyya energy `1 + B(H_8, p) = 1 + 14 Z^4 + Z^8` and its exact self-dual invariance `(1/16) * ((1+Z)^8 + 14(1+Z)^4(1-Z)^4 + (1-Z)^8) = 1 + 14 Z^4 + Z^8` across all 5 Pythagorean rational `Z` values!

Execution & Verification gates:
- Run `verify_trifference_bsc_coding.py` under all 3 isolated Python modes:
  `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`
  Confirm `failures=0`, `all_checks_passed=true`, and identical `sha256sum` of `TRIFF_BSC_CODING_CERT.json` across all 3 runs. Remove `__pycache__`.
- Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding --safety-scan` and confirm `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`.
- Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding_receipt.txt` including: check count, failure count, exact 3x-I cert SHA-256, `F_tetra(t)` exact polynomial coefficients, key numerical findings, and `audit-check PASS`.
