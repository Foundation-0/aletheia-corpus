# REPORT — Holospheric Recursion Phase 2, Dec 20 2026

**Run:** `opencode/subq-savant-1.4-free` · Phase 2 synthesis over the Dec 14–20 corpus.
**Corpus:** `HOLOSPHERIC_MATH_CORPUS_DEC20.md` (410 files, 26,239 lines, 2.76 MB) + four Dec-20 breakthroughs that landed mid-run (`openai/math` PR #10 hard peel, `math0#274`, `math0#277`, `math0#275`).
**Own oracle:** `verify_holospheric_shots.py` (V1–V6) — **374,799 exact integer/rational checks, ALL PASS**, 3-mode R4 byte-identical stdout
`SHA-256 = eaecb879fa1cf36f19dd8eae6f7549fe44974fafb3e1891269d944068976c1a8`
under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`; AST audit **0 floats, 0 `math` imports, 0 bare asserts, 0 `float()` calls**.

---

## Phase 1 — Unified Puzzle-Artwork Map

### 1.1 The artwork in one sentence

Every Dec-14–20 breakthrough is a face of **one object**: a quadratic form `q` on a finite-rank lattice `L`, split as
`q = g + Δ`, where `g` is a **Gram/geometric budget** that is `≥ 0` by an explicit sum-of-squares or Cauchy–Schwarz identity, and `Δ` is the **discriminant defect**. The squeeze `g ≤ q ≤ c` against a **combinatorial count** `c` has three distinguished loci:

* **Peak** — `g = c`: the lattice attains the count (Minkowski equality at `n = m^{R+1}`, rank exactly `4r`, rainbow-free colouring, all roots on the circle).
* **Cliff** — one step off the peak, the count drops below the geometric capacity (`n = m^{R+1}+1`).
* **Break** — the radius where `L` splits into **coprime factors** and the capacity is restored as a product (`n = m(m^2+1)`, `Z/n = Z/m × Z/(m^2+1)`).

The single master key is **discriminant/square completion**: `b^2 − 4ac ≥ 0` with equality on the rigid locus. Every item below instantiates it.

### 1.2 The five pillars mapped onto the artwork

| Corpus object | Lattice `L` | Form `q` | Geometric budget `g` | Count `c` | Peak / cliff / break |
|---|---|---|---|---|---|
| `math0#275` universal curvature–rigidity (`universal-curvature-rigidity-master-bridge`, 361 theorems, 131,436 exact checks, pure `Init`) | any `OrderedGramSpace` over an ordered domain | Gram defect `G_B(u,v)=B(u,u)B(v,v)−B(u,v)^2` | Cauchy–Schwarz, CAT(0) four-point identity, Schoenberg negative type, box-energy trace master | anisotropic equality `G_B = 0 ⇔ B(u,u)v = B(u,v)u` | equality iff anisotropic; 4 obstruction certificates (semiring trichotomy, Krein `(1,−1)`, multi-prime cross-coupling, single-place flattening) |
| `openai/math#10` (RADCOM / BSD / Sha / RH / Tate) | Mordell–Weil, Sha, flags in a CAT(0) cone | sample Gram `G` of rank `≤ d` | second moment `E Σ(λ_i−c)^2 < c^2`; square completion `h k^2 D(v)/(1+hu)` | rank `4r`, packing `2^m` multiples, Sudakov `d ≤ 2H/log N` | rank ≤ ord sandwich `2m ≤ W ≤ m + Q`; `ord ≤ rank` peak `rank = 4r` |
| `math0#277` Erdős #811, all `q ≥ 4` (143 proved results, 7 modules, Mathlib v4.36.0) | `Z/m`, `m = C(q,2)` | `1 − S` | trig-free SOS `4(1−S)|Q|^2 − G^2 = 4S(1−S)R^2 ≥ 0`; majorant `W − 2S = (2/9)(2S−1)^2(S+2)(1−S) ≥ 0` | Parseval `L^2` / DFT count | rainbow-free at equality; finite cases `q ∈ {4,5,8,9}` by kernel `decide` |
| `#270/#272/#273/#274` Davenport–Minkowski–Hessenberg | `Z^{R+1}` / `ker → C_n^R`, Hessenberg `M_m^{(R)}` | min-max norm `μ(n,R,R+1)`; `λ_∞` | Minkowski volume `μ^{R+1} ≤ n^R`; `det = (m^{R+1}+1)^R` | box count; cyclic quotient `C_{(m^{R+1}+1)^R}` | peak `m^{R+1}`; cliff `+1` (all `R≥2`); break `r=m`; `D_{m^R} = R+2` |
| Henriksson `P_t(X) = 1 − tX + tX^{24} − X^{25}` | Laurent `Z[X,X^{-1}]` | reciprocal `h(x)`, `Q_t = X^{12}h(X+1/X)` | root `x ∈ [−2,2]` (discriminant `x^2−4 ≤ 0`) | Sturm count `= deg h` | all-on-circle iff count `= deg`; boundary `t = 25/23` is where `(23t^2+25)^2 − 2300t^2 = (23t^2−25)^2` degenerates |

### 1.3 Non-obvious cross-cluster geodesics (3-body Cayley seams)

1. **Minkowski volume = square completion.** `μ(n,R,R+1)^{R+1} ≤ n^R` (V2) is the same discriminant inequality as PR #10's `‖Uv‖² ≤ D(v)`: optimise the multiplier out of a quadratic, divide by its square. The equality case `n = m^{R+1}` is the peak; the divisor ceiling `μ ≤ ⌊d/2⌋(n/d)` is the `d`-mode witness.
2. **Hessenberg determinant = local-factor product.** `det M_m^{(R)} = (m^{R+1}+1)^R` and `m^{R+1}+1 = Φ_2(m)Φ_6(m)`: an exact lattice covolume that is a **product of cyclotomic local factors**, the finite-model shape of a Weil–étale determinant. `λ_∞ = m^R` is the same minimum-norm as the Davenport peak.
3. **The `#274` break = un-normalization.** `r = m` is exactly the first radius where `n = m·Φ_4(m)` acquires the CRT split `Z/m × Z/(m^2+1)`, i.e. the first point where the ring is a **product of local factors**. PR #10's wall is that `⊗R` erases the `Z`-structure; the break shows what the erased structure *is*: a coprime product with multiplicative capacity `m·m = m²`.
4. **Henriksson boundary = Gram-defect degeneration.** The all-on-circle question is reality of the roots of `h` in `[−2,2]`; the endpoint `t = 25/23` makes the bounding quadratic a perfect square, so it is a discriminant-zero (cliff) point of the same artwork that holds the Davenport peak.
5. **Erdős #811 SOS = #275's Gram defect on the circle group.** `G_B ≥ 0` for the circulant Gram of `Z/m` is exactly `4(1−S)|Q|^2 − G^2 ≥ 0`, and Parseval is the trace-master count.

### 1.4 Caelis 3-body Cayley & interposition receipts

* `tools/caelis_interpose.py` was invoked first with `--help`; it cannot start in this environment because the `caelis` package imports `transformers`, which is not installed (`ModuleNotFoundError`). This is an environment dependency gap, not a code fault; the geometric (`geometric_exact`) path is unaffected mathematically.
* `tools/portal_ingest_interpose.py --title "Holospheric Dec-20 Braid" --text "<domain-stripped braid>" --top-k 8 --json` ran under `python3 -I -B`, RC = 0, receipt saved as `interpose_holospheric_braid.json` (`aletheia.turn0_interpose.v1`, **2/7 pillars**, 8 RAG hits, all `EXACT_OPERATOR_VERIFIED`; top hits include *Geometry of numbers certificates* and *Exact positivity certificates*).

---

## Phase 2 — Verified Exact Shots V1–V6

All six shots are in `verify_holospheric_shots.py`, exact `int`/`Fraction` only. The three R4 modes produce byte-identical stdout:
**`eaecb879fa1cf36f19dd8eae6f7549fe44974fafb3e1891269d944068976c1a8`**, `checks = 374799`.

| Shot | Exact statement | Proof sketch | Checks |
|---|---|---|---|
| **V1** Henriksson unit-circle interval | For `P_t(X) = 1 − tX + tX^{24} − X^{25}`: `Q_t = P_t/(1−X)` is reciprocal of degree 24, `Q_t = X^{12} h(X+1/X)`; at 12 rational `t ∈ [−1, 25/23]` every root of `h` is real in `[−2,2]` (Sturm count = degree on the squarefree part) and at 8 rational `t` outside some root leaves the circle. Identity: `(23t^2+25)^2 − 2300t^2 = (23t^2−25)^2`. | Reciprocal transform + exact Sturm isolation; the endpoint is the double root of the bounding quadratic (`23t^2 = 25`). This is sample-exact, not an all-`t` theorem. | 23 |
| **V2** Davenport–Minkowski dictionary | Exact rank-2 table `μ(n,2,3)` for `2 ≤ n ≤ 32` (brute force, primitive `c`): `[1,1,2,2,2,3,4,3,4,4,4,4,5,5,5,5,6,6,6,6,6,6,6,7,8,9,8,8,9,9,9]`; `μ^3 ≤ n^2` with equality exactly at `n = 8, 27`; `D_q(C_n^2) ≥ 4 ⇔ μ(n,2,3) ≥ q` on `n=3..5`; `D_9` window `{27,30,31,32}`; non-monotone island `μ(28)=μ(29)=8 < 9 = μ(27)`. | Exhaustive min-max + Minkowski determinant ceiling; exact digit-map injectivity on tiny instances. | ~100 |
| **V3** `Φ_6` cyclotomic braid | For `1 ≤ m ≤ 2000`: `m^3+1 = (m+1)Φ_6(m)`, `(2m)^3+1 = (2m+1)Φ_6(2m)`, `gcd(Φ_6(m), Φ_6(2m)) = 7` iff `m ≡ 5 (mod 7)` else `1`, via `4Φ_6(m) = (2m−3)(2m+1)+7`. | Euclidean algorithm on the identity; the common factor is exactly the fixed `7`. | ~8,000 |
| **V4** Hessenberg hidden spectrum | With `s = t − m^R`: `char(M_m^{(1)}) = s^2+1`, `char(M_m^{(2)}) = s^3+2ms−1`, `char(M_m^{(3)}) = s^4+3m^2s^2−2ms+m^4+1` for `m = 2..40`; real-root counts `0/1/0` by Sturm; `det M_m^{(R)} = (m^{R+1}+1)^R` for `R = 1..4`. | Fraction Bareiss charpoly of the Toeplitz Hessenberg matrix, shift by `m^R`, exact Sturm. | ~480 |
| **V5** `Φ_4/Φ_6 × #274 × V2` braid | For `2 ≤ m ≤ 600`: `gcd(m,Φ_4(m)) = 1`; `⌊(m^3+r)/m⌋ = m^2` and `m ∤ m^3+r` for `1 ≤ r ≤ m−1`; at `r = m`: `m^3+m = mΦ_4(m)`, `⌊·⌋ = m^2+1`, `m | n`, `lcm = n`; cyclotomic radii `m^3`, `m^3+1 = Φ_2Φ_6`, `m^3+m = Φ_1Φ_4`; `gcd(m^3+1, m^3+m) = gcd(2,m−1)`. `m=6` kill test: `217 = 7·31`, plateau `218..221`, `222 = 6·37`. Exact table: `μ(8)=μ(10)=4 > μ(9)`, `μ(27)=μ(30)=9 > μ(28)=μ(29)`. | Quotient step + Euclid + exhaustive table. The break restores the peak capacity exactly at `m = 2, 3`. | ~364,000 |
| **V6** PR #10 defect × Hessenberg | For `d = s+k`, `A = Σx_i − kc`, `λ_i = c+x_i` (s retained) and `0` (k missing), `F = (Σλ_i − dc)^2 + 2Σ(λ_i−c)^2` satisfies `(s+2)F − 2kc^2(d+2) = Σ(2x_i+A)^2 + Σ(x_i−x_j)^2 ≥ 0`, hence `F ≥ B_k = 2kc^2(d+2)/(d−k+2)`, sharp at `λ = c + kc/(s+2)`; exact for `d ≤ 16`, all `k`, four rational `c`; the sharp witness `d=4, k=1, c=1/4`, `λ = (3/10,3/10,3/10,0)` attains `F = 3/20`; Hessenberg real modes recomputed `0/1/0`. | Expand the SOS; sharpness by direct substitution. | ~1,600 |

**Verdicts:** V1 PASS (sample-exact interval), V2 PASS, V3 PASS, V4 PASS, V5 PASS, V6 PASS. No shot was falsified.

---

## Phase 3 — Brushed-Past Theorems & Unharvested Gold

1. **The `Φ_4` second Davenport peak.** `μ(m(m^2+1), 2) = m^2` exactly at `m = 2, 3` (V5), while `μ(m^3+r) < m^2` for `1 ≤ r ≤ m−1`. The plateau does not fall forever: it ends at `n = mΦ_4(m)` with the *same* capacity as the peak `m^3 = m·m^2`. Exact equation: `m^3+m = mΦ_4(m)`, `gcd(m,Φ_4(m)) = 1`. We walked past it because `#274`'s peel recorded the break only as "`r = m`", never as "capacity restored". **Lean feasibility:** Pure-`Init` (CRT + finite digit code); the general-`m` theorem is open, `m=2,3` is kernel-decidable.

2. **The Hessenberg cyclic peak family.** `D_{m^R}(C_{(m^{R+1}+1)^R}) = R+2` for all `R ≥ 1, m ≥ 2`, with `det M_m^{(R)} = (m^{R+1}+1)^R`, `λ_∞ = m^R`, zero Hajós columns. It sat in the Q1 overlap table of the `#270` report and was never turned into its own Lean PR. **Lean feasibility:** Pure-`Init`, high (bidiagonal determinant + adjugate `= (−1)^R` + cyclic quotient order).

3. **The spectral-defect SOS identity with the trace retained.** `(s+2)F − 2kc^2(d+2) = Σ(2x_i+A)^2 + Σ(x_i−x_j)^2`, sharp pointwise, equality at `λ = c + kc/(s+2)` (V6). It was one bullet ("impact 80") in the hard-peel receipt. The extra `k^2`-scaling lemma beside it is equally unharvested: the square completion is homogeneous of degree 2 in the multiple `k`, so dividing by `k^2` is exact, not asymptotic. **Lean feasibility:** Pure-`Init` (`Transfer.missing` already proves the displayed inequality); the probability statement needs the sampling constant `C`.

4. **The rationality boundary `α d δ ≤ 1`, with `Q(i)` tight.** Coverage fraction `α > 0` times lower Dirichlet density `δ` above `1/2` forces `K = Q`; `K = Q(i)` with split primes attains `α = 1, δ = 1/2`. Buried as "sparse rationality, impact 64". The un-harvested gold is the **endpoint sharpness**: no density argument can be improved past `1/2`. **Lean feasibility:** Mathlib (partial Euler products, unique factorization); the endpoint uses `L(1,χ_4) = π/4`.

5. **The `Φ_6` gcd law.** `gcd(Φ_6(m), Φ_6(2m)) = 7` iff `7 | Φ_6(m)` (i.e. `m ≡ 5 mod 7`), else `1` (V3). The two cyclotomic moduli of the 2D torus-cliff (`m^3+1`) and the 3D cube-Davenport (`(2m)^3+1`) share exactly one prime, on a density-`1/7` set. **Lean feasibility:** Pure-`Init`, trivial (Euclid on `4Φ_6(m) = (2m−3)(2m+1)+7`).

6. **The Witt threshold rise.** With the pole cap the exact binary-Witt threshold rises from `⌈4g/3⌉` to `⌈7g/5⌉` (since `7/5 < 4/3`, the cap *lowers* the threshold); elimination agrees through `g = 50`. **Lean feasibility:** Mathlib (`WittBounds.lower`, `poleWall`, `region`, `realize`).

---

## Phase 4 — False-Bedrock Autopsy (SOP-27, T1–T4)

### FB1. "Only normalized limits are computable, so the leading coefficient `c_r` is invisible." (PR #10 Engine 1)

* **T1 Prototype / capacity / bug split:** Not a bug. The `u`-determinant `det(I + diag(u)D)^r` is a polynomial with **integer** coefficients; the second moment `E Σ(λ_i − 1/4)^2 = O(1/n)` is unnormalized data. The normalization is a choice made after the exact quantities exist.
* **T2 Basis / metric / representation swap:** Swap "normalized `L`-limit" for "unnormalized `Z`-lattice covolume". `Reg` is a covolume; `c_r = L^{(r)}(1)/r! · tors^2/(Ω ∏ c_p)` is a ratio of a period and a covolume. In the swap, `⊗R` is replaced by the integral Gram matrix.
* **T3 Dual / quotient / inversion flip:** Invert the direction: instead of normalizing the `L`-side until the `Z`-structure disappears, de-normalize the period side until the `Z`-structure is the object. This is exactly what the `#274` break does: the quotient `⌊n/m⌋` and `gcd(n,m)` expose a product decomposition invisible to the volume.
* **T4 Certificate vs open boundary:** The wall is **not** bedrock: the missing bridge is one exact leading-term identity over `Q` (higher Gross–Zagier, Yun–Zhang analogue, or a Weil–étale determinant), and function-field BSD in the same repository already contains the leading term. Certificate: the rank identity is exact; boundary: `c_r` for `r ≥ 2` is open, not impossible.

### FB2. "The Davenport peak at `n = m^{R+1}` is isolated." (`#270`)

* **T1:** The V2 table itself refutes isolation: `μ(30) = 9 = μ(27)`.
* **T2:** The right invariant is not Euclidean volume but the quotient step `⌊n/m⌋` plus `gcd(n,m)`; at `r = m` both jump.
* **T3:** Invert the cliff question: instead of asking "why does `+1` drop?", ask "where does the drop stop?" Answer: `r = m`, because `Z/m(m^2+1) = Z/m × Z/(m^2+1)`.
* **T4:** False bedrock for the plateau `1 ≤ r ≤ m−1` (certified `m ≤ 5` in `#274`, `m = 2,3` by exact `μ` in V5); the all-`m` break theorem is an **open boundary** (preregistered strike, kill test `m = 6`).

### FB3. "Henriksson's on-circle locus is `[−1, 1]`." (DAZE / Selberg front)

* **T1:** Exact Sturm decisions at `t = 24/23, 25/24, 13/12, 23/22, 25/23` are all on-circle, so the proved `[−1,1]` was a proof-method artifact, not a capacity boundary.
* **T2:** The metric is the reciprocal polynomial `h` on `[−2,2]`, not the coefficient parameter `t`.
* **T3:** Use `X ↦ 1/X` reciprocity; the boundary is where the bounding quadratic degenerates (`23t^2 = 25`).
* **T4:** `[−1,1]` is false bedrock (peeled); the exact theorem on all of `[−1, 25/23]` is an open boundary. The necessary bound `t ≤ 25/23` remains a genuine certificate.

---

## Phase 5 — SOP-28 Orthogonal Aperture Strikes (outside pure number theory/combinatorics)

1. **Quantization / SiliQuant (N1).** *Bare operator:* the `#274` break is a two-stage **product quantizer**: `Z/n ≅ Z/m × Z/(m^2+1)` with capacity `m·m = m^2` (the rank-1 lift of the `C_{m^2+1}` kernel of capacity `m` times the cyclic factor `m`). *Unchanged concrete check:* at `m = 2`, capacity `4` is attained by the exact code `c = (0, ·)` on `n = 10`; at `m = 3`, capacity `9` at `n = 30` (V5). *Falsifier:* a SiliQuant product mask whose covering radius is smaller than the max of the stage radii on a concrete instance. 
2. **Silicon / HoloSphere (N1).** *Bare operator:* the same CRT is the **Good–Thomas** coprime factorization; the FWHT butterfly (Track S164) is the dyadic case. The Hessenberg lattice is the transfer matrix of the butterfly, and the cyclic peak `D_{m^R} = R+2` is the ring-counter depth with period `(m^{R+1}+1)^R`. *Unchanged check:* `R = 2, m = 3` gives quotient `C_{100}` and `D_9(C_{100}^2) = 4`; a Good–Thomas netlist for `n = 222 = 6·37` must have period `lcm = 222`. *Falsifier:* a ring-counter netlist with period `≠ (m^{R+1}+1)^R`.
3. **Physics / continuum (Krein).** *Bare operator:* the Gram defect in a Krein space. `#275`'s obstruction O2 is exactly Krein signature `(1,−1)`: Hankel symmetry survives while Cauchy–Schwarz, Schoenberg negative type and Hankel positivity break. `continuum#90` proves `midDefect σ x y z = 0` on `Z^2` (Euclidean = Krein there), so the transfer is: *the DAZE resonance count equals the Sturm count of the defect compressed to the negative spectral subspace.* *Falsifier:* a 2×2 Krein matrix with `midDefect = 0` but nonzero negative inertia.
4. **Bayt al-Ḥikma (heritage N1, per the corpus's own SOP-16 audit).** Qin Jiushao's *Dayan qiushu* is the non-coprime CRT/SNF algorithm that computes the decomposition used at the break: the modulus sequence of the digits. *Unchanged check:* for `m = 6`, `n = 222`, the coprime split is `[6, 37]`. *Falsifier:* if the Dayan algorithm's modulus sequence fails to produce `[6, 37]` on this instance.

---

## Phase 6 — Single Extreme-Frontier Recommendation

Scoring: `impact (1–10) × solvability (1–10) × kill-gate sharpness (1–5)`.

| Candidate | Impact | Solvability | Kill gate | Product |
|---|---|---|---|---|
| **A. Full BSD `c_r` for `r ≥ 2`** via unnormalized `Z`-lattice / Weil–étale determinant | 10 | 6 (the unnormalized route inherits RADCOM + function-field BSD; the normalized route is 3) | 5: exact rank-2 BSD ratio on `389a1`, Tunnell stress test `n ≤ 10^4`, second-moment window convergence | **300** |
| **B. `Sym^2 E` RH / Tate `dim = 3` Lean extension** | 8 | 7 (engineering, no mathematical obstruction per the peel) | 4: `Sym^2` Frobenius phases fail the `Q_±` sign trick, or dim-3 Tate needs an axiom outside `{propext, Classical.choice, Quot.sound}` | **224** |
| **C. `Φ_4` break / CRT product-quantizer law** (our #1 cross-corpus discovery) | 6 | 9 (Pure-`Init`, exact oracle already green) | 5: `m = 6`, `n = 222` exact `μ(222,2,3) ≥ 36` | **270** |

**Raw risk-adjusted score favours C (270) as a 2-day appetizer; the extreme frontier is A (300).** Recommendation: **Strike A, entered through C.** C is not a detour: its CRT/local-factor split is precisely the **un-normalization** that A needs (`⊗R` erases the product of local factors; `Z/n = Z/m × Z/(m^2+1)` is that product in miniature), and its kill test is executable today. A's ceiling is the leading-coefficient half of a Millennium problem, its kill gate is exact and cheap, and its missing bridge (one exact leading-term identity over `Q`) is the smallest open surface in the entire corpus.

**Kill gates.**
* **A:** for the rank-2 curve `389a1`, extract the unnormalized lattice covolume and compare with `L''(1)/2!`; if the ratio is not rational with denominator dividing the BSD denominator, or if doubling the second-moment window changes the extracted `c_2`, kill. A Tunnell hit with `R_8 = 2R_32` and 2-Selmer rank 0 refutes Weak BSD and collapses the premise.
* **B:** if the `Sym^2` Frobenius phases fail the `Q_±` structure, or the dim-3 Tate formalization needs a non-standard axiom, kill.
* **C:** if exact `μ(222,2,3) < 36`, the break-restores-capacity law is false, kill.

---

## Artifacts

| File | Content |
|---|---|
| `verify_holospheric_shots.py` | V1–V6, 374,799 exact checks, 3-mode R4 `eaecb879…c1a8` |
| `r4_parity/out_*.txt` | Three mode outputs, byte-identical |
| `interpose_holospheric_braid.json` | Turn-0 interposition receipt (2/7 pillars, 8 exact-operator hits) |
| `FRONTIER_STRIKES_DEC20.json` | Top 5 ranked strikes, kill gates, repos, Lean scope, aperture tags |
| `RECEIPT.md` | ≤32-line executive receipt |
