# Ping-Pong Critique: Cyclotomic Autocorrelation / Weighing / Ramanujan Cayley / SIC Obstruction Bridge

Adversarial audit of `META07_CYCLOTOMIC_AUTOCORR_BRIDGE_REPORT.md`, `CyclotomicAutocorrBridge.lean`, `verify_meta07_exact.py`. Internal working memo. Not for external release.

## 1. Exactness & Verification Audit

**Verdict: the four headline claims are verified at their stated scope, with no overstatement detected. Two scope caveats worth pinning in any downstream citation.**

### Claim A: 1,728 exact zero-PAF sequences of length 54 / 333 classes

- `verify_meta07_exact.py::phases` builds all `12^3 = 1728` words `u = (12*c[a] + 2*pi[a]*t + 3*words[i_a][t%6]) % 36`, runs `perfect(u, 36)` (exact reduction mod `Phi_36 = X^12 - X^6 + 1` via `character_zero`), asserts `len(rows) == 1728`, and computes orbit classes under decimation `r` (unit mod 54), conjugation `sign in {-1,1}`, rotation. Returns `classes = 333`.
- Essential-phase-order: `require(gcd(36, *dd) == 1)` on cyclic second differences `dd` forces every equivalent Butson alphabet order divisible by 36. This is a *lower bound on alphabet order*, correctly scoped.
- **Caveat A1:** the 333 are *sequence orbits* under the stated group (decimation + conjugation + rotation + global phase + modulation). The report explicitly disclaims inequivalence under arbitrary monomial operations. Do not cite as "333 inequivalent sequences" without that qualifier.
- **Caveat A2:** `perfect` checks off-peak autocorrelation vanishing by exact cyclotomic reduction, which is a complete decision procedure for zero-PAF over `Z[zeta_36]`. No gap.

### Claim B: 6 Ramanujan Cayley graphs from weighing-matrix supports

- `verify_meta07_exact.py::lifted` builds the signed-reflection lift on `(C_n rtimes C_2) x C_2` with `w` involutions `(s,1,b_s)`. Signed branch eigenvalues `±sqrt(w)` (always pass, `require(w <= 4*(w-1))`); unsigned branch tested via `tails(g, 16*(w-1)^2)` on the squared-singular-value polynomial of `C(|f|)`, with trivial-mode powers `w^{2j}` subtracted before Newton reconstruction. Returns `tails == [0,0]` for all six seeds `(13,9),(21,16),(31,16),(33,25),(73,64),(87,49)` -> orders 52..348.
- `R4.txt` confirms `cover passes 6`. The seventh row (order 366) gives `cover tails [14,14]` (14 strict violations per side), correctly reported as a *failure*, not a pass.
- **Caveat B1:** the Ramanujan equivalence `Ramanujan <=> |1_S(chi)|^2 <= 4(w-1)` is proved in the report for the *connected* lift; connectivity is checked via `layers(adj)` requiring full reachability. Sound.
- **Caveat B2:** counts include repeated/isomorphic graphs (report says so). "6 graphs" means 6 seed rows, not 6 non-isomorphic graphs.

### Claim C: restricted nonexistence of proper CW(732,169) with injective projection mod 183

- `verify_meta07_exact.py::cofactor` + `supports` + `real_signs` + `imaginary_test` implement the full four-step argument:
  - Step 2: `supports()` enumerates hole sets, asserts `candidates == equiv and len(equiv) == 40` (all unit dilates of `Z_0`).
  - Step 3: `real_signs` solves the mod-2 affine system (rank 30 on 57 bits), projects to 19 bits, enumerates `C(18,7)*2^8`, asserts `count == 507033` and exactly **2** survivors passing all 78-disagreement overlap tests.
  - Step 4: `imaginary_test` builds the 16 Gaussian candidates (rank 53 -> 4 directions -> 16 values) and asserts every one fails at some lag `t in 1..91` (`raise Invalid('Gaussian lift found')` if any passes). Returns 16 rejected.
- `R4.txt`: `lift survivors 507033 rejected Gaussian candidates 16`. Matches report.
- **Scope caveat C1 (critical, correctly stated):** the theorem is *restricted* — it assumes the 169 occupied residues project **injectively** mod 183. A proper CW(732,169) whose support collides mod 183 is NOT excluded. The report states this plainly ("A solution with collisions in the projection remains possible"). Any citation must carry the injectivity hypothesis.
- **Scope caveat C2:** the multiplier-forcing (Step 1, `D^{(13)} = [a] D`) is a *mathematical argument in the report prose*, not re-derived in the Python (the Python starts from the classified hole sets). The Lean file does not formalize Step 1 either. So Step 1 rests on the written proof, not on machine check. This is the one link in Claim C not independently replayed by code.

### Claim D: d=199 SIC quartic identities + entrywise phase-extraction obstruction

- `verify_meta07_exact.py::sic199` reconstructs the `Q(sqrt2)` algebra from `normal.json`: checks commutativity, translation covariance, associativity on triples with index 0, the identity `196^{-1} sum (-8-9 sqrt2) z_i`, the degree-44 power basis (`rank_mod(basis,1009) == 44`), the monic phase polynomial relation (cleared denominators), the index action of `g=41` (order 3 via `92^2+92+1=0 mod 199`), and the central magnitude. Then forms all 199 values of `82018*u_1`, correlates 44 integer columns via exact signed-radix cyclic convolution (a priori carry bound), and asserts all 22 coefficient pairs vanish at lags 1..99. Returns `[92, (600,2020), 44, 99]` = `[z, h, 44, 99]`.
- Phase-extraction obstruction: the report's `(r-1)((r+1)P + L)` nonvanishing argument (`(1+r)sqrt(rho) = 1+sqrt(rho) > 2`) is prose; the *quartic identities* it relies on are machine-checked, but the final inequality step is analytic, not replayed in code.
- **Caveat D1:** "198 nonzero shifts each supply a scaled unitary circulant" — the report explicitly disclaims "198 inequivalent matrices". Transport by powers of 41 is checked; inequivalence is not claimed. Correctly scoped.
- **Caveat D2:** the non-torsion / non-cyclotomic phase exclusion (`unit_check`) is exact (gcd of `P` and `X^L - 1` mod 1,000,003 is 1, plus sign-bracket unit-circle root). Sound, but excludes only *these five* polynomials' roots from cyclotomic fields, not SIC existence in any dimension.

### Cross-cutting verification integrity

- `run_r4.py` enforces 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical stdout, empty stderr, unchanged input snapshot, and matches published `R4.txt`. Confirmed live this session: RC=0, output matches `R4.txt` header lines, transcript SHA `0ec66dcf...`.
- Mutation coverage: 5,024 rejected alterations (4,009 scalar result values, 12 pinned bytes, 1,003 semantic). `R4.txt` confirms `rejected 5024`.
- Lean: `CyclotomicAutocorrBridge.lean` imports only `Init`, 23 theorems, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` (grepped this session). The formalized core (Table invert/inject/parseval/power/quartic/flat_iff, Blocks goethals_seidel/eight_square, Descent norm_div/odd_obstruction) is genuine kernel-checked algebra. **But** the finite classifications (order-732 hole/sign/lift enumeration, d=199 table, Sturm tails, 1728-word census) are *not* in Lean; they rest on the Python verifier. The report states this division of evidence honestly.
- **No overstatement found.** The report's own scope table and "Limits" paragraphs are accurate. The main risk is *downstream citation dropping the qualifiers* (C1 injectivity, A1 orbit-vs-monomial, B2 isomorphism, D1 inequivalence).

## 2. Surgical Round-2 Amplification Targets

### 2a. Weighing-support -> Ramanujan Cayley bridge -> bilayer qLDPC Tanner graphs / degree-diameter

The bridge produces *bipartite, biregular-ish* Cayley graphs from ternary perfect words. For qLDPC Tanner graphs we need a bipartite graph with controlled 4-cycle count (girth >= 6 ideally, or bounded 4-cycles) and known spectrum.

- **Concrete target:** the six lifts have orders 52, 84, 124, 132, 292, 348 with degrees 9, 16, 16, 25, 64, 49. As *Tanner graphs* (variable nodes = one bipartition half, check nodes = other), these give `n = order/2` physical qubits if used as a single CSS block, but bilayer qLDPC needs *two* commuting parity-check matrices `H_X, H_Z` with `H_X H_Z^T = 0`. The signed/unsigned branch split (`C(|f|)` vs `C(f)`) is exactly a candidate `H_X / H_Z` pair *if* the cross-orthogonality `C(|f|) C(f)^T = 0` holds off-peak, which is precisely the zero-PAF condition already verified. **Action for Astra/Opus:** test whether `H_X = C(|f|)`, `H_Z = C(f)` (or the two fibre branches `A`, `B` from the order-366 control) satisfy CSS orthogonality, then compute `[n, k, d]` via the exact rank of `H_X` over `F_2` and the minimum weight of `ker(H_X) \ im(H_Z^T)`.
- **Exact parameter target:** aim for `[[n, k >= 12, d_circ >= 10]]` in `<= 6` CNOT layers. The order-348 lift (degree 49) and order-292 lift (degree 64) are too dense for `d >= 10` at small `n`; the order-124/132 lifts (degree 16/25) are the realistic candidates. Target: `n in {62, 66}` (half-orders), `k = n - 2*rank(H)`, need `rank(H_X) = rank(H_Z) <= (n-12)/2`, and circulant distance `d_circ >= 10` meaning every nonzero codeword in the CSS kernel has cyclic weight >= 10. **Recommend Opus compute exact `F_2` ranks and minimum distances for the (31,16), (33,25) seeds first** — these are the only ones plausibly hitting `k >= 12, d >= 10`.
- **Degree-diameter/cage:** the directed support layers on `C_n` all have diameter 2 with large degree (report table). No record. The *undirected* lifts have BFS layers like `1, 64, 144, 82, 1` (order 292, degree 64, diameter 4). For a degree-diameter record at degree `d`, need `n >` current Moore bound `d^2+1` at diameter 2, or beat the known `n(d, D)` tables at diameter 3-4. The lifts are Cayley on nonabelian groups `(C_n rtimes C_2) x C_2`; **target: diameter-3 cages / degree-diameter at degree 16-25, order 124-132** — check against the Combinatorics Wiki degree-diameter table before claiming anything.

### 2b. CW(732,169) mod-183 obstruction -> infinite congruence family / Perreault Table-3 gaps (164, 172, 188)

- **Generalization axis:** the obstruction exploits `732 = 183 * 4` with `183 = 3 * 61`, weight `169 = 13^2`, and the multiplier `p = 13` with `13^2 = 169 = w`. The mechanism: (i) force multiplier via Frobenius `D^{(p)} = D^p + pT` when `p^2 = w`; (ii) project to `C_{183}`, classify hole sets by difference-uniqueness; (iii) classify real signings by mod-2 rank; (iv) obstruct the order-4 fibre lift via Gaussian parity. 
- **Infinite family candidate:** orders `n = 4 * m` where `m` is odd, weight `w = p^2` a prime square with `p` a multiplier mod `n`, and the projection `C_n -> C_m` injective on support. The hole-count argument `|S cap (S+t)| = (w - something) + |Z cap (Z+t)|` forcing all hole-overlaps equal generalizes whenever `(m - w)` and the hole count `h = m - w` satisfy the parity/divisibility constraints that forced "every value 1" here (there `h = 14`, sum `182 = 14*13`). **Action:** look for `(n, w)` with `w = p^2`, `n = 4m`, `p | (m)` structure such that the hole-overlap sum forces a constant, replaying Step 2. Candidate seeds: `w = 25 (p=5)`, `w = 49 (p=7)` at orders `4m` with `m` chosen so `m - w` holes tile by multiplier orbits.
- **Perreault Table-3 gaps (164, 172, 188):** these are *even* orders not divisible by 4 in the same way (`164 = 4*41`, `172 = 4*43`, `188 = 4*47` — all `4 * prime`). So `m in {41, 43, 47}`, all prime. The mod-`m` projection with `m` prime behaves differently from `m = 183 = 3*61` (composite): fewer multiplier orbits, different hole arithmetic. **Honest assessment:** the mod-183 obstruction does *not* directly transfer because 183 is composite with a rich multiplier structure (13 has order 3 mod 183), whereas 41, 43, 47 are prime. To kill these, need the weight `w` to be a square `p^2` with `p` a multiplier mod `4m` AND the hole set to be classifiable. Check whether Table-3 weights at 164/172/188 are prime squares; if not, the Frobenius multiplier-forcing (Step 1) fails and a different entry point is needed. **Recommend Opus pull the exact `(n, w)` pairs for 164, 172, 188 from the circulant weighing catalog and test the `w = p^2` precondition first** — it is the gate for the whole machinery.

### 2c. Entrywise phase-extraction obstruction (d=199) -> all Zauner dimensions

- The d=199 obstruction is *specific*: it uses that exactly two entries of the generating row have squared modulus `rho^3` and 197 have `rho^2`, so flattening multiplies exactly two positions by `r = 1/sqrt(rho)`, and at lag `s` there is exactly one exceptional-exceptional product (`2s != 0`). The nonvanishing `(1+r)sqrt(rho) > 2` is a numerical accident of `rho = 2 + 10 sqrt2`.
- **Generalization requires:** a Zauner-dimensional SIC whose fiducial vector has exactly two distinguished-magnitude entries (or more generally a sparse set of exceptional magnitudes) such that the flattening perturbation at some lag cannot cancel. This is a *structural* condition on the magnitude spectrum of the fiducial, not a dimension-wide theorem.
- **Honest assessment:** an "exact algebraic obstruction across all Zauner dimensions" is **not** a direct generalization. What *can* be stated as a theorem: "If a SIC fiducial in dimension `d` has a magnitude spectrum with exactly two entries of squared modulus `A` and `d-2` of squared modulus `B` with `A != B`, and `2s != 0 mod d` for the shift `s` aligning the exceptional positions, then entrywise phase extraction to a circulant complex Hadamard fails whenever `(1 + sqrt(B/A)) * sqrt(A) > 2 * sqrt(B)`" (the exact cancellation bound). **Action for Opus:** survey which known Zauner fiducials (d = 2..~50 catalog) have a two-magnitude spectrum; the obstruction theorem applies only to that subclass. Do not overclaim a dimension-universal result.
- **Stronger, correct target:** the *non-cyclotomic phase* result (`unit_check`) already excludes the five supplied phase polynomials' roots from every cyclotomic field. A clean publishable theorem: "the algebraic phases arising from these five reciprocal polynomials are non-torsion and lie in no cyclotomic field." That is exact and generalizes by supplying more reciprocal polynomials, independent of the phase-extraction obstruction.

## 3. Summary for ping-pong

- All four headline claims verify at stated scope; no overstatement in the report itself. Pin qualifiers C1 (injectivity), A1 (orbits), B2 (isomorphism), D1 (inequivalence) in any citation.
- The one machine-unreplayed link is CW(732) Step 1 (multiplier forcing) — prose only. Consider a Lean or Python replay of `D^{(13)} = [a] D` as a Round-2 hardening target.
- Best Round-2 ROI: (a) CSS orthogonality test of `C(|f|)` vs `C(f)` on the (31,16)/(33,25) seeds for a `[[62/66, k>=12, d>=10]]` qLDPC candidate; (b) pull Perreault Table-3 `(n,w)` for 164/172/188 and check the `w = p^2` gate before attempting the congruence family; (c) state the phase-extraction obstruction as a two-magnitude-spectrum theorem, not a dimension-universal one.
