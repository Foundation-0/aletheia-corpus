# Blinded Audit Verdict: Exact-Rational Thermodynamic-Limit Energy Enclosures for the Spin-1/2 Shastry–Sutherland and Triangular J1–J2 Heisenberg Models

Audit date: 2026-12-30. Candidate snapshot (read-only): `spin_liquids_blinded_r1/` (24 files under `SHA256SUMS`).
Audit artefacts (this directory): `independent_spin_liquids_recheck.py`, `check_boundaries.py`, `literature_numeric_check.py`, `candidate_hardening.patch`, `logs/`.

Conventions throughout: $\mathbf S_i=\boldsymbol\sigma_i/2$; each undirected bond counted once; energy per spin.
Shastry–Sutherland: $H=gX+D$, where $X$ is the nearest-neighbour square sum and $D$ the orthogonal-dimer sum, with dimer coupling one.
Triangular: $H=Y+qZ$, where $Y$ and $Z$ are the first- and second-shell sums, with $J_1=1$.

---

## 1. Executive verdict

> **VERDICT: `PASS_WITH_FIXES` — 4 findings (F1–F4). None affects the mathematical validity of any of the 14 certified enclosures.**
>
> **With `candidate_hardening.patch` applied: clean `PASS`.** The patch applies cleanly with `patch -p1`, and `sha256sum -c` passes 24/24 afterwards. All 14/14 certificates pass under 3x R4, with byte-identical stdout and empty stderr. All 107/107 boundary cases behave as expected, and no case fails outside the `ValueError` contract any more. The mutation suite kills 896/896. Torus, periodic-tile and window checks all pass. The independent zero-shared-code recheck passes 14/14 on both the original and the patched trees.

| ID | Class | Severity | One-line summary | Fixed by patch |
|---|---|---|---|---|
| F1 | input robustness | low (fails closed) | Very deeply nested JSON raises `RecursionError` instead of `ValueError` in `loads` (`verify_spin_liquids_lti.py` L145–147) | yes |
| F2 | documentation | cosmetic | The width column is said to be "rounded to nearest", but the width at $g=27/40$ is an exact decimal tie ($47569/2000000=0.0237845$) and no tie rule is stated | yes |
| F3 | novelty documentation | moderate (claim fragility) | The $g=0.80$ **N1** tag rests on a margin of $6.324\times10^{-5}$ over a comparator that has unrefereed inputs, but the documents disclose this fragility only for $g=0.78$ | yes (disclosure added) |
| F4 | reproducibility documentation | low | The verifier relies on Python ≥ 3.10 semantics (zero-count `Counter` equality, `zip(strict=True)`, `int.bit_count`), and this is not stated | yes |

The audit found no soundness defect in the plane identity, the PSD certification, the variational upper bounds, the schema validation or the exact arithmetic.

---

## 2. Snapshot integrity and independent recheck

### 2.1 Integrity

* `(cd spin_liquids_blinded_r1 && sha256sum -c SHA256SUMS)`: **24/24 OK, exit 0** (`logs/snapshot_integrity.txt`). Re-run at the end of this pass: still 24/24 OK, so the snapshot was not modified.
* All patch work was done on a temporary writable copy, `_tmp/patched/`. That copy was deleted once every output had been captured.

### 2.2 Independent recheck design (`independent_spin_liquids_recheck.py`, zero shared code)

The recheck uses only the standard library (`json`, `fractions.Fraction`, integer arithmetic, `math.gcd` and `math.isqrt`). It contains no floating-point operations, no bare `assert` statements (0 found by grep) and no imports from the candidate. Every `/` operand is a `Fraction`. Its parts are:

1. **Lattice reconstruction from first principles.**
   * Shastry–Sutherland: 4 sites per cell, with bonds per cell (square, dimer) $=(8,2)$ and point group $|G/T|=8$.
   * Triangular: 1 site per cell, with bonds per cell (first shell, second shell) $=(3,3)$ and $|G/T|=12$.
   * Swap operators: $P_{ij}=2\,\mathbf S_i\cdot\mathbf S_j+\tfrac12$.
2. **Plane identity.** Each patch's single-swap and disjoint double-swap terms are expanded over the full translation × point-group orbit. The recheck checks that every non-target orbit weight cancels exactly. It also checks that the target bond orbits reproduce $g\,X+D$ or $Y+q\,Z$ per cell, and that the identity coefficient equals $\mathrm{floor}/\mu$ consistent with $L$.
3. **Exact PSD.** Each patch operator is block-diagonalised in its symmetry/$S^z$ sectors, and each block is certified by exact rational $LDL^{\mathsf T}$ pivots. Semidefinite pivots are handled with zero-column checks, so an indefinite block cannot pass. Scale exponents run up to $K\le2^{62}$.
4. **Exact upper bound $U$.** The recheck uses the explicit periodic tile amplitudes with exact norm. It sums every intra-tile bond and every inter-tile bond, the latter under the product of tile states. It compares the resulting fraction to the JSON value $U$ for exact equality.
5. **Enclosure checks.** It checks $L\le U$ for every certificate, and the exact equality $L=U=-3/8$ at $g=1/2$.

### 2.3 Table of all 14 certificates

All values are per spin.
* L (dec) is the exact decimal expansion, since every denominator divides $10^7$.
* U (dec) is rounded toward $+\infty$ to 9 places.
* Width = U − L, rounded to nearest at 6 places, with the tie at 27/40 rounded half up.
* Tile = $l_x\times l_y$; the bond counts are (internal \| crossing) per family.
* Torus = the candidate `--torus-check` periodic coefficient replay on 6×6 and 8×8 tori, run in the patched tree.

| # | Lattice | Coupling | Exact L | L (dec) | Exact U | U (dec, ↑) | Width | Indep. verdict | Candidate match | Tile (int. \| cross.) | Torus 6×6/8×8 | 12×12 trial line |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | SS | g = 1/2 | −3/8 | −0.3750000 | −3/8 | −0.375000000 | 0 | PASS | yes | 2×2 ([2,2] \| [6,0]) | PASS | PASS |
| 2 | SS | g = 27/40 | −797569/2000000 | −0.3987845 | −3/8 | −0.375000000 | 0.023785 | PASS | yes | 2×2 ([2,2] \| [6,0]) | PASS | PASS |
| 3 | SS | g = 7/10 | −4117097/10000000 | −0.4117097 | −3/8 | −0.375000000 | 0.036710 | PASS | yes | 2×2 ([2,2] \| [6,0]) | PASS | PASS |
| 4 | SS | g = 3/4 | −4403443/10000000 | −0.4403443 | −22626850600870373/57372452352647392 | −0.394385278 | 0.045959 | PASS | yes | 4×4 ([24,4] \| [8,4]) | PASS | PASS |
| 5 | SS | g = 39/50 | −1145837/2500000 | −0.4583348 | −138677983731367151/337526581522514600 | −0.410865369 | 0.047469 | PASS | yes | 4×4 ([24,4] \| [8,4]) | PASS | PASS |
| 6 | SS | g = 4/5 | −2356013/5000000 | −0.4712026 | −27505595348473357/65193655480523760 | −0.421906014 | 0.049297 | PASS | yes | 4×4 ([24,4] \| [8,4]) | PASS | PASS |
| 7 | SS | g = 17/20 | −1258921/2500000 | −0.5035684 | −109056282336921341/242531161730150720 | −0.449658846 | 0.053910 | PASS | yes | 4×4 ([24,4] \| [8,4]) | PASS | PASS |
| 8 | SS | g = 1 | −3024267/5000000 | −0.6048534 | −401585779135197/752341099073912 | −0.533781524 | 0.071072 | PASS | yes | 4×4 ([24,4] \| [8,4]) | PASS | PASS |
| 9 | Tri | q = 0 | −1172459/2000000 | −0.5862295 | −11073231996762909/22980532929861824 | −0.481852706 | 0.104377 | PASS | yes | 4×4 ([33,21] \| [15,27]) | PASS | PASS |
| 10 | Tri | q = 3/50 | −2811713/5000000 | −0.5623426 | −2715525183651544847/5715716422313731200 | −0.475097955 | 0.087245 | PASS | yes | 4×4 ([33,21] \| [15,27]) | PASS | PASS |
| 11 | Tri | q = 1/10 | −5517897/10000000 | −0.5517897 | −481117658564393699/1020738212635670400 | −0.471342850 | 0.080447 | PASS | yes | 4×4 ([33,21] \| [15,27]) | PASS | PASS |
| 12 | Tri | q = 1/8 | −2737231/5000000 | −0.5474462 | −51251213969614853/109207465621097984 | −0.469301376 | 0.078145 | PASS | yes | 4×4 ([33,21] \| [15,27]) | PASS | PASS |
| 13 | Tri | q = 3/20 | −5441961/10000000 | −0.5441961 | −419754969486366971/897880873315639040 | −0.467495167 | 0.076701 | PASS | yes | 4×4 ([33,21] \| [15,27]) | PASS | PASS |
| 14 | Tri | q = 1/5 | −5435389/10000000 | −0.5435389 | −46554096669930321/100205211361943840 | −0.464587580 | 0.078951 | PASS | yes | 4×4 ([33,21] \| [15,27]) | PASS | PASS |

**Result: 14/14 independently verified, 14/14 exact matches with the candidate's L and U.** The control point is $L=U=-3/8$ exactly at $g=1/2$, which is the exact dimer-singlet energy: $-3/4$ per dimer and ½ dimer per spin.

Patch and PSD structure as recomputed independently ($\mu$ is the common denominator scale):

* **SS control ($g=1/2$):** $\mu=10^7$, 10 orbit classes, one 4-site patch (16-dimensional), full exact $LDL^{\mathsf T}$.
* **SS, other 7 points:** $\mu=10^7$, about 2788–2796 orbit classes, 10 nonzero target orbits.
  * One 14-site patch, $S^z$ sector dimension 3432. Character blocks: 460, 430, 450, 440, 398, 428, 408, 418.
  * One 12-site patch, sector dimension 924. Blocks: 252, 242, 220, 210.
* **Triangular, all 6 points:** $\mu=6\times10^7$, 663 classes. One 14-site patch, sector dimension 3432, the same 8 block sizes.
* **Candidate verifier totals:** 14 enclosures and 140 positive-semidefinite blocks.
  * SS control: 2 classes, 8 blocks, dimension 3432.
  * SS, other points: 372–373 classes, 12 blocks, dimension 4356.
  * Triangular: 72 classes, 8 blocks, dimension 3432.

  These counts use the candidate's own reduced representation, so they differ from the recheck's raw class counts.

### 2.4 Continuous coupling windows (exact `Fraction`)

The lower envelope is the chord interpolation between adjacent certified $L$ values. This is valid because $e_0$ is concave in the coupling, being an infimum of affine functions. The upper envelope is the minimum of the exact affine trial-energy lines $U(c)=\text{intercept}+\text{slope}\cdot c$ (the 12×12 tile lines in `tile_lines.txt`). The width is piecewise linear, so its maximum is attained at a knot. The recheck evaluates every sample point and every pairwise line crossing exactly.

| Window | Exact maximum width | Decimal | Attained at | Claimed | Status |
|---|---|---|---|---|---|
| SS, $19/25\le g\le 41/50$ | 347584614276476837327/6791005779221225000000 | 0.0511830833… | $g=41/50$ | $<0.0511831$ | **CONFIRMED** (both independent and candidate) |
| Tri, $3/50\le q\le 4/25$ | 1558330156672052411591/17861613819730410000000 | 0.0872446450… | $q=3/50$ | $<0.0872447$ | **CONFIRMED** (both independent and candidate) |

### 2.5 3x R4 parity

The three modes are `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, with `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""` set. The interpreter was 3.14.8.

| Run | Mode 1 stdout SHA-256 | Mode 2 | Mode 3 | stderr (all) | Exit |
|---|---|---|---|---|---|
| Independent recheck, original snapshot | `3ed23587804468d63d699efaabf5fdd0a5013e02320c7f7f436d35c6bd3e96c3` | identical | identical | empty (`e3b0c442…b855`) | 0/0/0 |
| Candidate verifier, **patched** tree | `6dc91d8eb495e4454e7f29c11ff173d746b94c761ca3f24f3cd56ec28482265f` | identical | identical | empty | 0/0/0 |
| Independent recheck, **patched** tree (`--root`, mode 1) | `3ed23587…96c3`, byte-identical to the original-tree run | — | — | empty | 0 |

* The patched-verifier digest equals the SHA-256 of the shipped `verification.txt` (`6dc91d8e…265f`). The patch therefore changes no verification output.
* The first attempt at the patched-tree recheck was interrupted when an earlier wall-clock limit ran out. It was re-run in full during this pass: exit 0, empty stderr, and byte-identical to the original-tree recheck.

---

## 3. Verifier soundness and boundary audit

### 3.1 Line-by-line soundness review (summary)

| Area | Finding |
|---|---|
| Exact arithmetic | The main path uses only `int` and `Fraction`, with no floats. `/` acts only on `Fraction` values (for example L226 `den*coupling[i]/(2*period**2)`, where `coupling[i]` is a `Fraction`). There are no bare `assert` statements; every condition goes through `require(...)`, which raises `ValueError`, so `-O` cannot remove checks (confirmed by 3x R4). There are no packed or bit-width-limited matrix fields. Indefinite inputs with integer scales up to $2^{4096}$ are rejected. |
| Bool-as-int | All integer fields use a strict type check that excludes `bool` (L29–30). Cases T1–T11 reject booleans at every position: sites, permutations, terms, coefficients, floor, amplitudes, couplings, $e_{lb}$, block size and tile dimensions. |
| JSON strictness | Duplicate keys are detected at every nesting level through `object_pairs_hook` (J1–J4). Real-number and non-finite tokens are rejected (J5.0–J5.5). So are invalid UTF-8, trailing data, a top-level array and integers past the 4300-digit limit (J6–J9). Exact field sets are enforced at every dictionary level (S1–S8). |
| Fractions | Denominators must be positive and fractions reduced (D1–D4, D8). The integer scale is pinned (D5–D7). |
| Coupling binding | The roster fixes the model and parameter for each filename independently of the file contents. Content replayed under another file's name is rejected (C1–C4). |
| Indices and geometry | Out-of-range, negative or repeated sites, overlapping double swaps, wrong matching length, zero coefficients, malformed pairs, displaced sites, relabelling and duplicate sites are all rejected (I1–I11). |
| Symmetry accounting | Unsorted or non-minimal orbit representatives, the same orbit listed twice, a missing permutation, reordered permutations and non-group sets are all rejected (G1–G6). The candidate's orbit sum rule (L218–230) forces exact cancellation of every counterterm orbit over the plane. |
| Infinite-plane identity | The SS translation lattice has period 2, so a 2×2 cell holds 4 sites and contributes 8 square and 2 dimer bonds. The triangular cell has 1 site with 3+3 bonds. The audit rederived this from scratch, and it matches the candidate's `bonds()` and the recheck's lattice line. The per-cell normalisation `den*coupling/(2*period**2)` matches. The identity constant satisfies $2\cdot\text{constant}=-\sum$ expected (L229). An independent torus replay (L233–282) on 6×6 and 8×8 tori reproduces the literal periodic Hamiltonian; perturbing one expanded term is rejected (R1). |
| PSD certification | Positive-definite blocks are certified by exact integer Cholesky (L295–326) and semidefinite blocks by exact $LDL^{\mathsf T}$ with zero-pivot column checks (L329–341). Every indefinite test is rejected: M1–M9, L1–L8 and P1–P5, including weight shifts that keep the identity intact and floor increases with recomputed digests. Block SHA-256 commitments are checked (P6–P8). |
| Variational $U$ | The tile must be a transversal of the quotient (U1, U10) with even SS periods (U2). Sublattice shifts with the old $U$ are rejected (U3), while the same tile with its true energy is accepted (U4). Wrong inter-tile (wrapped) bond energies are rejected (U5, U6), as are a zero vector (U7), a short amplitude list (U8) and a perturbed amplitude (U11). Rescaling the ray is accepted with the same $U$ (U9), as it should be. |

### 3.2 Boundary-condition test table (`check_boundaries.py`, 107 cases)

* The "candidate (original)" and "candidate (patched)" columns come from `logs/check_boundaries.stdout` and `logs/patched_check_boundaries.stdout`.
* "Independent" is the independent recheck's verdict on the same input. For P6 and G5 the recheck accepts by design: block digests and permutation order are format rules, and the operator is unchanged.
* "n/a" marks matrix-routine unit tests that apply only to the candidate.

| ID | Category | Case | Expected | Candidate (original) | Candidate (patched) | Independent | Status | Candidate lines |
|---|---|---|---|---|---|---|---|---|
| B1 | baseline | unmodified control ss_1_2 | accept | accept | accept | accept | as expected |  |
| B2 | baseline | unmodified tri_1_8 | accept | accept | accept | accept | as expected |  |
| B3 | baseline | coupling keys reordered {Jp,J} (semantics unchanged) | accept | accept | accept | accept | as expected |  |
| J1 | json | duplicate top-level key identity | reject | reject (ValueError: duplicate field) | reject (ValueError: duplicate field) | reject | as expected | L134-139 |
| J2 | json | duplicate key inside couplings | reject | reject (ValueError: duplicate field) | reject (ValueError: duplicate field) | reject | as expected | L134-139 |
| J3 | json | duplicate key inside tile | reject | reject (ValueError: duplicate field) | reject (ValueError: duplicate field) | reject | as expected | L134-139 |
| J4 | json | duplicate key inside a block record | reject | reject (ValueError: duplicate field) | reject (ValueError: duplicate field) | reject | as expected | L134-139 |
| J5.0 | json | real/nonfinite token 1.0 as identity | reject | reject (ValueError: nonintegral JSON number) | reject (ValueError: nonintegral JSON number) | reject | as expected | L142-148 |
| J5.1 | json | real/nonfinite token 1e3 as identity | reject | reject (ValueError: nonintegral JSON number) | reject (ValueError: nonintegral JSON number) | reject | as expected | L142-148 |
| J5.2 | json | real/nonfinite token -0.0 as identity | reject | reject (ValueError: nonintegral JSON number) | reject (ValueError: nonintegral JSON number) | reject | as expected | L142-148 |
| J5.3 | json | real/nonfinite token NaN as identity | reject | reject (ValueError: nonintegral JSON number) | reject (ValueError: nonintegral JSON number) | reject | as expected | L142-148 |
| J5.4 | json | real/nonfinite token Infinity as identity | reject | reject (ValueError: nonintegral JSON number) | reject (ValueError: nonintegral JSON number) | reject | as expected | L142-148 |
| J5.5 | json | real/nonfinite token -Infinity as identity | reject | reject (ValueError: nonintegral JSON number) | reject (ValueError: nonintegral JSON number) | reject | as expected | L142-148 |
| J6 | json | invalid UTF-8 byte | reject | reject (ValueError: 'utf-8' codec can't decode byte 0xff in position 1241: inval) | reject (ValueError: 'utf-8' codec can't decode byte 0xff in position 1241: inval) | reject | as expected | L146 |
| J7 | json | trailing garbage after document | reject | reject (ValueError: Extra data: line 2 column 2 (char 1243)) | reject (ValueError: Extra data: line 2 column 2 (char 1243)) | reject | as expected | L146 |
| J8 | json | top-level array | reject | reject (ValueError: fields: lattice couplings denominator identity patches e_lb) | reject (ValueError: fields: lattice couplings denominator identity patches e_lb) | reject | as expected | L152 |
| J9 | json | 5000-digit integer (int-string limit) | reject | reject (ValueError: Exceeds the limit (4300 digits) for integer string conversio) | reject (ValueError: Exceeds the limit (4300 digits) for integer string conversio) | reject | as expected | L146 |
| J10 | json | deeply nested arrays (100000 levels) in extra field | reject | crash (non-ValueError) (RecursionError) | reject (ValueError: JSON nesting too deep) | reject | as expected | L146 |
| S1 | schema | unknown top-level field | reject | reject (ValueError: fields: lattice couplings denominator identity patches e_lb) | reject (ValueError: fields: lattice couplings denominator identity patches e_lb) | reject | as expected | L439 |
| S2 | schema | missing e_ub | reject | reject (ValueError: fields: lattice couplings denominator identity patches e_lb) | reject (ValueError: fields: lattice couplings denominator identity patches e_lb) | reject | as expected | L439 |
| S3 | schema | unknown field in patch | reject | reject (ValueError: fields: sites permutations terms floor blocks) | reject (ValueError: fields: sites permutations terms floor blocks) | reject | as expected | L179 |
| S4 | schema | unknown field in tile | reject | reject (ValueError: fields: lx ly sites amplitudes) | reject (ValueError: fields: lx ly sites amplitudes) | reject | as expected | L384 |
| S5 | schema | unknown field in block record | reject | reject (ValueError: fields: size sha256) | reject (ValueError: fields: size sha256) | reject | as expected | L192 |
| S6 | schema | denominator as string | reject | reject (ValueError: integer scale) | reject (ValueError: integer scale) | reject | as expected | L447 |
| S7 | schema | lattice label tri in SS file | reject | reject (ValueError: model) | reject (ValueError: model) | reject | as expected | L440 |
| S8 | schema | extra coupling J3 | reject | reject (ValueError: fields: J Jp) | reject (ValueError: fields: J Jp) | reject | as expected | L443 |
| T1 | bool | boolean True at patches/0/sites/1/1 | reject | reject (ValueError: integer array) | reject (ValueError: integer array) | reject | as expected | L29-30 |
| T2 | bool | boolean True at patches/0/permutations/0/1 | reject | reject (ValueError: integer array) | reject (ValueError: integer array) | reject | as expected | L29-30 |
| T3 | bool | boolean True at patches/0/terms/0/1/0/0 | reject | reject (ValueError: integer array) | reject (ValueError: integer array) | reject | as expected | L29-30 |
| T4 | bool | boolean True at patches/0/terms/0/0 | reject | reject (ValueError: integer coefficient) | reject (ValueError: integer coefficient) | reject | as expected | L29-30 |
| T5 | bool | boolean False at patches/0/floor | reject | reject (ValueError: integer floor) | reject (ValueError: integer floor) | reject | as expected | L29-30 |
| T6 | bool | boolean True at tile/amplitudes/1 | reject | reject (ValueError: integer array) | reject (ValueError: integer array) | reject | as expected | L29-30 |
| T7 | bool | boolean True at couplings/Jp/0 | reject | reject (ValueError: integer array) | reject (ValueError: integer array) | reject | as expected | L29-30 |
| T8 | bool | boolean True at couplings/Jp/1 | reject | reject (ValueError: integer array) | reject (ValueError: integer array) | reject | as expected | L29-30 |
| T9 | bool | boolean True at e_lb/0 | reject | reject (ValueError: integer array) | reject (ValueError: integer array) | reject | as expected | L29-30 |
| T10 | bool | boolean True at patches/0/blocks/0/size | reject | reject (ValueError: block descriptor) | reject (ValueError: block descriptor) | reject | as expected | L29-30 |
| T11 | bool | boolean tile lx | reject | reject (ValueError: positive tile dimensions) | reject (ValueError: positive tile dimensions) | reject | as expected | L386 |
| D1 | fraction | e_lb denominator 0 | reject | reject (ValueError: denominator) | reject (ValueError: denominator) | reject | as expected | L165-170 |
| D2 | fraction | e_lb negative denominator [3,-8] | reject | reject (ValueError: denominator) | reject (ValueError: denominator) | reject | as expected | L167 |
| D3 | fraction | e_lb unreduced [-6,16] | reject | reject (ValueError: unreduced fraction) | reject (ValueError: unreduced fraction) | reject | as expected | L169 |
| D4 | fraction | coupling unreduced J=[2,4] | reject | reject (ValueError: unreduced fraction) | reject (ValueError: unreduced fraction) | reject | as expected | L169 |
| D5 | fraction | scale denominator 10^7+1 | reject | reject (ValueError: integer scale) | reject (ValueError: integer scale) | reject | as expected | L447 |
| D6 | fraction | scale denominator 0 | reject | reject (ValueError: integer scale) | reject (ValueError: integer scale) | reject | as expected | L447 |
| D7 | fraction | scale denominator -10^7 | reject | reject (ValueError: integer scale) | reject (ValueError: integer scale) | reject | as expected | L447 |
| D8 | fraction | e_ub denominator 0 | reject | reject (ValueError: denominator) | reject (ValueError: denominator) | reject | as expected | L448 |
| C1 | coupling | ss_4_5 with J shifted to 41/50 | reject | reject (ValueError: target couplings) | reject (ValueError: target couplings) | reject | as expected | L445 |
| C2 | coupling | ss_4_5 content replayed as job ss_17_20 | reject | reject (ValueError: target couplings) | reject (ValueError: target couplings) | reject | as expected | L445 |
| C3 | coupling | tri_1_8 content replayed as job tri_3_20 | reject | reject (ValueError: target couplings) | reject (ValueError: target couplings) | reject | as expected | L445 |
| C4 | coupling | control dimer coupling Jp=2 | reject | reject (ValueError: target couplings) | reject (ValueError: target couplings) | reject | as expected | L445 |
| I1 | index | term index 14 (out of range) | reject | reject (ValueError: term indices) | reject (ValueError: term indices) | reject | as expected | L206 |
| I2 | index | term index -1 | reject | reject (ValueError: term indices) | reject (ValueError: term indices) | reject | as expected | L206 |
| I3 | index | repeated site [[5,5]] | reject | reject (ValueError: term indices) | reject (ValueError: term indices) | reject | as expected | L206 |
| I4 | index | overlapping double swap [[4,5],[5,8]] | reject | reject (ValueError: term indices) | reject (ValueError: term indices) | reject | as expected | L206 |
| I5 | index | three-pair matching | reject | reject (ValueError: matching length) | reject (ValueError: matching length) | reject | as expected | L203 |
| I6 | index | empty matching | reject | reject (ValueError: matching length) | reject (ValueError: matching length) | reject | as expected | L203 |
| I7 | index | zero coefficient | reject | reject (ValueError: integer coefficient) | reject (ValueError: integer coefficient) | reject | as expected | L202 |
| I8 | index | pair given as [5,8,9] | reject | reject (ValueError: array length) | reject (ValueError: array length) | reject | as expected | L204 |
| I9 | index | site coordinate moved off support | reject | reject (ValueError: patch geometry) | reject (ValueError: patch geometry) | reject | as expected | L182 |
| I10 | index | two patch sites swapped (relabelling) | reject | reject (ValueError: patch geometry) | reject (ValueError: patch geometry) | reject | as expected | L182 |
| I11 | index | duplicate site in patch list | reject | reject (ValueError: patch geometry) | reject (ValueError: patch geometry) | reject | as expected | L182 |
| G1 | symmetry | unsorted representative [[8,5]] | reject | reject (ValueError: term representative) | reject (ValueError: term representative) | reject | as expected | L208 |
| G2 | symmetry | non-minimal image (4,8) instead of (4,5) | reject | reject (ValueError: term representative) | reject (ValueError: term representative) | reject | as expected | L208 |
| G3 | symmetry | same orbit listed twice via an image | reject | reject (ValueError: term representative) | reject (ValueError: term representative) | reject | as expected | L208 |
| G4 | symmetry | one permutation (symmetry image) missing | reject | reject (ValueError: array length) | reject (ValueError: array length) | reject | as expected | L184-185 |
| G5 | symmetry | permutations reordered | reject | reject (ValueError: spatial actions) | reject (ValueError: spatial actions) | accept (format-only rule; same operator) | as expected | L185 |
| G6 | symmetry | non-group permutation set (identity twice) | reject | reject (ValueError: spatial actions) | reject (ValueError: spatial actions) | reject | as expected | L185-189 |
| E1 | enclosure | identity off by one | reject | reject (ValueError: floor normalization) | reject (ValueError: floor normalization) | reject | as expected | L452 |
| E2 | enclosure | floor +1 without e_lb update | reject | reject (ValueError: floor normalization) | reject (ValueError: floor normalization) | reject | as expected | L452 |
| E3 | enclosure | floor +1 and identity -1 (e_lb kept) | reject | reject (ValueError: identity coefficient) | reject (ValueError: identity coefficient) | reject | as expected | L230 |
| E4 | enclosure | control e_lb=-3/8-1e-7 with matching identity | reject | reject (ValueError: enclosure) | reject (ValueError: enclosure) | reject | as expected | L230/L453 |
| E5 | enclosure | tri_1_8 e_ub below e_lb | reject | reject (ValueError: enclosure) | reject (ValueError: enclosure) | reject | as expected | L453 |
| P1 | psd | control: move 4x1 weight from triangle edges to isolated edge orbit (identity intact, indefinite) | reject | reject (ValueError: semidefinite pivot) | reject (ValueError: semidefinite pivot) | reject | as expected | L329-341 |
| P2 | psd | control: +/-1 double-swap pair from two different plane orbits (identity broken), digests recomputed | reject | reject (ValueError: plane orbit weights) | reject (ValueError: plane orbit weights) | reject | as expected | L220-230 |
| P4 | psd | tri_1_8: +/-4e6 weight shift between two NN representatives (identity intact), digests recomputed | reject | reject (ValueError: nonpositive pivot) | reject (ValueError: nonpositive pivot) | reject | as expected | L295-326 |
| P5 | psd | tri_1_8: floor +500000, e_lb and digests recomputed (indefinite) | reject | reject (ValueError: nonpositive pivot) | reject (ValueError: nonpositive pivot) | reject | as expected | L295-326 |
| P6 | psd | block digest corrupted | reject | reject (ValueError: block commitment) | reject (ValueError: block commitment) | accept (format-only rule; same operator) | as expected | L463 |
| P7 | psd | one block record missing | reject | reject (ValueError: array length) | reject (ValueError: array length) | reject | as expected | L462 strict zip |
| P8 | psd | block size wrong | reject | reject (ValueError: block commitment) | reject (ValueError: block commitment) | reject | as expected | L463 |
| M1 | matrix | cholesky 2x2/3x3 test | reject | reject (ValueError: nonpositive pivot) | reject (ValueError: nonpositive pivot) | n/a | as expected | L303-326 |
| M2 | matrix | cholesky 2x2/3x3 test | reject | reject (ValueError: nonpositive pivot) | reject (ValueError: nonpositive pivot) | n/a | as expected | L303-326 |
| M3 | matrix | cholesky 2x2/3x3 test | accept | accept | accept | n/a | as expected | L303-326 |
| M4 | matrix | cholesky 2x2/3x3 test | reject | reject (ValueError: nonpositive pivot) | reject (ValueError: nonpositive pivot) | n/a | as expected | L303-326 |
| M5 | matrix | cholesky 2x2/3x3 test | reject | reject (ValueError: nonpositive pivot) | reject (ValueError: nonpositive pivot) | n/a | as expected | L303-326 |
| M6 | matrix | cholesky 2x2/3x3 test | accept | accept | accept | n/a | as expected | L303-326 |
| M7 | matrix | cholesky 2x2/3x3 test | reject | reject (ValueError: integer symmetric block) | reject (ValueError: integer symmetric block) | n/a | as expected | L303-326 |
| M8 | matrix | cholesky [[1]] | accept | accept | accept | n/a | as expected | L303-326 |
| M9 | matrix | cholesky [[-1]] | reject | reject (ValueError: nonpositive pivot) | reject (ValueError: nonpositive pivot) | n/a | as expected | L303-326 |
| L1 | matrix | semidefinite_ldl | accept | accept | accept | n/a | as expected | L329-341 |
| L2 | matrix | semidefinite_ldl | accept | accept | accept | n/a | as expected | L329-341 |
| L3 | matrix | semidefinite_ldl | reject | reject (ValueError: semidefinite pivot) | reject (ValueError: semidefinite pivot) | n/a | as expected | L329-341 |
| L4 | matrix | semidefinite_ldl | reject | reject (ValueError: semidefinite pivot) | reject (ValueError: semidefinite pivot) | n/a | as expected | L329-341 |
| L5 | matrix | semidefinite_ldl | reject | reject (ValueError: semidefinite pivot) | reject (ValueError: semidefinite pivot) | n/a | as expected | L329-341 |
| L6 | matrix | semidefinite_ldl | accept | accept | accept | n/a | as expected | L329-341 |
| L7 | matrix | semidefinite_ldl | reject | reject (ValueError: semidefinite pivot) | reject (ValueError: semidefinite pivot) | n/a | as expected | L329-341 |
| L8 | matrix | semidefinite_ldl | reject | reject (ValueError: integer symmetric block) | reject (ValueError: integer symmetric block) | n/a | as expected | L329-341 |
| U1 | tile | tile sites not a transversal (two sites same residue) | reject | reject (ValueError: tile transversal) | reject (ValueError: tile transversal) | reject | as expected | L391 |
| U2 | tile | SS tile with odd period lx=1 | reject | reject (ValueError: tile periods) | reject (ValueError: tile periods) | reject | as expected | L389 |
| U3 | tile | SS singlet tile shifted by (1,0) (sublattice change), e_ub kept | reject | reject (ValueError: tile quotient) | reject (ValueError: tile quotient) | reject | as expected | L455 |
| U4 | tile | same shifted tile with its true energy 0 as e_ub | accept | accept | accept | accept | as expected | L383-418 |
| U5 | tile | ss_4_5 e_ub replaced by wrapped (wrong inter-tile bond) energy -7047287737024471/16298413870130940 | reject | reject (ValueError: tile quotient) | reject (ValueError: tile quotient) | reject | as expected | L404-409 |
| U6 | tile | tri_1_8 e_ub replaced by wrapped (wrong inter-tile bond) energy | reject | reject (ValueError: tile quotient) | reject (ValueError: tile quotient) | reject | as expected | L404-409 |
| U7 | tile | zero amplitude vector | reject | reject (ValueError: zero vector) | reject (ValueError: zero vector) | reject | as expected | L399 |
| U8 | tile | amplitude list too short | reject | reject (ValueError: array length) | reject (ValueError: array length) | reject | as expected | L394 |
| U9 | tile | rescaled amplitudes (same ray) -> same e_ub | accept | accept | accept | accept | as expected | L396-418 |
| U10 | tile | tri tile periods changed to 2x8 (not transversal) | reject | reject (ValueError: tile transversal) | reject (ValueError: tile transversal) | reject | as expected | L391 |
| U11 | tile | one amplitude perturbed, e_ub kept | reject | reject (ValueError: tile quotient) | reject (ValueError: tile quotient) | reject | as expected | L455 |
| R1 | torus | torus replay with one expanded term +1 | reject | reject (ValueError: periodic weights) | reject (ValueError: periodic weights) | n/a | as expected | L234-282 |

**Totals.**
* Original tree: 107/107 as expected and 0 unexpected. One case, J10, fails closed but outside the `ValueError` contract.
* Patched tree: 107/107 as expected, 0 unexpected, and no case outside the `ValueError` contract.
* Full SHA-256 digests of both boundary logs are in §6.

### 3.3 Findings in detail

**F1: `RecursionError` escapes the `ValueError` contract (low; fails closed).**
* *Location:* `verify_spin_liquids_lti.py` L145–147, `loads()`.
* *Minimal input:* a valid certificate with one extra field holding $10^5$ nested empty arrays, `[[[…]]]`.
* *Before:* the decoder raises `RecursionError`, which is not a `ValueError`. The certificate is still not accepted, so this is a robustness defect, not a soundness defect. A wrapper that catches only `ValueError` would crash instead of reporting a rejection.
* *Fix:* wrap `json.loads` in `try/except RecursionError` and re-raise as `ValueError("JSON nesting too deep")`.
* *After:* J10 is rejected with `ValueError: JSON nesting too deep`, and the "non-ValueError fail-closed cases" line reads `none`.

**F2: rounding tie in the width column is unstated (cosmetic).**
* *Location:* `CANDIDATE_REPORT.md`, Theorem 1 paragraph, and the table row for $g=27/40$.
* *Fact:* $U-L=-3/8+797569/2000000=47569/2000000=0.0237845$ exactly, an exact half-way case at 6 places. The table shows 0.023785, which is half-up, but the text says only "rounded to nearest".
* *Fix:* add "with exact ties (the width at 27/40) rounded half up".
* *Check:* `literature_numeric_check.py` §1 confirms all 14 table widths under this rule.

**F3: the fragility of the $g=0.80$ N1 tag is undisclosed (moderate; novelty claim).**
* *Location:* `CANDIDATE_REPORT.md`, SS comparison paragraph, and `PRIOR_ART_SPIN_LIQUIDS.md`, the paragraph after the SS table.
* *Fact:* at $g=4/5$, $L=-0.4712026$ beats the strongest comparison line $B_{0.657072465}(0.8)=-0.471265840$ by only $6.324\times10^{-5}$. The line is assembled from a conditional preprint dimer anchor (stated numerical assumptions) and an unrefereed repository square-lattice bound.
* *Exact break-even thresholds* (computed in `literature_numeric_check.py`): the tag reverts to **N0** if a rigorous dimer-phase anchor exceeds $0.6571664$, or if a rigorous square-lattice TL lower bound exceeds $-0.6730865$ per spin. Both are physically attainable: the numerical square-lattice energy is about $-0.66944$ and the numerical dimer transition is about $0.675$. The documents disclosed this kind of sensitivity only for $g=0.78$.
* *Fix:* add an explicit disclosure sentence to both documents.

**F4: undocumented interpreter floor (low; reproducibility).**
* *Location:* `CANDIDATE_REPORT.md`, Reproduction section. The code relies on `Counter` equality ignoring zero counts (L227, L281; Python ≥ 3.10), on `zip(..., strict=True)` (L462; ≥ 3.10) and on `int.bit_count` (L121; ≥ 3.10).
* *Consequence on older interpreters:* each of these fails closed. Before 3.10, `Counter` equality is plain `dict` equality, so cancelled zero entries would make valid certificates *fail* the orbit and torus checks. The other two raise `TypeError` or `AttributeError`. This audit did not test older interpreters; the conclusion comes from language semantics.
* *Fix:* document "Python 3.10 or later is required … older interpreters fail closed."

---

## 4. Literature and novelty-tag audit

### 4.1 Unit conventions (verified)

* SS dimer singlet: $\langle\mathbf S_1\cdot\mathbf S_2\rangle=-3/4$ per dimer and ½ dimer per spin, giving $-3/8$ per spin. This matches the exact control certificate.
* Triangular Anderson bound: triangles in both shells give $-3(1+q)/4$ per spin. Each shell has 2 triangles per site, the minimum $\sum\mathbf S\cdot\mathbf S$ per triangle is $-3/4$, and each bond lies in exactly one up-triangle.
* With $\boldsymbol\sigma\cdot\boldsymbol\sigma$ normalisation every energy would scale by 4. The ledger states this correctly and uses $\mathbf S=\boldsymbol\sigma/2$ consistently.

### 4.2 Shastry–Sutherland comparison line

$B_a(g)=-3/8-0.6735290\,\max(0,g-a)$, where $a=0.657072465$ is the strongest (conditional) anchor and $a=0.655062$ is the conservative one. The line follows from the operator decomposition $D+gX=(D+aX)+(g-a)X$, which is valid. All 16 ledger values were recomputed and match to the displayed precision.

Margin = L − strongest line. A positive margin means L is stronger.

| $g$ | L | $B_{0.657072465}$ | $B_{0.655062}$ | Margin | Claimed tag | Audit tag | Tag reverts if dimer anchor > | …or square TL bound > |
|---|---|---|---|---|---|---|---|---|
| 1/2 | −0.3750000 | −0.375 | −0.375 | 0 | N0 | **N0** ✔ (exact control) | — | — |
| 27/40 | −0.3987845 | −0.387074715 | −0.388428821 | −0.01170979 | N0 | **N0** ✔ | — | — |
| 7/10 | −0.4117097 | −0.403912940 | −0.405267046 | −0.00779676 | N0 | **N0** ✔ | — | — |
| 3/4 | −0.4403443 | −0.437589390 | −0.438943496 | −0.00275491 | N0 | **N0** ✔ | — | — |
| 39/50 | −0.4583348 | −0.457795260 | −0.459149366 | −0.00053954 | N0 | **N0** ✔ (conservative: L beats the 0.655062 line, not the conditional line) | — | — |
| 4/5 | −0.4712026 | −0.471265840 | −0.472619946 | **+0.00006324** | N1 | **N1, FRAGILE** (see F3) | 0.6571664 | −0.6730865 |
| 17/20 | −0.5035684 | −0.504942290 | −0.506296396 | +0.00137389 | N1 | **N1** ✔ | 0.6591123 | −0.6664077 (above the numerical $e_0^{\square}\approx-0.66944$, so no valid square bound alone can revert it) |
| 1 | −0.6048534 | −0.605971640 | −0.607325746 | +0.00111824 | N1 | **N1** ✔ | 0.6587327 | −0.6702681 (attainable in principle) |

The N1 meaning is "first direct exact-rational TL number at that coupling, with weaker prior implication". It does **not** claim a strict improvement over a published direct number at the same Hamiltonian, so N2 would be wrong here and is not claimed. If either comparator input turned out to be invalid, the comparison line would only weaken, and N1 would survive.

### 4.3 Triangular J1–J2 comparator

* **Su analytical seven-site curve:** two branches meeting at $x_a=(9-2\sqrt6)/57\approx0.0719477283$, where they agree to $10^{-12}$.
  * $b(1/8)=-(39+3\sqrt{141})/128=-0.582992392665$ ✔
  * $b(1/5)=-3/5$ ✔
  * The second branch has its maximum $-(51+9\sqrt5)/122\approx-0.5829886<-0.58$ ✔
* **Concave-hull interpolation:** the hull joins the posted $q=0$ anchor $A=-0.568440$ to the tangent point $t=0.145108893252$, where $b(t)-t\,b'(t)=A$. The tangent equation is bracketed by $h(0.12)>0>h(0.17)$. The construction is valid because $e_0(q)$ is concave.

| $q$ | L | Su $b(q)$ | Interpolated comparator | Margin over the strongest comparator | Claimed | Audit tag |
|---|---|---|---|---|---|---|
| 0 | −0.5862295 | −0.631966011 | −0.568440000 | −0.0177895 | N0 | **N0** ✔ |
| 3/50 | −0.5623426 | −0.594679553 | −0.574916330 | +0.0125737 | N2 | **N2 (search-relative)** |
| 1/10 | −0.5517897 | −0.584165520 | −0.579233883 | +0.0274442 | N2 | **N2 (search-relative)** |
| 1/8 | −0.5474462 | −0.582992393 | −0.581932353 | +0.0344862 | N2 | **N2 (search-relative)** |
| 3/20 | −0.5441961 | −0.584698728 | −0.584698728 | +0.0405026 | N2 | **N2 (search-relative)** |
| 1/5 | −0.5435389 | −0.600000000 | −0.600000000 | +0.0564611 | N2 | **N2 (search-relative)** |

Robustness checks, all passed in `literature_numeric_check.py` §3:
* Replace the $q=0$ anchor by roughly the true numerical $e_0(0)\approx-0.5516$. The tangent line then gives $-0.5646236$ at $q=0.06$, still below $L(0.06)=-0.5623426$. The N2 tags therefore survive *any* future improvement of the $q=0$ lower bound when it is propagated through concavity.
* The Anderson-sublattice comparator $A(1+q)$ is weaker everywhere: $-0.6025$ at $q=3/50$ and $-0.6821$ at $q=1/5$.
* Every positive-$q$ L exceeds $A$, so every chord comparator on $[0.06,0.20]$ lies strictly below every new endpoint.

**Overall check:** `RESULT ALL LITERATURE NUMBERS CONSISTENT` (exit 0; stdout SHA-256 `54493493a64cd3ceffdb6e83aae1259d94703ff05a1da480bc867ba29ef92fd0`).

### 4.4 Honest assessment of the novelty labels

No tag is downgraded on the present evidence. The tally of 5 N2, 3 N1 and 6 N0 is **sustained**, with the following qualifications, which any archival summary must carry:

1. **The N2 tags are search-relative, not method records.**
   * The triangular N2 improvements are large: 0.0126–0.0565 per spin over the strongest located comparator.
   * But that comparator is a seven-site *analytical* cluster curve, and its source is a preprint server plus a data deposit, not peer-reviewed literature. The candidate report's word "published" (line 5) should be read as "publicly posted".
   * At $q=0$, where competing numerical bounds exist, the same pipeline is **N0**. It is 0.0178 per spin weaker than the posted anchor $A=-0.568440$ and about 0.015 weaker than the best posted $q=0$ interval lower endpoint (≈ −0.5714).
   * So the N2 labels mainly reflect the *absence of competing larger-cluster numerical bounds at $q>0$*. A routine extension of existing $q=0$ cluster or dual methods to $q>0$ could plausibly exceed these endpoints. Any located TL lower bound $\ge L$ at a given $q>0$ demotes that point to N0.
2. **The audit's independent search was limited.** It ran six targeted searches on rigorous TL lower bounds for SS and for triangular J1–J2: SDP/LTI/renormalisation-hierarchy, Anderson/cluster and dimer-phase proofs, 2025–2026.
   * It found **no** published TL lower bound stronger than any candidate $L$ at the 8 tagged N1/N2 couplings.
   * The 2D SDP-hierarchy works it found treat finite square lattices only. The renormalisation-LTI method shows 1D results only.
   * It could **not** independently locate the triangular comparator record. The comparator's formula and values were verified for internal consistency, not for provenance.
   * Absence of evidence is not evidence of absence.
3. **The $g=0.80$ N1 tag is fragile** (F3). The margin is $6.3\times10^{-5}$, and it reverts to N0 under attainable improvements of either comparator input. It should not be cited as a robust advance. The $g=17/20$ and $g=1$ tags are more robust but are also revertible by a stronger rigorous dimer-phase anchor (above about 0.659).
4. **No priority is claimed for the variational $U$ endpoints or for the method**, consistent with the candidate's own statement.

---

## 5. Patch verification (`candidate_hardening.patch`)

| Step | Result |
|---|---|
| Files touched | `verify_spin_liquids_lti.py` (F1), `CANDIDATE_REPORT.md` (F2, F3, F4), `PRIOR_ART_SPIN_LIQUIDS.md` (F3), `SHA256SUMS` (3 updated digests) |
| `patch -p1 --dry-run`, then `patch -p1`, on a fresh writable copy | clean, no fuzz or offsets reported (`logs/patch_apply.txt`) |
| `sha256sum -c SHA256SUMS` after patching | **24/24 OK**, exit 0 |
| New digests | `CANDIDATE_REPORT.md` → `d6f33315…8228`; `PRIOR_ART_SPIN_LIQUIDS.md` → `a536febf…1ff5`; `verify_spin_liquids_lti.py` → `b850af69…fb5f` |
| Candidate verifier, 3x R4 (patched) | 14/14 PASS, 140 PSD blocks; stdout `6dc91d8e…265f` ×3, identical to the shipped `verification.txt`; empty stderr; exit 0 ×3 |
| `--torus-check` (patched) | 14/14 PASS on 6×6 and 8×8; stdout `fccb63b9…2c` = shipped `torus_verification.txt` |
| `check_periodic_tiles.py` (patched) | 14/14 PASS plus both windows; stdout `f234608b…099` = shipped `tile_lines.txt` |
| `mutate_spin_liquids_lti.py` (patched) | **896 killed, 0 survivors** (34 mutation classes); stdout `1e966a08…750` = shipped `mutation_audit.txt` |
| `check_boundaries.py --candidate <patched>` | 107/107 as expected; non-`ValueError` cases: **none** (J10 fixed) |
| Independent recheck `--root <patched>` | 14/14 PASS; stdout byte-identical to the original-tree run (`3ed23587…96c3`) |

Before and after the patch:

| Check | Original | Patched |
|---|---|---|
| 14 certificates (L, U) | all PASS | all PASS, identical output |
| Boundary cases | 107/107 as expected, 1 non-`ValueError` (J10, `RecursionError`) | 107/107 as expected, 0 non-`ValueError` |
| Mutation kills | 896/896 (shipped transcript) | 896/896 |
| Documentation (F2–F4) | tie rule, 0.80 fragility and Python floor missing | all three documented |

**Conclusion: the patched candidate is a clean `PASS`.**

---

## 6. Artefact digests (SHA-256)

| File | SHA-256 |
|---|---|
| `independent_spin_liquids_recheck.py` | `85cac507ea375c516309c99049ec2182d07d41d0518c0aa8d013debb00b6ad4f` |
| `check_boundaries.py` | `2b9fed8a475a2cfa815089d47bbb5297ee7ac48aff01657de83fb15870187d79` |
| `literature_numeric_check.py` | `c69b02bc40bc47c15bfb87d9f32aab0e04252c4df690b5017121580fa52751a3` |
| `candidate_hardening.patch` | `34f63a622414acf6f9110817a901f3571ecd8cbc7d93e57da4581a847a945acd` |
| `logs/recheck_mode{1,2,3}.stdout` | `3ed23587804468d63d699efaabf5fdd0a5013e02320c7f7f436d35c6bd3e96c3` |
| `logs/patched_recheck.stdout` | `3ed23587804468d63d699efaabf5fdd0a5013e02320c7f7f436d35c6bd3e96c3` |
| `logs/patched_verify_mode{1,2,3}.stdout` | `6dc91d8eb495e4454e7f29c11ff173d746b94c761ca3f24f3cd56ec28482265f` |
| `logs/patched_torus.stdout` | `fccb63b9d2a6aab070e54efa22e5c5ccd62723398615a4ecfd814968dbd70f2c` |
| `logs/patched_tiles.stdout` | `f234608bdb048036cdea0dfb055c8ee3fa70ad67f2a9557c49d41b3f4f1b9099` |
| `logs/patched_mutation.stdout` | `1e966a08970b8ae3273bc00053cf8aee61e6e8b8bcf60a24ba13bef7d406f750` |
| `logs/check_boundaries.stdout` | `b203958e28ec0bf197d3b47badd641f86b905b4d23199d741bd40f9a0d9e36fa` |
| `logs/patched_check_boundaries.stdout` | `fad1fb8491c8245f601ffc0636d6244f5488088caa48b43963feafea6866b5d6` |
| `logs/literature_numeric_check.stdout` | `54493493a64cd3ceffdb6e83aae1259d94703ff05a1da480bc867ba29ef92fd0` |
| all `logs/*.stderr` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` (empty) |

Exit codes: snapshot integrity 0; recheck modes 1–3: 0/0/0; boundaries 0; literature 0; patched verifier modes 1–3: 0/0/0; torus, mutation, tiles, patched boundaries and patched recheck: all 0 (`logs/patched_exit.txt`, which ends with `ALLDONE`).

---

## 7. Remaining scope limits and caveats for public archival

1. **What is proved.** At each of the 14 sampled couplings, $L\le e_0\le U$, where $e_0$ is the thermodynamic-limit ground-state energy per spin, taken through van Hove boxes or compatible periodic tori. Between samples, only the two stated windows are certified, by concavity chords and affine trial lines. No statement is made about phase boundaries, order parameters or gaps.
2. **Width.** The enclosures are wide: 0.024–0.104 per spin. The lower endpoints sit well below numerical estimates of $e_0$, for example about $-0.5126$ for the triangular model at $q=1/8$ and about $-0.448$ for SS at $g=0.8$. These are coarse rigorous bounds, not precision estimates.
3. **Novelty labels are search-relative** (§4.4). The N2 tags (triangular, $q>0$) compare against an unrefereed analytical seven-site curve, and the pipeline is N0 at $q=0$. The N1 tag at $g=0.80$ is fragile, with margin $6.3\times10^{-5}$. Comparator inputs (the conditional dimer anchor and the repository square-lattice bound) are not independently validated, and the audit did not re-run other authors' certificates.
4. **Trust base.** Soundness rests on two independently written exact-arithmetic verifiers that agree on all 14 (L, U) pairs. Both run on the same CPython 3.14.8 and the same machine. There is no formal proof-assistant check, and the 896 mutations and 107 boundary cases do not prove software infallibility.
5. **Interpreter.** Python ≥ 3.10 is required. Older interpreters fail closed (F4) and were not tested here.
6. **Optional discovery code** (`generate_spin_liquids.py`, which uses numerical packages) is outside the trust base and was not audited for correctness. Certificates are judged only by the exact verifiers.
7. **Format-only rules.** Block SHA-256 commitments and canonical permutation order are format conventions that the candidate enforces (P6, G5). The independent recheck deliberately ignores them because they do not change the operator. This difference is intended and does not affect soundness.
8. **Unrefereed sources.** Several comparators and cited bounds are preprint-server records, data deposits or public repository proposals, as the candidate's ledger openly states. Archival text should not call them "published" in the refereed sense.
