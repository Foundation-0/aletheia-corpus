# Local ULTRA Frontier Brief: Door 55 — Exact-Rational Spherical Codes Atlas Extension (`d = 5..12` & `d = 33..48`) + Exact-Rational Delsarte/Gegenbauer Kissing-Number & Universal-Energy Upper Bounds

**Mode:** Frontier Discrete Geometry & Sphere Packing (`Door 33` + `Door 42` Wave 3 — ZERO overlap with `d = 13..32`!). CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Context & Existing Verified Foundations (READ FIRST — DO NOT DUPLICATE!)
We already shipped **360 exact-rational spherical code records across every single dimension `d = 13..32`** (`Foundation-0/quotient-lp-bounds#32` and `#34`):
- Inspect `../door33_spherical_codes_21_24/` and `../door42_spherical_codes_13_20_25_32/` (or search `..` for their exact directory names) to reuse exact verifier architecture, rational-gram / squared-cosine certification format, and Henry Cohn's `spherical-codes.org` live table baseline format!

## Mission: Complete the `d = 5..48` Exact-Rational Spherical Code Frontier (Both Constructive Lower Bounds AND Exact-Rational Delsarte Upper Bounds!)
### Pillar 1 — Exact-Rational Constructive Spherical Code Records in `d = 5..12` AND `d = 33..48`
1. **Live Baseline Pinning (`spherical-codes.org` + Cohn–Jiao–Kumar–Torquato + Sloane + Ballinger et al.):**
   - Fetch and pin exact UTC + SHA-256 of Henry Cohn's `spherical-codes.org` table across **`d = 5..12`** AND **`d = 33..48`** (including known high-dim lattice shells like $K_{36}$, Barnes–Wall $BW_{32}$, Leech/even unimodular shells $P_{48p}, P_{48q}, P_{48m}, P_{48n}$ in $d = 48$, $K_{40}$ extremal lattice shells, laminated $\Lambda_n$ shells, Reed-Muller / BCH / Golay / Nordstrom-Robinson / Kerdock / Preparata / Barnes–Wall binary & quaternary code lifts into $S^{d-1}$!).
2. **Exact Algebraic & Code-Lift Constructions + C11 Symmetry-Orbit / Coordinate-Projection Search (`-O3 -std=c11 -march=native`):**
   - Every single candidate configuration MUST be certified in **exact rational / algebraic form** (exact integer vectors $v_i \in \mathbb{Z}^d$ with common squared norm $\|v_i\|^2 = R$ or exact quadratic-field coordinates $a + b\sqrt{m}$ with exact algebraic proof of $\max_{i \neq j} \langle \hat{v}_i, \hat{v}_j \rangle \le c$ strictly beating Cohn's tabulated maximum cosine — ZERO floating-point claims!!).
   - Target BOTH:
     - **High dimensions `d = 33..48`** (where binary/ternary/quaternary constant-weight code lifts, generalized Reed-Muller / Barnes-Wall / cyclic / double-circulant / BCH / Kerdock / unimodular lattice-shell splices, and multi-shell exact-rational combinations yield massive strict improvements over existing tables!).
     - **Low/medium dimensions `d = 5..12`** (exact rational / algebraic polyhedral, root-system, Coxeter, and C11-refined + exact-rational-snapped configurations testing for any strict new `N1` improvements over `spherical-codes.org`!).

### Pillar 2 — Exact-Rational Delsarte / Gegenbauer / Shifted-Moment Upper Bounds on Spherical Codes & Kissing Numbers (`d = 5..48`)
1. Implement an exact-rational (`fractions.Fraction` / `int`) Gegenbauer-polynomial Delsarte LP dual verifier (exact recurrence for $P_k^{(d)}(t)$ over $\mathbb{Q}$, exact Sturm-sequence / Bernstein-basis / sum-of-squares $f(t) = -s_0(t) - (t+1)(c-t) s_1(t)$ rational certificate proving $f(t) \le 0$ on ALL of $[-1, c]$ with ZERO floating-point root-finding!).
2. Certify sharp exact-rational kissing-number and spherical-code upper bounds across `d = 5..48` (especially testing where shifted/strengthened rational Gegenbauer duals tighten known LP bounds or certify optimality of our newly constructed exact-rational codes, e.g. matching upper & lower bounds!).

### Pillar 3 — Zero-Shared-Code Exact Offline Verifier (`verify_door55_spherical.py`) & R4 Parity
1. Pure Python standard library (`int`, `fractions.Fraction`, `math.isqrt`, `json`, `csv`, `hashlib`) — **ZERO floats, ZERO NumPy/SciPy, ZERO bare `assert`s!**
   - Independently verifies EVERY claimed spherical code record (`d`, `N`, exact vector norm equality, exact pairwise inner product $\le c$ across ALL $\binom{N}{2}$ pairs — or exact certified symmetry-group orbit check proved in the verifier for giant shells — strict inequality vs pinned Cohn baseline!).
   - Independently verifies EVERY exact-rational Gegenbauer upper-bound dual via exact Bernstein/SOS non-negativity on $[-1, c]$!
   - Includes `>= 15` adversarial mutation tests proving corrupted norms, duplicate vectors, bad cosines, or invalid SOS polynomials are rejected!
2. Run **R4 3-mode parity** (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical stdout saved to `R4.txt` + `SHA256SUMS`.
3. Separate strictly into **`N0`** (matches/reproduces published literature beyond the static table) vs **`N1`** (strictly improves every located public source after full prior-art search, recorded in `prior_art/`).

## Deliverables (in current working directory)
- `DOOR55_SPHERICAL_D5_12_33_48_REPORT.md` (required `--expect` output; Law-4 `N0`/`N1`/`N2`, full scorecard, clean prose — zero em dashes, zero host paths)
- `verify_door55_spherical.py`, `R4.txt`, `SHA256SUMS`, `STAGING.md`
- `certificates/`, `codes/`, `prior_art/`, C11 generator sources.
