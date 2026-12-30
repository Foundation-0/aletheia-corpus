# Local ULTRA Frontier Brief: Door 53 — Exact-Rational Terwilliger/Johnson Shifted-Moment Duals & Constructive Symmetry Orbits for Brouwer's Constant-Weight $A(n,d,w)$, Nonlinear Binary $A(n,d)$, and Permutation Codes $M(n,d)$

**Mode:** Frontier Combinatorics, Coding Theory & Discrete Optimization. CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Mission: Attack Three Iconic Open Benchmark Tables Beyond Linear Codes (Zero Overlap with Doors 39/44/48/49!)
Our earlier waves attacked *linear* codes ($k_q(n,d)$, Doors 39/44/49) and *quantum* stabilizer codes ($d_Q(n,k)$, Door 48). Now unleash exact-rational algebraic duals + C11/exact symmetry-orbit & SAT/MaxClique/local-search constructive engines on **three distinct, world-famous NONLINEAR combinatorial tables**:

1. **Table 1 — Brouwer's Constant-Weight Binary Codes $A(n, d, w)$** (`n <= 28` and extended `n = 29..36`, $d \in \{4, 6, 8, 10, 12\}$; live/canonical reference `https://www.win.tue.nl/~aeb/codes/Andw.html` + `Andw2.html` + Polak / Schrijver / Brouwer–Etzion / Östergård literature!).
   - **Upper Bounds (Exact-Rational Proofs):**
     - Johnson-scheme Hahn-polynomial Delsarte LP + **exact integer-tightened shifted-moment cuts** + **exact split-weight / fixed-subword residue cuts** ($A(n,d,w) \le \lfloor \frac{n}{w} A(n-1,d,w-1) \rfloor$, $\lfloor \frac{n}{n-w} A(n-1,d,w) \rfloor$, Johnson-2-step / triple-intersection Terwilliger algebra PSD-to-rational-dual cuts certified in exact `fractions.Fraction` / `int` — e.g., rationalizing Cholesky/LDLT dual matrices $S = L D L^\top \succeq 0$ in exact $\mathbb{Q}$ so the verifier needs ZERO floats and ZERO SDP solver!).
   - **Lower Bounds (Explicit Exact Codeword Witnesses):**
     - High-speed C11 (`-O3 -std=c11 -march=native`) bitset cyclic / dihedral / $PSL(2,q)$ / affine / wreath-product orbit search + simulated annealing / tabu / MaxClique / exact branch-and-bound + gluing/concatenation to find **explicit binary weight-$w$ codebooks strictly exceeding Brouwer's current lower bound** (every codeword checked in exact `int`: `popcount(c) == w` and `popcount(c1 ^ c2) >= d` for ALL pairs!).

2. **Table 2 — Brouwer's Unrestricted Nonlinear Binary Codes $A(n, d)$** (`n <= 28`, $d \in \{4, 6, 8, 10, 12\}$; `https://www.win.tue.nl/~aeb/codes/binary-1.html` + Gijswijt–Mittelmann–Schrijver / Litjens–Polak–Schrijver):
   - Exact-rational split-Hamming / shortened-code / Terwilliger-triple rationalized duals AND explicit constructive nonlinear codebooks (especially $d=6, 8, 10$ in the $n = 17..28$ gap cells!).

3. **Table 3 — Permutation Arrays / Permutation Codes $M(n, d)$** (Smith–Montemanni / Chu–Colbourn–Dukes / Bereg–Levy–Sudborough tables, $n = 6..20$, Hamming distance $d$ on $S_n$):
   - **Constructive Lower Bounds:** C11 coset-union / $AGL(1,q)$ / $PGL(2,q)$ / Mathieu / subgroup-packing + greedy/tabu/MaxClique coset selection finding **explicit permutation arrays strictly beating published $M(n, d)$ records** (every pair verified exact Hamming distance $\ge d$!).
   - **Exact-Rational Upper Bounds:** Exact character-table / conjugacy-class Delsarte LP + integer/residue/singleton-shift cuts over $S_n$ (e.g. $M(n,d) \le n \cdot M(n-1,d)$ combined with exact rational character duals!).

## Strict Law-3 & Law-4 Discipline (NO HANDWAVING, ZERO TITLE-MEMORY!)
1. **Live Baseline Pinning & Prior-Art Audit:**
   - Fetch and pin exact UTC timestamp + SHA-256 of Brouwer's live tables (`Andw.html`, `Andw2.html`, `binary-1.html`) and permutation-code tables (`M(n,d)` benchmarks / open papers / arXiv / GitHub repos — full SOP-9/10/18 search!) BEFORE claiming any `N1` improvement!
   - Separate strictly into **`N0`** (matches or improves the static table via a result already in later papers/preprints/repos) vs **`N1`** (strictly improves EVERY located public source, with exact prior-art search receipts in `prior_art/`!).
2. **Zero-Shared-Code Exact Offline Verifier (`verify_door53_exact.py`) & R4 Parity:**
   - Pure Python standard library (`int`, `fractions.Fraction`, `json`, `csv`, `hashlib`) — **ZERO floats, ZERO NumPy/SciPy, ZERO bare `assert`s!**
   - Independently checks:
     (a) Every constructive lower-bound codebook: exact cardinality, exact length/weight/permutation validity, and **exhaustive pairwise Hamming distance $\ge d$** (or exact certified group-orbit reduction proved in the verifier!).
     (b) Every upper-bound dual certificate: exact $\mathbb{Q}$ feasibility, exact $L D L^\top$ diagonal positivity $D_i \ge 0$ for any rationalized PSD/Terwilliger duals, exact Hahn/Krawtchouk/character-table identities, exact integer floor/recursion derivation chain!
     (c) **Adversarial mutation suite (`>= 15` distinct corruptions rejected)** verifying the checker cannot be fooled by bad weights, duplicate words, distance $d-1$ pairs, non-PSD duals, or wrong rational signs!
   - Run **R4 3-mode parity** (`-I -B`, `-I -O -B`, `-I -B -W error`), confirm byte-identical stdout, save to `R4.txt` + `SHA256SUMS`.
3. **Clean Staging Manifest (`STAGING.md`):**
   - List exact files for a clean PR to `Foundation-0/quotient-lp-bounds` (keep total staged size `< 15 MB`, zero raw HTML/PDF dumps, only clean numerical extracts/receipts/code/certificates!).

## Deliverables (in current working directory)
- `DOOR53_NONLINEAR_CW_PERM_CODES_REPORT.md` (required `--expect` output; Law-4 `N0`/`N1`/`N2` table, exact prior-art audit, clean prose — zero em dashes, zero host paths)
- `verify_door53_exact.py`, `R4.txt`, `SHA256SUMS`, `STAGING.md`
- `certificates/`, `witnesses/`, `prior_art/`, C11 search sources (`-O3 -std=c11 -Wall -Wextra -Werror -Wpedantic`).
