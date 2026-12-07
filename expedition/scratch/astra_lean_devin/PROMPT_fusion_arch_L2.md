You are architecting a clean-room standalone Pure-`Init` Lean `4.36.0` formalization module `OpenMathLifts.lean` (ZERO imports, ZERO Mathlib, ZERO external packages, ZERO `Float`, ZERO `sorry`/`axiom`/`native_decide`/`unsafe`, targeting LITERAL `[]` empty axioms on every theorem — avoiding `propext`, `Quot.sound`, `Classical.choice`, `simp`, `omega`, `decide`, `funext`).

We are applying `daVinci-Prover` AST signature-locking: design the exact non-trivial universal theorem signatures FIRST, before writing proofs. All 4 theorem families below are formalized cleanly from scratch from their primary published mathematical definitions (honest Law-4 attribution, zero third-party code copied).

## Mathematical Target L2: Four Universal Clean-Room Pure-`Init` Lifts (`OpenMathLifts.lean`)

1. **Family A — Forbes–Shpilka–Tzameret–Wigderson (`arXiv:1606.05050` §7 Item 4): Non-Commutative IPS Refutation of `{XY - I, YX - 2I}` & Infinite Shift Obstruction**
   - Define an explicit `structure NCRing (R : Type)` (non-commutative unital ring with constructive laws, no Mathlib).
   - **Universal Degree-3 `ncIPS_LIN` Refutation:** `C(x, y, z, w) := x * (y * z - w * y) - z`. Prove for ALL `NCRing R` and ALL `x, y : R`:
     (i) `C x y 0 0 = 0` (membership in the linear axiom ideal);
     (ii) `C x y (x * y - 1) (y * x - (1 + 1)) = 1`;
     (iii) Corollary: in any non-trivial unital ring (`1 != 0`), there do NOT exist `x, y` with `x * y = 1` and `y * x = 1 + 1`.
   - **Generalized Discrepancy `M^2 - M` Collapse:** `D(x, y, z, w, m) := y * z * x - y * x * w - w * (m - 1)` satisfies `D x y 0 0 m = 0` and `D x y (x * y - 1) (y * x - m) m = m * m - m`.
   - **Matrix Trace Refutation (`n x n` over any commutative ring `R`, all `n >= 1`):** Define `matMul`, `matId`, `matTrace` over `Fin n -> Fin n -> R` (or `Nat -> Nat -> R` summed over `0..n-1`); prove `matTrace (matMul X Y) = matTrace (matMul Y X)` and deduce `matTrace (XY - I_n) - matTrace (YX - 2I_n) = n * 1_R`.
   - **Structural Separation (`V ~= V (+) V` Infinite Shift Obstruction):** Over integer sequences `Nat -> Int` (with pointwise equality `SeqEq`), construct explicit linear shift operators `L` (left shift) and `R` (right shift) satisfying `L (R f) = f` for all `f`, while `R (L e0) 0 = 0 != 1 = e0 0`, showing `XY = I` does NOT imply `YX = I` in general non-commutative rings!

2. **Family B — Friesen–Hamed–Lee–Theis (`arXiv:1208.2920` §5 Q2): Universal Circulant Fooling-Set Matrix of Size `n = 2m(2m+1)` and Rank `<= 4m`**
   - For EVERY `m >= 1`, set `p = 2*m`, `q = 2*m + 1`, `n = p * q = 2*m*(2*m+1)`.
   - Define `u(a) = if a == 0 then 0 else 1`, `v(b) = if b <= m then -1 else 0`, `c(j) = u(j % p) + v(j % q)`, and circulant matrix `M m k l = c ((k + n - l) % n)` (for `k, l < n`, using constructive `Int` or `ZPair` so `[]` axioms!).
   - Prove universally for ALL `m >= 1`:
     (i) Entry range: `M m k l in {-1, 0, 1}`.
     (ii) Nonzero diagonal: `M m k k = -1 != 0` for all `k < n`.
     (iii) Off-diagonal fooling property: for all `k < n, l < n, k != l`, `M m k l * M m l k = 0` (using `gcd(2m, 2m+1) = 1` constructively via `2*m + 1 - 2*m = 1`!).
     (iv) Explicit rank-`<= 4m` integer factorization: construct explicit `L : Nat -> Nat -> Int` (`n x 4m`) and `R : Nat -> Nat -> Int` (`4m x n`) using the `p` mod-`p` indicators + `q - 1` mod-`q` indicators (eliminating `e_{q-1}^{(q)} = sum_a e_a^{(p)} - sum_{b<q-1} e_b^{(q)}`) and prove `sum_{t=0}^{4m-1} L k t * R t l = M m k l` for ALL `m >= 1` and ALL `k, l < n`! Plus quadratic separation identity `4 * n = (4 * m) * (4 * m) + 2 * (4 * m)`.

3. **Family C — Zabolotskii (2020) Conjecture on OEIS `A061313` (Stern–Brocot `SL_2(Z)` & Hirzebruch Negative Continued Fraction)**
   - Define `a061313 : Nat -> Nat` (`a(1)=0`, `a(2k)=a(k)+1`, `a(2k+1)=a(k+1)+2`, structurally well-founded without axioms!), breadth-first Stern–Brocot interval matrix `sbMat : Nat -> Mat2` (`n >= 2` corresponds to node `n - 1` in binary tree on `(0, 1)`, root `n = 2` has `[(0,1), (1,1)]` mediant `1/2`, left child `2n - 1`, right child `2n`), and Hirzebruch CF `hirzCF : Nat -> List Nat` (head `1`, tail `c_1, ..., c_k` with `c_i >= 2`), plus exact evaluator `hirzEval` and sum `hirzSum`.
   - Prove universally for ALL `n >= 2`:
     (i) Unimodular determinant invariant `det(sbMat n) = 1` (`pR * qL - pL * qR = 1` — written in `Nat` as `pR * qL = pL * qR + 1`!).
     (ii) Canonicity: every tail entry of `hirzCF n` is `>= 2`.
     (iii) Exact evaluation theorem: `hirzEval (hirzCF n) = sbMediant n` (numerator and denominator match identically!).
     (iv) Exact Zabolotskii identity: `hirzSum (hirzCF n) = a061313 n + 2` for ALL `n >= 2`!
     (v) Explicit `n = 1` boundary exception: `hirzSum [1] = 1 != a061313 1 + 2 = 2`.

4. **Family D — Sloan–Szörényi–Turán (`ECCC TR05-023` / *SIDMA* 2008): Minimal-Volume Star-Tournament Biclique Partitions of `K_r`**
   - Using exact scaled `Nat` volume `scaledVol r degs = sum_{v=0}^{r-1} 2^(r - 1 - degs v)` (ZERO rationals needed!):
   - Define exact minimal scaled volume `scaledVmin (r : Nat) : Nat` (for `r = 2*k`: `(2*k - 1) * 2^(k - 1) + 1`; for `r = 2*k + 1`: `3 * k * 2^(k - 1) + 1` — verify exact `r >= 2` formula!).
   - Prove universally for ALL `N, d, q : Nat` with `d <= N, q <= N`:
     (i) Exact `Nat` discrete-convexity chord inequality: `2 * 2^(N - d) + d * 2^(N - q) >= (2 + q) * 2^(N - q)`, with equality IFF `d = q \/ d = q + 1`!
     (ii) Universal Star-Tournament Lower Bound & Iff Characterization: for ANY `r >= 2` and ANY degree list / function `inDeg : Nat -> Nat` on `{0, ..., r-2}` satisfying tournament handshaking `2 * sum_{v < r-1} inDeg v = (r - 1) * (r - 2)` and `inDeg v <= r - 2`, the star-tournament partition (degrees `d(v) = 1 + inDeg v` for `v < r - 1`, `d(u*) = r - 1`) satisfies `scaledVol >= scaledVmin r`, with equality IFF every `v < r - 1` has `inDeg v in {(r - 2)/2, (r - 1)/2}`!
     (iii) Explicit Almost-Regular Circulant Tournament Witness: construct an explicit tournament `circTourn r` on `{0, ..., r-2}` (strictly asymmetric + total on distinct pairs) whose in-degrees satisfy exact attainment `scaledVol = scaledVmin r` for ALL `r >= 2`!

## Required Deliverables in Your Response (Read-Only Architectural Blueprint)
Provide exact locked Lean `4.36.0` definitions, exact locked theorem signatures for all 4 families, double-check every formula (especially `scaledVmin r`, `sbMat` indexing for `A007305`/`A007306`, `M m = L * R` index algebra, and well-foundedness of `a061313` with `[]` axioms!), and outline the constructive `[]`-axiom proof plan.
