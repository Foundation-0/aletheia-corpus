# Brocard, Fermat–Catalan and Beal in Lean 4.36.0
- Law-4 dependency `Theorems.Abc` from `lsernau/abc-lean@6b1a33c1a32933e35fb9584b09ac00f74f4eea16`. Both local modules use cached imports and `Theorems.abc_explicit`. Replay covers the two local modules only.
- Brocard gives `n ≤ D1 = 2^(2^101)`. The Lean witness `(7,71)` proves `7 ≤ D1`.
- Fermat–Catalan gives `z^r ≤ bound 41 = ⌊exp(1764 · 2^(2^581))⌋₊` with margin `1/1764`. Beal gives `z^r ≤ bound 11 = ⌊exp(144 · 2^(2^221))⌋₊` with margin `1/144`.
- Mathlib’s `fermatLastTheoremThree` excludes three cubes. Power triples include unit bases. Six-tuples require bases ≥ 2 because a unit base leaves its exponent free. Beal finiteness does not establish nonexistence.
- Both `BrocardBound` and `FermatCatalanBeal` passed `lean -o` (exit 0) and `leanchecker -v` (exit 0). Both sources have zero proof holes, custom axioms or native decisions.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` except `D1_eq` gives `[propext, Classical.choice]` and `factorial_ge_half_pow_half` and `tuple_bound` give `[propext, Quot.sound]`.
- Python 3× R4 PASS with `-I -B`, `-I -O -B`, `-I -B -W error` (all exit 0). Only (4,5), (5,11), (7,71) through n = 200. Both sharp maxima and ten coprime examples passed.
## BrocardBound
- `D1_eq : D1 = 2 ^ (2 ^ 101 : ℕ)`
- `factorial_ge_half_pow_half {n : ℕ} (hn : 2 ≤ n) : (n / 2) ^ (n / 2) ≤ n.factorial`
- `log_factorial_ge_16n {n : ℕ} (hn : 2^65 ≤ n) : 16 * (n : ℝ) ≤ log (n.factorial : ℝ)`
- `brocard_explicit_bound {n m : ℕ} (hm : n.factorial + 1 = m ^ 2) : n ≤ D1`
- `brocard_pairs_finite : {(n, m) : ℕ × ℕ | n.factorial + 1 = m ^ 2}.Finite`
## FermatCatalanBeal
- `hyperbolic_max {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (h : q*r + p*r + p*q < p*q*r) : (1/p + 1/q + 1/r : ℚ) ≤ 41/42`
- `beal_max {p q r : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hne : (p,q,r) ≠ (3,3,3)) : (1/p + 1/q + 1/r : ℚ) ≤ 11/12`
- `fermat_catalan_bound {x y z p q r : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (h : q*r + p*r + p*q < p*q*r) (hc : Nat.Coprime (x^p) (y^q)) (he : x^p + y^q = z^r) : z^r ≤ bound 41`
- `beal_bound {x y z p q r : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hc : Nat.Coprime (x^p) (y^q)) (he : x^p + y^q = z^r) : z^r ≤ bound 11`
- `fermat_catalan_triples_finite : {(a,b,c) : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ q*r + p*r + p*q < p*q*r ∧ Nat.Coprime (x^p) (y^q) ∧ a = x^p ∧ b = y^q ∧ c = z^r ∧ a + b = c}.Finite`
- `beal_triples_finite : {(a,b,c) : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ Nat.Coprime (x^p) (y^q) ∧ a = x^p ∧ b = y^q ∧ c = z^r ∧ a + b = c}.Finite`
- `tuple_bound {x y z p q r : ℕ} {N : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (he : x^p + y^q = z^r) (h : z^r ≤ N) : (x,y,z,p,q,r) ≤ (N,N,N,N,N,N)`
- `fermat_catalan_tuples_finite : {(x,y,z,p,q,r) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ | 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧ q*r + p*r + p*q < p*q*r ∧ Nat.Coprime x y ∧ x^p + y^q = z^r}.Finite`
- `beal_tuples_finite : {(x,y,z,p,q,r) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ | 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ Nat.Coprime x y ∧ x^p + y^q = z^r}.Finite`
## SHA-256
- `238bbc8fe73ef42d8373da5c083d5814143fcb909bf1fa95bf531de4ff55e65d  BrocardBound.lean`
- `e086d903bb1729e0cdce9474f6dfd811db7bafe4ed84859aa92c4837957e3328  FermatCatalanBeal.lean`
- `226709cae1699a975a35eb3ed922f7be6513d3b57b30089df9c4d01212c561c7  verify_brocard_beal_bounds.py`
