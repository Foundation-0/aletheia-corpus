# Astra M4 · Wave 2D · 11 Dec 2026 · [REDACTED_SECRET:unix_home_path]/Projects/astra-m4-weightspace @ cef75d2c64a5
Theta c9470aa79ac184383f16e84f5997c61d884c8668 read only. Position-tagged 256-float tokens carry coordinates. No checkpoint test, push or paid calls.
Lean 4.36.0 pure Init · 90/90 theorems [] · 86 Prop binders, 0 unused · flock lake build + leanchecker --fresh Gauge PASS. Verbatim statements follow.
```text
theorem invariant (g : GL R k) (x : Pair R m k n) : contract (act g x) ≃ₘ contract x
theorem attention (g : GL R k) (h : GL R l) (Q K : Mat R k m) (V : Mat R m l) (O : Mat R l n) :
    tr (tr g.b ⬝ Q) ⬝ (g.f ⬝ K) ≃ₘ tr Q ⬝ K ∧
    V ⬝ h.b ⬝ (h.f ⬝ O) ≃ₘ V ⬝ O
theorem orbit_iff (t : S → S) :
    Orbit S xs ys ↔ (xs.map (canon t)).Perm (ys.map (canon t))
theorem separation {x y : Pair R m k n} (hx : Full x) (hy : Full y) :
    contract x ≃ₘ contract y ↔ Orbit x y
theorem orthogonal_separation {x y : Pair R m k n} (hx : Full x) (hy : Full y) :
    (contract x ≃ₘ contract y ∧ tr x.2 ⬝ x.2 ≃ₘ tr y.2 ⬝ y.2) ↔ OOrbit x y
theorem gl_wishart {s : Nat} [Laws R] (g : GL R k) (x : Pair R m k n)
    (root : List (List R) → Mat R n n) (a : R) (Z : Mat R s n) :
    wishart root a Z (gram (contract (act g x))) = wishart root a Z (gram (contract x))
N   model   ID acc/R2        PDO.5 acc/R2      PDO2 acc/R2
50  raw     0.484167/-0.583305  0.513333/-0.550156  0.501667/-0.663962
50  sort    0.504167/-0.453202  0.533333/-0.456352  0.480000/-0.949302
50  GQ      0.970833/0.791184  0.970833/0.791184  0.970833/0.791184
150 raw     0.502500/-0.604934  0.507500/-0.588646  0.501667/-0.776357
150 sort    0.570833/-0.404170  0.582500/-0.387634  0.510833/-0.929459
150 GQ      0.988333/0.875939  0.988333/0.875939  0.988333/0.875939
400 raw     0.534167/-0.461372  0.517500/-0.480885  0.488333/-0.813713
400 sort    0.606667/-0.203128  0.603333/-0.255587  0.518333/-1.010119
400 GQ      0.995000/0.917276  0.995000/0.917276  0.995000/0.917276
```
3 seeds × 800 trained ReLU + attention blocks, 400 test each, 9,330 params. Mean teacher-rank accuracy / output-rank R². PDO = permutation, log-scale σ, rotations.
Max |Δfunction| 1.5544e−15 or less. GQ max |Δfeature| 1.281e−9, |Δprob| 2.687e−14, flips 0/7200. Raw worst-case witness 0/2 agreement.
3× -I -B identical stdout + JSON. C11 -O3 -march=native median 1524337 nets/s. UBSan clean. 128 outputs bit-exact × 282 float / 16 Fraction-RN. Killed 8 C + 5 Lean mutants.
CPU only, CUDA hidden. Bounded max RSS KiB numerical 91916, formal 779556. Earlier leanchecker --help launched untargeted replay, stopped after 6,211,612 KiB observed, over cap.
Three power sums separate positive scalar paths through width 3. (1,5,8,12) and (2,3,10,11) match at (26,234,2366). All 128 features can match with ReLU outputs 4 vs 8.
Law 4 · Full-rank GL/O separation, positive ReLU scales, supplied root. Four unwhitened ratios win 0.999167/0.952517 at 400. GQ within-rank-4 R² −0.221930. Real transfer open.
SHA256 results/bench.json be84d8de1adc20c200a646a441945c55070c927ca8ff31adcde6cebec9764e31 · SHA256SUMS 41c17b3a6998e5e33ec33b2e4cee4f7e4db4c5e6aa5a188fcae99b8f791c0388
