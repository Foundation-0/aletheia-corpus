namespace JacobiDoubling

/-!
Clean-room Pure-`Init` Lean 4.36.0 formalization for `EXP-P388-JACOBI-DFT-LEAN`:
1. Classical Jacobi quartic elliptic curve `E_a : Y^2 = X^4 + 2 a X^2 Z^2 + Z^4`
   in weighted projective `(X : Y : Z)` and extended `(X : Y : Z : X^2 : Z^2)` coordinates,
   canonical Billet-Joye / Bernstein-Lange doubling (`dblCanon`) and unified addition (`addCanon`),
   exact algebraic `0M+8S` squaring-only extended doubling (`dbl0M8S`),
   universal curve-closure, invariant preservation, exact `scaleJ 4` equivalence, cleared-denominator
   affine equivalence, identity / order-2 / negation / projective-homogeneity laws,
   and cleared-denominator forward and inverse maps to the Weierstrass cubic
   `W^2 = 2 (S + a) (S^2 - 1)` (full `F_p` round-trip verified in Python).
2. Weber-8 CM quadratic-form congruences (`4 n - t^2 = D v^2` with `n ≡ 1 (mod 16/64)` and
   `D ≡ 7 (mod 8)` implying `8 | v`, `16 | M_- ∨ 16 | M_+`, `64 | M_- * M_+`, mod-64 refinements,
   plus `D ≡ 3 (mod 8)` sharpness negative control) and cleared-denominator multi-base hazard bounds.
3. Universal polynomial-factorization Vieta theorem for arbitrary root lists, Newton power-sum
   identities (`p1, p2, p3`), shifted-root (`r + 1`) identities corresponding to `csc^2 = 1 + cot^2`,
   cleared-denominator combinatorial binomial Vieta/Newton identities for all odd `n = 2 m + 1`
   (the analytic trigonometric root-placement bridge for `cot^2/csc^2/csc^4` is verified numerically
   in `verify_jacobi_dft.py` §2.4), and odd Dirichlet character / generalized Bernoulli `B_{3, χ}`
   identities with exact Legendre witnesses for `p ∈ {3, 7, 11, 19, 23}`.

Zero Mathlib, zero external dependencies, zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`.
-/

/-! ### Section 1: Elementary `Int` Ring & Modular Arithmetic Helpers -/

/-- Exact integer squaring operator (`S` in `0M+8S`). -/
def sq (x : Int) : Int := x * x

/-- Exact integer cube. -/
def cube (x : Int) : Int := x * x * x

/-- Exact integer fourth power via two squarings. -/
def pow4 (x : Int) : Int := sq (sq x)

theorem sq_def (x : Int) : sq x = x * x := rfl

theorem sq_neg (x : Int) : sq (-x) = sq x := Int.neg_mul_neg x x

theorem sq_mul (x y : Int) : sq (x * y) = sq x * sq y := by
  change (x * y) * (x * y) = (x * x) * (y * y)
  ac_rfl

theorem sq_add (x y : Int) : sq (x + y) = sq x + 2 * x * y + sq y := by
  change (x + y) * (x + y) = x * x + 2 * x * y + y * y
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : 2 * x * y = x * y + y * x := by
    have hxy : y * x = x * y := Int.mul_comm y x
    rw [hxy]
    change (1 + 1) * x * y = x * y + x * y
    rw [Int.add_mul, Int.one_mul, Int.add_mul]
  rw [h2]; ac_rfl

theorem sq_sub (x y : Int) : sq (x - y) = sq x - 2 * x * y + sq y := by
  have h1 : x - y = x + -y := Int.sub_eq_add_neg
  rw [h1, sq_add, sq_neg, Int.mul_neg]
  have h2 : sq x + -(2 * x * y) = sq x - 2 * x * y := Int.sub_eq_add_neg.symm
  rw [h2]

theorem sq_add_sub_sq_sub (u v : Int) : sq (u + v) - sq (u - v) = 4 * u * v := by
  rw [sq_add, sq_sub]
  have h4 : 4 * u * v = 2 * u * v + 2 * u * v := by
    change (2 + 2) * u * v = 2 * u * v + 2 * u * v
    rw [Int.add_mul, Int.add_mul]
  omega

theorem diff_sq_eq_four_mul (x y : Int) : sq (x + y) - sq (y - x) = 4 * x * y := by
  have h : sq (y - x) = sq (x - y) := by
    have hneg : y - x = -(x - y) := by omega
    rw [hneg, sq_neg]
  rw [h, sq_add_sub_sq_sub]

theorem pow4_mul (x y : Int) : pow4 (x * y) = pow4 x * pow4 y := by
  change sq (sq (x * y)) = sq (sq x) * sq (sq y)
  rw [sq_mul, sq_mul]

theorem pow4_neg (x : Int) : pow4 (-x) = pow4 x := by
  change sq (sq (-x)) = sq (sq x)
  rw [sq_neg]

theorem sq_two_mul (x : Int) : sq (2 * x) = 4 * sq x := by
  rw [sq_mul]; rfl

theorem sq_four_mul (x : Int) : sq (4 * x) = 16 * sq x := by
  rw [sq_mul]; rfl

theorem sq_emod (x m : Int) : sq x % m = ((x % m) * (x % m)) % m :=
  Int.mul_emod x x m

private theorem sq_emod_2 (x : Int) : sq x % 2 = x % 2 := by
  rw [sq_emod]
  have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hr with h | h <;> rw [h] <;> omega

private theorem sq_emod_8 (x : Int) :
    sq x % 8 = 0 ∨ sq x % 8 = 1 ∨ sq x % 8 = 4 := by
  rw [sq_emod]
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
            x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;> rw [h] <;> omega

private theorem sq_emod_8_eq_0 (x : Int) (h : sq x % 8 = 0) : x % 4 = 0 := by
  rw [sq_emod] at h
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
            x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hr with hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h <;> omega

private theorem sq_emod_8_eq_1 (x : Int) (h : sq x % 8 = 1) : x % 2 = 1 := by
  rw [sq_emod] at h
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
            x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hr with hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h <;> omega

private theorem sq_emod_16_eq_1 (x : Int) (h : sq x % 16 = 1) :
    x % 8 = 1 ∨ x % 8 = 7 := by
  rw [sq_emod] at h
  have hr : x % 16 = 0 ∨ x % 16 = 1 ∨ x % 16 = 2 ∨ x % 16 = 3 ∨
            x % 16 = 4 ∨ x % 16 = 5 ∨ x % 16 = 6 ∨ x % 16 = 7 ∨
            x % 16 = 8 ∨ x % 16 = 9 ∨ x % 16 = 10 ∨ x % 16 = 11 ∨
            x % 16 = 12 ∨ x % 16 = 13 ∨ x % 16 = 14 ∨ x % 16 = 15 := by omega
  rcases hr with hx | hx | hx | hx | hx | hx | hx | hx |
                 hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h <;> omega

private theorem sq_emod_64_eq_1 (x : Int) (h : sq x % 64 = 1) :
    x % 32 = 1 ∨ x % 32 = 31 := by
  have h16 : sq x % 16 = 1 := by omega
  have h8 : x % 8 = 1 ∨ x % 8 = 7 := sq_emod_16_eq_1 x h16
  rw [sq_emod] at h
  rcases h8 with h1 | h7
  · have hr : x % 64 = 1 ∨ x % 64 = 9 ∨ x % 64 = 17 ∨ x % 64 = 25 ∨
              x % 64 = 33 ∨ x % 64 = 41 ∨ x % 64 = 49 ∨ x % 64 = 57 := by omega
    rcases hr with hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h <;> omega
  · have hr : x % 64 = 7 ∨ x % 64 = 15 ∨ x % 64 = 23 ∨ x % 64 = 31 ∨
              x % 64 = 39 ∨ x % 64 = 47 ∨ x % 64 = 55 ∨ x % 64 = 63 := by omega
    rcases hr with hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h <;> omega

private theorem sq_emod_64_eq_17 (x : Int) (h : sq x % 64 = 17) :
    x % 16 = 7 ∨ x % 16 = 9 := by
  have h16 : sq x % 16 = 1 := by omega
  have h8 : x % 8 = 1 ∨ x % 8 = 7 := sq_emod_16_eq_1 x h16
  rw [sq_emod] at h
  rcases h8 with h1 | h7
  · have hr : x % 64 = 1 ∨ x % 64 = 9 ∨ x % 64 = 17 ∨ x % 64 = 25 ∨
              x % 64 = 33 ∨ x % 64 = 41 ∨ x % 64 = 49 ∨ x % 64 = 57 := by omega
    rcases hr with hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h <;> omega
  · have hr : x % 64 = 7 ∨ x % 64 = 15 ∨ x % 64 = 23 ∨ x % 64 = 31 ∨
              x % 64 = 39 ∨ x % 64 = 47 ∨ x % 64 = 55 ∨ x % 64 = 63 := by omega
    rcases hr with hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at h <;> omega

private theorem cube_sub_self_mod_6 (a : Int) : (cube a - a) % 6 = 0 := by
  change (a * a * a - a) % 6 = 0
  rw [Int.sub_emod, Int.mul_emod (a * a) a 6, Int.mul_emod a a 6]
  have hr : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h <;> rw [h] <;> omega

private theorem sq_mod_6_coprime (p : Int) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    sq p % 6 = 1 := by
  rw [sq_emod]
  have hr : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hr with h | h <;> rw [h] <;> omega

/-! ### Section 2: Jacobi Quartic Curve `E_a`, Canonical Group Law, and `0M+8S` Doubling -/

/-- Weighted projective point `(X : Y : Z)` of weight `(1, 2, 1)` on a Jacobi quartic. -/
structure JPoint where
  X : Int
  Y : Int
  Z : Int
  deriving Repr, DecidableEq

/-- Extended projective point `(X : Y : Z : XX : ZZ)` with auxiliary squares `XX = X^2, ZZ = Z^2`. -/
structure ExtJPoint where
  X  : Int
  Y  : Int
  Z  : Int
  XX : Int
  ZZ : Int
  deriving Repr, DecidableEq

/-- Forgetful projection from extended to standard weighted projective coordinates. -/
def ExtJPoint.toJPoint (P : ExtJPoint) : JPoint := ⟨P.X, P.Y, P.Z⟩

/-- Lift a projective point `(X, Y, Z)` to extended coordinates `(X, Y, Z, X^2, Z^2)`. -/
def JPoint.toExt (P : JPoint) : ExtJPoint := ⟨P.X, P.Y, P.Z, sq P.X, sq P.Z⟩

/-- Jacobi quartic curve equation `E_a : Y^2 = X^4 + 2 a X^2 Z^2 + Z^4`. -/
def onCurve (a : Int) (P : JPoint) : Prop :=
  sq P.Y = pow4 P.X + 2 * a * sq P.X * sq P.Z + pow4 P.Z

/-- Extended coordinate validity: curve membership plus `XX = X^2` and `ZZ = Z^2`. -/
def extValid (a : Int) (P : ExtJPoint) : Prop :=
  onCurve a P.toJPoint ∧ P.XX = sq P.X ∧ P.ZZ = sq P.Z

/-- Weight-`(1, 2, 1)` projective equivalence relation (cleared of denominators). -/
def projEq (P Q : JPoint) : Prop :=
  P.X * Q.Z = Q.X * P.Z ∧ P.Y * sq Q.Z = Q.Y * sq P.Z

/-- Weight-`(1, 2, 1)` projective scaling by `k`. -/
def scaleJ (k : Int) (P : JPoint) : JPoint :=
  ⟨k * P.X, sq k * P.Y, k * P.Z⟩

/-- Weight-`(1, 2, 1, 2, 2)` extended projective scaling by `k`. -/
def scaleExt (k : Int) (P : ExtJPoint) : ExtJPoint :=
  ⟨k * P.X, sq k * P.Y, k * P.Z, sq k * P.XX, sq k * P.ZZ⟩

/-- Jacobi quartic group negation `-(X : Y : Z) = (-X : Y : Z)`. -/
def negJ (P : JPoint) : JPoint := ⟨-P.X, P.Y, P.Z⟩

/-- Extended Jacobi quartic group negation. -/
def negExt (P : ExtJPoint) : ExtJPoint := ⟨-P.X, P.Y, P.Z, P.XX, P.ZZ⟩

/-- Neutral element `O = (0 : 1 : 1)` on `E_a`. -/
def idJ : JPoint := ⟨0, 1, 1⟩
def idExt : ExtJPoint := ⟨0, 1, 1, 0, 1⟩

/-- Canonical rational 2-torsion point `T_2 = (0 : -1 : 1)` on `E_a`. -/
def ord2J : JPoint := ⟨0, -1, 1⟩
def ord2Ext : ExtJPoint := ⟨0, -1, 1, 0, 1⟩

/-- Canonical weighted projective Jacobi quartic doubling formula (homogenization of
    `x' = 2 x y / (1 - x^4)`, `y' = (2 y^2 (1 + x^4) - (1 - x^4)^2) / (1 - x^4)^2`). -/
def dblCanon (P : JPoint) : JPoint :=
  ⟨2 * P.X * P.Y * P.Z,
   2 * sq P.Y * (pow4 P.X + pow4 P.Z) - sq (pow4 P.Z - pow4 P.X),
   pow4 P.Z - pow4 P.X⟩

/-- Canonical unified Billet-Joye Jacobi quartic addition formula on `E_a`. -/
def addCanon (a : Int) (P Q : JPoint) : JPoint :=
  ⟨P.X * P.Z * Q.Y + P.Y * (Q.X * Q.Z),
   (sq P.Z * sq Q.Z + sq P.X * sq Q.X) * (P.Y * Q.Y + 2 * a * (P.X * P.Z) * (Q.X * Q.Z))
     + 2 * (P.X * P.Z) * (Q.X * Q.Z) * (sq P.X * sq Q.Z + sq P.Z * sq Q.X),
   sq P.Z * sq Q.Z - sq P.X * sq Q.X⟩

/-- Exact `0M+8S` squaring-only extended Jacobi quartic doubling (`0` non-squaring variable
    multiplications, exactly `8` squarings `sq`, plus `3` curve-constant multiplications by
    `a` and `8*(1 - a^2)`). Works unconditionally for all `a, X, Y, Z : Int` (including `a = 0`),
    with zero divisions and exact projective scale factor `λ = 4` relative to `dblCanon`. -/
def dbl0M8S (a : Int) (P : ExtJPoint) : ExtJPoint :=
  let U   := sq P.XX                                -- S1: X^4
  let V   := sq P.ZZ                                -- S2: Z^4
  let B   := sq (P.X + P.Z)                         -- S3: (X + Z)^2
  let E   := B - P.XX - P.ZZ                        -- 2 X Z
  let E2  := sq E                                   -- S4: 4 X^2 Z^2
  let W2  := 2 * (U + V) + a * E2                   -- 2 Y^2 (via curve eq)
  let F   := sq (E + P.Y)                           -- S5: (2 X Z + Y)^2
  let X3  := 2 * F - 2 * E2 - W2                    -- 8 X Y Z = 4 * X_canon
  let Z3  := 4 * (V - U)                            -- 4 (Z^4 - X^4) = 4 * Z_canon
  let XX3 := sq X3                                  -- S6: X3^2
  let ZZ3 := sq Z3                                  -- S7: Z3^2
  let E4  := sq E2                                  -- S8: 16 X^4 Z^4
  let Y3  := ZZ3 + a * XX3 + 8 * (1 - sq a) * E4    -- 16 * Y_canon
  ⟨X3, Y3, Z3, XX3, ZZ3⟩

theorem onCurve_idJ (a : Int) : onCurve a idJ := by
  change (1 : Int) * 1 = 0 + 2 * a * 0 * 1 + 1
  rw [Int.mul_zero, Int.zero_mul]; rfl

theorem extValid_idExt (a : Int) : extValid a idExt :=
  ⟨onCurve_idJ a, rfl, rfl⟩

theorem onCurve_ord2J (a : Int) : onCurve a ord2J := by
  change (-1 : Int) * (-1) = 0 + 2 * a * 0 * 1 + 1
  rw [Int.mul_zero, Int.zero_mul]; rfl

theorem extValid_ord2Ext (a : Int) : extValid a ord2Ext :=
  ⟨onCurve_ord2J a, rfl, rfl⟩

theorem onCurve_negJ (a : Int) (P : JPoint) (h : onCurve a P) : onCurve a (negJ P) := by
  change sq P.Y = pow4 (-P.X) + 2 * a * sq (-P.X) * sq P.Z + pow4 P.Z
  rw [pow4_neg, sq_neg]
  exact h

theorem extValid_negExt (a : Int) (P : ExtJPoint) (h : extValid a P) : extValid a (negExt P) :=
  ⟨onCurve_negJ a P.toJPoint h.1, by change P.XX = sq (-P.X); rw [sq_neg]; exact h.2.1, h.2.2⟩

theorem onCurve_scaleJ (a k : Int) (P : JPoint) (h : onCurve a P) : onCurve a (scaleJ k P) := by
  change sq (sq k * P.Y) = pow4 (k * P.X) + 2 * a * sq (k * P.X) * sq (k * P.Z) + pow4 (k * P.Z)
  rw [sq_mul, pow4_mul, sq_mul, sq_mul, pow4_mul]
  have hmid : 2 * a * (sq k * sq P.X) * (sq k * sq P.Z) =
              pow4 k * (2 * a * sq P.X * sq P.Z) := by
    change 2 * a * (sq k * sq P.X) * (sq k * sq P.Z) =
           (sq k * sq k) * (2 * a * sq P.X * sq P.Z)
    ac_rfl
  have hpow : sq (sq k) = pow4 k := rfl
  rw [hpow, hmid, ← Int.mul_add, ← Int.mul_add, ← h]

theorem extValid_scaleExt (a k : Int) (P : ExtJPoint) (h : extValid a P) :
    extValid a (scaleExt k P) := by
  refine ⟨onCurve_scaleJ a k P.toJPoint h.1, ?_, ?_⟩
  · change sq k * P.XX = sq (k * P.X); rw [sq_mul, h.2.1]
  · change sq k * P.ZZ = sq (k * P.Z); rw [sq_mul, h.2.2]

theorem projEq_scaleJ_left (k : Int) (P : JPoint) : projEq (scaleJ k P) P := by
  constructor
  · change (k * P.X) * P.Z = P.X * (k * P.Z); ac_rfl
  · change (sq k * P.Y) * sq P.Z = P.Y * sq (k * P.Z); rw [sq_mul]; ac_rfl

/-- Core factored polynomial identity for Jacobi quartic curve closure. -/
private theorem curve_closure_core (a s u v w : Int)
    (h1 : s = u + 2 * a * w) (h2 : sq u - sq v = 4 * sq w) :
    sq (2 * s * u - sq v) = 16 * sq w * sq s + 8 * a * w * s * sq v + pow4 v := by
  have hlhs : sq (2 * s * u - sq v) - pow4 v = 4 * s * u * (s * u - sq v) := by
    rw [sq_sub]
    change sq (2 * s * u) - 2 * (2 * s * u) * sq v + sq (sq v) - sq (sq v) =
           4 * s * u * (s * u - sq v)
    have hsq : sq (2 * s * u) = 4 * s * u * (s * u) := by
      change (2 * s * u) * (2 * s * u) = (2 * 2) * s * u * (s * u)
      ac_rfl
    have hmid : 2 * (2 * s * u) * sq v = 4 * s * u * sq v := by
      change 2 * (2 * s * u) * sq v = (2 * 2) * s * u * sq v
      ac_rfl
    rw [hsq, hmid, Int.mul_sub]
    omega
  have hrhs_inner : 4 * sq w * s + 2 * a * w * sq v = u * (s * u - sq v) := by
    have h2aw : 2 * a * w = s - u := by omega
    rw [← h2, h2aw, Int.sub_mul, Int.sub_mul, Int.mul_sub]
    have ht1 : sq u * s = u * (s * u) := by change (u * u) * s = u * (s * u); ac_rfl
    have ht2 : sq v * s = s * sq v := Int.mul_comm (sq v) s
    rw [ht1, ht2]
    omega
  have hrhs : 16 * sq w * sq s + 8 * a * w * s * sq v = 4 * s * (4 * sq w * s + 2 * a * w * sq v) := by
    rw [Int.mul_add]
    have hA : 4 * s * (4 * sq w * s) = 16 * sq w * sq s := by
      change 4 * s * (4 * sq w * s) = (4 * 4) * sq w * (s * s); ac_rfl
    have hB : 4 * s * (2 * a * w * sq v) = 8 * a * w * s * sq v := by
      change 4 * s * (2 * a * w * sq v) = (4 * 2) * a * w * s * sq v; ac_rfl
    rw [hA, hB]
  have hcomb : 4 * s * (u * (s * u - sq v)) = 4 * s * u * (s * u - sq v) := by ac_rfl
  rw [hrhs_inner, hcomb] at hrhs
  omega

/-- Universal curve-closure theorem for canonical Jacobi quartic doubling `dblCanon`. -/
theorem dblCanon_onCurve (a : Int) (P : JPoint) (h : onCurve a P) :
    onCurve a (dblCanon P) := by
  let u := pow4 P.X + pow4 P.Z
  let v := pow4 P.Z - pow4 P.X
  let w := sq P.X * sq P.Z
  let s := sq P.Y
  have h1 : s = u + 2 * a * w := by
    have hassoc : 2 * a * sq P.X * sq P.Z = 2 * a * w := Int.mul_assoc (2 * a) (sq P.X) (sq P.Z)
    change sq P.Y = pow4 P.X + 2 * a * sq P.X * sq P.Z + pow4 P.Z at h
    change sq P.Y = (pow4 P.X + pow4 P.Z) + 2 * a * w
    omega
  have h2 : sq u - sq v = 4 * sq w := by
    have hdiff := diff_sq_eq_four_mul (pow4 P.X) (pow4 P.Z)
    have hsqw : sq w = pow4 P.X * pow4 P.Z := sq_mul (sq P.X) (sq P.Z)
    change sq (pow4 P.X + pow4 P.Z) - sq (pow4 P.Z - pow4 P.X) = 4 * sq w
    rw [hsqw, ← Int.mul_assoc 4 (pow4 P.X) (pow4 P.Z)]
    exact hdiff
  have hXsq : sq (2 * P.X * P.Y * P.Z) = 4 * w * s := by
    change (2 * P.X * P.Y * P.Z) * (2 * P.X * P.Y * P.Z) =
           (2 * 2) * ((P.X * P.X) * (P.Z * P.Z)) * (P.Y * P.Y)
    ac_rfl
  have hX4 : pow4 (2 * P.X * P.Y * P.Z) = 16 * sq w * sq s := by
    change sq (sq (2 * P.X * P.Y * P.Z)) = 16 * sq w * sq s
    rw [hXsq, sq_mul, sq_mul]; rfl
  have hmid : 2 * a * sq (2 * P.X * P.Y * P.Z) * sq v = 8 * a * w * s * sq v := by
    rw [hXsq]
    change 2 * a * (4 * w * s) * sq v = (2 * 4) * a * w * s * sq v
    ac_rfl
  change sq (2 * s * u - sq v) =
         pow4 (2 * P.X * P.Y * P.Z) + 2 * a * sq (2 * P.X * P.Y * P.Z) * sq v + pow4 v
  rw [hX4, hmid]
  exact curve_closure_core a s u v w h1 h2

/-- Alternative `Y'` representation: `Y' = Y^4 + 4 (1 - a^2) X^4 Z^4`. -/
theorem dblCanon_Y_alt (a : Int) (P : JPoint) (h : onCurve a P) :
    (dblCanon P).Y = pow4 P.Y + 4 * (1 - sq a) * pow4 P.X * pow4 P.Z := by
  let u := pow4 P.X + pow4 P.Z
  let v := pow4 P.Z - pow4 P.X
  let w := sq P.X * sq P.Z
  let s := sq P.Y
  have h1 : s = u + 2 * a * w := by
    have hassoc : 2 * a * sq P.X * sq P.Z = 2 * a * w := Int.mul_assoc (2 * a) (sq P.X) (sq P.Z)
    change sq P.Y = pow4 P.X + 2 * a * sq P.X * sq P.Z + pow4 P.Z at h
    change sq P.Y = (pow4 P.X + pow4 P.Z) + 2 * a * w
    omega
  have hsqw : sq w = pow4 P.X * pow4 P.Z := sq_mul (sq P.X) (sq P.Z)
  have h2 : sq v = sq u - 4 * sq w := by
    have hdiff := diff_sq_eq_four_mul (pow4 P.X) (pow4 P.Z)
    have h4 : 4 * sq w = 4 * pow4 P.X * pow4 P.Z := by rw [hsqw]; ac_rfl
    change sq (pow4 P.Z - pow4 P.X) = sq (pow4 P.X + pow4 P.Z) - 4 * sq w
    omega
  have hs2 : sq s = sq u + 4 * a * u * w + 4 * sq a * sq w := by
    rw [h1, sq_add]
    have ht1 : 2 * u * (2 * a * w) = 4 * a * u * w := by
      change 2 * u * (2 * a * w) = (2 * 2) * a * u * w; ac_rfl
    have ht2 : sq (2 * a * w) = 4 * sq a * sq w := by rw [sq_mul, sq_mul]; rfl
    rw [ht1, ht2]
  have h2su : 2 * s * u = 2 * sq u + 4 * a * u * w := by
    rw [h1, Int.mul_add 2 u (2 * a * w), Int.add_mul]
    have ht1 : 2 * u * u = 2 * sq u := by change 2 * u * u = 2 * (u * u); ac_rfl
    have ht2 : 2 * (2 * a * w) * u = 4 * a * u * w := by
      change 2 * (2 * a * w) * u = (2 * 2) * a * u * w; ac_rfl
    rw [ht1, ht2]
  have h4a : 4 * (1 - sq a) * pow4 P.X * pow4 P.Z = 4 * sq w - 4 * sq a * sq w := by
    rw [Int.mul_assoc (4 * (1 - sq a)) (pow4 P.X) (pow4 P.Z), ← hsqw,
        Int.mul_sub, Int.mul_one, Int.sub_mul]
  change 2 * s * u - sq v = sq s + 4 * (1 - sq a) * pow4 P.X * pow4 P.Z
  rw [h2su, h2, hs2, h4a]
  omega

/-- Key `0M+8S` decomposition identity: `Y' = Z'^2 + a X'^2 + 8 (1 - a^2) X^4 Z^4`. -/
theorem dblCanon_Y_sq_decomp (a : Int) (P : JPoint) (h : onCurve a P) :
    (dblCanon P).Y =
      sq (dblCanon P).Z + a * sq (dblCanon P).X + 8 * (1 - sq a) * pow4 P.X * pow4 P.Z := by
  let u := pow4 P.X + pow4 P.Z
  let v := pow4 P.Z - pow4 P.X
  let w := sq P.X * sq P.Z
  let s := sq P.Y
  have h1 : s = u + 2 * a * w := by
    have hassoc : 2 * a * sq P.X * sq P.Z = 2 * a * w := Int.mul_assoc (2 * a) (sq P.X) (sq P.Z)
    change sq P.Y = pow4 P.X + 2 * a * sq P.X * sq P.Z + pow4 P.Z at h
    change sq P.Y = (pow4 P.X + pow4 P.Z) + 2 * a * w
    omega
  have hsqw : sq w = pow4 P.X * pow4 P.Z := sq_mul (sq P.X) (sq P.Z)
  have h2 : sq v = sq u - 4 * sq w := by
    have hdiff := diff_sq_eq_four_mul (pow4 P.X) (pow4 P.Z)
    have h4 : 4 * sq w = 4 * pow4 P.X * pow4 P.Z := by rw [hsqw]; ac_rfl
    change sq (pow4 P.Z - pow4 P.X) = sq (pow4 P.X + pow4 P.Z) - 4 * sq w
    omega
  have hXsq : sq (2 * P.X * P.Y * P.Z) = 4 * w * s := by
    change (2 * P.X * P.Y * P.Z) * (2 * P.X * P.Y * P.Z) =
           (2 * 2) * ((P.X * P.X) * (P.Z * P.Z)) * (P.Y * P.Y)
    ac_rfl
  have haXsq : a * (4 * w * s) = 4 * a * u * w + 8 * sq a * sq w := by
    rw [h1, Int.mul_add, Int.mul_add]
    have ht1 : a * (4 * w * u) = 4 * a * u * w := by ac_rfl
    have ht2 : a * (4 * w * (2 * a * w)) = 8 * sq a * sq w := by
      change a * (4 * w * (2 * a * w)) = (4 * 2) * (a * a) * (w * w); ac_rfl
    rw [ht1, ht2]
  have h2su : 2 * s * u = 2 * sq u + 4 * a * u * w := by
    rw [h1, Int.mul_add 2 u (2 * a * w), Int.add_mul]
    have ht1 : 2 * u * u = 2 * sq u := by change 2 * u * u = 2 * (u * u); ac_rfl
    have ht2 : 2 * (2 * a * w) * u = 4 * a * u * w := by
      change 2 * (2 * a * w) * u = (2 * 2) * a * u * w; ac_rfl
    rw [ht1, ht2]
  have h8a : 8 * (1 - sq a) * pow4 P.X * pow4 P.Z = 8 * sq w - 8 * sq a * sq w := by
    rw [Int.mul_assoc (8 * (1 - sq a)) (pow4 P.X) (pow4 P.Z), ← hsqw,
        Int.mul_sub, Int.mul_one, Int.sub_mul]
  change 2 * s * u - sq v = sq v + a * sq (2 * P.X * P.Y * P.Z) + 8 * (1 - sq a) * pow4 P.X * pow4 P.Z
  rw [hXsq, haXsq, h2su, h2, h8a]
  omega

/-- Exact coordinatewise equivalence between `0M+8S` doubling and `scaleJ 4 (dblCanon P)`. -/
theorem dbl0M8S_eq_scale4_dblCanon (a : Int) (P : ExtJPoint) (h : extValid a P) :
    (dbl0M8S a P).toJPoint = scaleJ 4 (dblCanon P.toJPoint) := by
  rcases h with ⟨hC, hXX, hZZ⟩
  have hE : sq (P.X + P.Z) - P.XX - P.ZZ = 2 * P.X * P.Z := by
    rw [sq_add, hXX, hZZ]; omega
  have hE2 : sq (2 * P.X * P.Z) = 4 * sq P.X * sq P.Z := by
    rw [sq_mul, sq_mul]; rfl
  have hW2 : 2 * (sq P.XX + sq P.ZZ) + a * sq (2 * P.X * P.Z) = 2 * sq P.Y := by
    rw [hXX, hZZ, hE2]
    change 2 * (pow4 P.X + pow4 P.Z) + a * (4 * sq P.X * sq P.Z) = 2 * sq P.Y
    have hm : a * (4 * sq P.X * sq P.Z) = 2 * (2 * a * sq P.X * sq P.Z) := by
      change a * ((2 * 2) * sq P.X * sq P.Z) = 2 * (2 * a * sq P.X * sq P.Z); ac_rfl
    have hC' : sq P.Y = pow4 P.X + 2 * a * sq P.X * sq P.Z + pow4 P.Z := hC
    rw [hm, Int.mul_add, hC']
    omega
  have hX3 : 2 * sq (2 * P.X * P.Z + P.Y) - 2 * sq (2 * P.X * P.Z) - 2 * sq P.Y =
             4 * (2 * P.X * P.Y * P.Z) := by
    rw [sq_add]
    have hm : 2 * (2 * (2 * P.X * P.Z) * P.Y) = 4 * (2 * P.X * P.Y * P.Z) := by
      change 2 * (2 * (2 * P.X * P.Z) * P.Y) = (2 * 2) * (2 * P.X * P.Y * P.Z); ac_rfl
    omega
  have hZ3 : 4 * (sq P.ZZ - sq P.XX) = 4 * (pow4 P.Z - pow4 P.X) := by
    rw [hXX, hZZ]; rfl
  have hE4 : sq (sq (2 * P.X * P.Z)) = 16 * pow4 P.X * pow4 P.Z := by
    rw [hE2, sq_mul, sq_mul]; rfl
  have hY3 : sq (4 * (pow4 P.Z - pow4 P.X)) + a * sq (4 * (2 * P.X * P.Y * P.Z)) +
             8 * (1 - sq a) * (16 * pow4 P.X * pow4 P.Z) =
             sq 4 * (dblCanon P.toJPoint).Y := by
    rw [dblCanon_Y_sq_decomp a P.toJPoint hC, sq_four_mul, sq_four_mul]
    have h16 : sq (4 : Int) = 16 := rfl
    rw [h16]
    have hA : a * (16 * sq (2 * P.X * P.Y * P.Z)) = 16 * (a * sq (2 * P.X * P.Y * P.Z)) := by ac_rfl
    have hB : 8 * (1 - sq a) * (16 * pow4 P.X * pow4 P.Z) =
              16 * (8 * (1 - sq a) * pow4 P.X * pow4 P.Z) := by ac_rfl
    change 16 * sq (pow4 P.Z - pow4 P.X) + a * (16 * sq (2 * P.X * P.Y * P.Z)) +
           8 * (1 - sq a) * (16 * pow4 P.X * pow4 P.Z) =
           16 * (sq (pow4 P.Z - pow4 P.X) + a * sq (2 * P.X * P.Y * P.Z) +
                 8 * (1 - sq a) * pow4 P.X * pow4 P.Z)
    rw [hA, hB, ← Int.mul_add, ← Int.mul_add]
  change JPoint.mk
    (2 * sq (sq (P.X + P.Z) - P.XX - P.ZZ + P.Y) - 2 * sq (sq (P.X + P.Z) - P.XX - P.ZZ) -
      (2 * (sq P.XX + sq P.ZZ) + a * sq (sq (P.X + P.Z) - P.XX - P.ZZ)))
    (sq (4 * (sq P.ZZ - sq P.XX)) +
      a * sq (2 * sq (sq (P.X + P.Z) - P.XX - P.ZZ + P.Y) - 2 * sq (sq (P.X + P.Z) - P.XX - P.ZZ) -
        (2 * (sq P.XX + sq P.ZZ) + a * sq (sq (P.X + P.Z) - P.XX - P.ZZ))) +
      8 * (1 - sq a) * sq (sq (sq (P.X + P.Z) - P.XX - P.ZZ)))
    (4 * (sq P.ZZ - sq P.XX)) =
    JPoint.mk (4 * (2 * P.X * P.Y * P.Z)) (sq 4 * (dblCanon P.toJPoint).Y) (4 * (pow4 P.Z - pow4 P.X))
  rw [hE, hW2, hX3, hZ3, hE4, hY3]

/-- Exact full closure of `0M+8S` doubling: curve membership AND `XX' = X'^2`, `ZZ' = Z'^2`. -/
theorem dbl0M8S_extValid (a : Int) (P : ExtJPoint) (h : extValid a P) :
    extValid a (dbl0M8S a P) := by
  refine ⟨?_, rfl, rfl⟩
  rw [dbl0M8S_eq_scale4_dblCanon a P h]
  exact onCurve_scaleJ a 4 (dblCanon P.toJPoint) (dblCanon_onCurve a P.toJPoint h.1)

/-- Projective equivalence between `dbl0M8S` and canonical doubling `dblCanon`. -/
theorem dbl0M8S_projEq_dblCanon (a : Int) (P : ExtJPoint) (h : extValid a P) :
    projEq (dbl0M8S a P).toJPoint (dblCanon P.toJPoint) := by
  rw [dbl0M8S_eq_scale4_dblCanon a P h]
  exact projEq_scaleJ_left 4 (dblCanon P.toJPoint)

/-- Cleared-denominator affine equivalence on `y^2 = x^4 + 2 a x^2 + 1` (`Z = 1`). -/
theorem dbl0M8S_affine_equiv (a x y : Int) (h : sq y = pow4 x + 2 * a * sq x + 1) :
    let Q := dbl0M8S a ⟨x, y, 1, sq x, 1⟩
    Q.X * (1 - pow4 x) = 2 * x * y * Q.Z ∧
    Q.Y * sq (1 - pow4 x) = (2 * sq y * (1 + pow4 x) - sq (1 - pow4 x)) * sq Q.Z := by
  have hv : extValid a ⟨x, y, 1, sq x, 1⟩ := by
    refine ⟨?_, rfl, rfl⟩
    change sq y = pow4 x + 2 * a * sq x * 1 + 1
    rw [Int.mul_one]; exact h
  have hpe := dbl0M8S_projEq_dblCanon a ⟨x, y, 1, sq x, 1⟩ hv
  unfold projEq dblCanon ExtJPoint.toJPoint at hpe
  have h4 : pow4 (1 : Int) = 1 := rfl
  rw [h4, Int.mul_one, Int.add_comm (pow4 x) 1] at hpe
  exact hpe

/-- Exact identity preservation: `dbl0M8S a (0, 1, 1, 0, 1) = scaleExt 4 (0, 1, 1, 0, 1)`. -/
theorem dbl0M8S_idExt (a : Int) : dbl0M8S a idExt = scaleExt 4 idExt := by
  have hJ := dbl0M8S_eq_scale4_dblCanon a idExt (extValid_idExt a)
  have hC : dblCanon idExt.toJPoint = idJ := rfl
  have hto : (dbl0M8S a idExt).toJPoint = scaleJ 4 idJ := by rw [hJ, hC]
  have hX : (dbl0M8S a idExt).X = 0 := congrArg JPoint.X hto
  have hY : (dbl0M8S a idExt).Y = 16 := congrArg JPoint.Y hto
  have hZ : (dbl0M8S a idExt).Z = 4 := congrArg JPoint.Z hto
  have hXX : (dbl0M8S a idExt).XX = 0 := by change sq (dbl0M8S a idExt).X = 0; rw [hX]; rfl
  have hZZ : (dbl0M8S a idExt).ZZ = 16 := by change sq (dbl0M8S a idExt).Z = 16; rw [hZ]; rfl
  cases h : dbl0M8S a idExt with
  | mk X Y Z XX ZZ =>
    rw [h] at hX hY hZ hXX hZZ
    change X = 0 at hX; change Y = 16 at hY; change Z = 4 at hZ
    change XX = 0 at hXX; change ZZ = 16 at hZZ
    rw [hX, hY, hZ, hXX, hZZ]; rfl

theorem dbl0M8S_idExt_projEq (a : Int) : projEq (dbl0M8S a idExt).toJPoint idJ := by
  rw [dbl0M8S_idExt a]
  exact projEq_scaleJ_left 4 idJ

/-- Exact 2-torsion collapse: `dbl0M8S a (0, -1, 1, 0, 1) = scaleExt 4 (0, 1, 1, 0, 1)`. -/
theorem dbl0M8S_ord2Ext (a : Int) : dbl0M8S a ord2Ext = scaleExt 4 idExt := by
  have hJ := dbl0M8S_eq_scale4_dblCanon a ord2Ext (extValid_ord2Ext a)
  have hC : dblCanon ord2Ext.toJPoint = idJ := rfl
  have hto : (dbl0M8S a ord2Ext).toJPoint = scaleJ 4 idJ := by rw [hJ, hC]
  have hX : (dbl0M8S a ord2Ext).X = 0 := congrArg JPoint.X hto
  have hY : (dbl0M8S a ord2Ext).Y = 16 := congrArg JPoint.Y hto
  have hZ : (dbl0M8S a ord2Ext).Z = 4 := congrArg JPoint.Z hto
  have hXX : (dbl0M8S a ord2Ext).XX = 0 := by change sq (dbl0M8S a ord2Ext).X = 0; rw [hX]; rfl
  have hZZ : (dbl0M8S a ord2Ext).ZZ = 16 := by change sq (dbl0M8S a ord2Ext).Z = 16; rw [hZ]; rfl
  cases h : dbl0M8S a ord2Ext with
  | mk X Y Z XX ZZ =>
    rw [h] at hX hY hZ hXX hZZ
    change X = 0 at hX; change Y = 16 at hY; change Z = 4 at hZ
    change XX = 0 at hXX; change ZZ = 16 at hZZ
    rw [hX, hY, hZ, hXX, hZZ]; rfl

theorem dbl0M8S_ord2Ext_projEq (a : Int) : projEq (dbl0M8S a ord2Ext).toJPoint idJ := by
  rw [dbl0M8S_ord2Ext a]
  exact projEq_scaleJ_left 4 idJ

/-- Canonical doubling commutes with negation `negJ`. -/
theorem dblCanon_negJ (P : JPoint) : dblCanon (negJ P) = negJ (dblCanon P) := by
  change JPoint.mk (2 * (-P.X) * P.Y * P.Z)
    (2 * sq P.Y * (pow4 (-P.X) + pow4 P.Z) - sq (pow4 P.Z - pow4 (-P.X)))
    (pow4 P.Z - pow4 (-P.X)) =
    JPoint.mk (-(2 * P.X * P.Y * P.Z))
    (2 * sq P.Y * (pow4 P.X + pow4 P.Z) - sq (pow4 P.Z - pow4 P.X))
    (pow4 P.Z - pow4 P.X)
  have hx : 2 * (-P.X) * P.Y * P.Z = -(2 * P.X * P.Y * P.Z) := by
    rw [Int.mul_neg, Int.neg_mul, Int.neg_mul]
  rw [pow4_neg, hx]

/-- Exact negation equivariance of `dbl0M8S` on valid curve points. -/
theorem dbl0M8S_negExt (a : Int) (P : ExtJPoint) (h : extValid a P) :
    dbl0M8S a (negExt P) = negExt (dbl0M8S a P) := by
  have h1 := dbl0M8S_eq_scale4_dblCanon a (negExt P) (extValid_negExt a P h)
  have h2 := dbl0M8S_eq_scale4_dblCanon a P h
  have hto : (dbl0M8S a (negExt P)).toJPoint = negJ (dbl0M8S a P).toJPoint := by
    rw [h1, h2]
    change scaleJ 4 (dblCanon (negJ P.toJPoint)) = negJ (scaleJ 4 (dblCanon P.toJPoint))
    rw [dblCanon_negJ]
    change JPoint.mk (4 * -(dblCanon P.toJPoint).X) (sq 4 * (dblCanon P.toJPoint).Y) (4 * (dblCanon P.toJPoint).Z) =
           JPoint.mk (-(4 * (dblCanon P.toJPoint).X)) (sq 4 * (dblCanon P.toJPoint).Y) (4 * (dblCanon P.toJPoint).Z)
    rw [Int.mul_neg]
  have hX : (dbl0M8S a (negExt P)).X = -(dbl0M8S a P).X := congrArg JPoint.X hto
  have hY : (dbl0M8S a (negExt P)).Y = (dbl0M8S a P).Y := congrArg JPoint.Y hto
  have hZ : (dbl0M8S a (negExt P)).Z = (dbl0M8S a P).Z := congrArg JPoint.Z hto
  have hXX : (dbl0M8S a (negExt P)).XX = (dbl0M8S a P).XX := by
    change sq (dbl0M8S a (negExt P)).X = sq (dbl0M8S a P).X; rw [hX, sq_neg]
  have hZZ : (dbl0M8S a (negExt P)).ZZ = (dbl0M8S a P).ZZ := by
    change sq (dbl0M8S a (negExt P)).Z = sq (dbl0M8S a P).Z; rw [hZ]
  cases ha : dbl0M8S a (negExt P) with
  | mk X1 Y1 Z1 XX1 ZZ1 =>
    cases hb : dbl0M8S a P with
    | mk X2 Y2 Z2 XX2 ZZ2 =>
      rw [ha, hb] at hX hY hZ hXX hZZ
      change X1 = -X2 at hX; change Y1 = Y2 at hY; change Z1 = Z2 at hZ
      change XX1 = XX2 at hXX; change ZZ1 = ZZ2 at hZZ
      rw [hX, hY, hZ, hXX, hZZ]; rfl

/-- Projective homogeneity of canonical doubling: `dblCanon (scaleJ k P) = scaleJ (k^4) (dblCanon P)`. -/
theorem dblCanon_scaleJ (k : Int) (P : JPoint) :
    dblCanon (scaleJ k P) = scaleJ (pow4 k) (dblCanon P) := by
  have hX : 2 * (k * P.X) * (sq k * P.Y) * (k * P.Z) = pow4 k * (2 * P.X * P.Y * P.Z) := by
    change 2 * (k * P.X) * (k * k * P.Y) * (k * P.Z) =
           ((k * k) * (k * k)) * (2 * P.X * P.Y * P.Z)
    ac_rfl
  have hZ : pow4 (k * P.Z) - pow4 (k * P.X) = pow4 k * (pow4 P.Z - pow4 P.X) := by
    rw [pow4_mul, pow4_mul, Int.mul_sub]
  have hY : 2 * sq (sq k * P.Y) * (pow4 (k * P.X) + pow4 (k * P.Z)) -
            sq (pow4 (k * P.Z) - pow4 (k * P.X)) =
            sq (pow4 k) * (2 * sq P.Y * (pow4 P.X + pow4 P.Z) - sq (pow4 P.Z - pow4 P.X)) := by
    rw [hZ, sq_mul, sq_mul, pow4_mul, pow4_mul, ← Int.mul_add (pow4 k)]
    have hA : 2 * (sq (sq k) * sq P.Y) * (pow4 k * (pow4 P.X + pow4 P.Z)) =
              sq (pow4 k) * (2 * sq P.Y * (pow4 P.X + pow4 P.Z)) := by
      change 2 * (pow4 k * sq P.Y) * (pow4 k * (pow4 P.X + pow4 P.Z)) =
             (pow4 k * pow4 k) * (2 * sq P.Y * (pow4 P.X + pow4 P.Z))
      ac_rfl
    rw [hA, ← Int.mul_sub]
  change JPoint.mk (2 * (k * P.X) * (sq k * P.Y) * (k * P.Z))
    (2 * sq (sq k * P.Y) * (pow4 (k * P.X) + pow4 (k * P.Z)) - sq (pow4 (k * P.Z) - pow4 (k * P.X)))
    (pow4 (k * P.Z) - pow4 (k * P.X)) =
    JPoint.mk (pow4 k * (2 * P.X * P.Y * P.Z))
    (sq (pow4 k) * (2 * sq P.Y * (pow4 P.X + pow4 P.Z) - sq (pow4 P.Z - pow4 P.X)))
    (pow4 k * (pow4 P.Z - pow4 P.X))
  rw [hX, hY, hZ]

/-- Exact projective homogeneity of `0M+8S` doubling on valid points. -/
theorem dbl0M8S_scaleExt (a k : Int) (P : ExtJPoint) (h : extValid a P) :
    dbl0M8S a (scaleExt k P) = scaleExt (pow4 k) (dbl0M8S a P) := by
  have h1 := dbl0M8S_eq_scale4_dblCanon a (scaleExt k P) (extValid_scaleExt a k P h)
  have h2 := dbl0M8S_eq_scale4_dblCanon a P h
  have hto : (dbl0M8S a (scaleExt k P)).toJPoint = scaleJ (pow4 k) (dbl0M8S a P).toJPoint := by
    rw [h1, h2]
    change scaleJ 4 (dblCanon (scaleJ k P.toJPoint)) = scaleJ (pow4 k) (scaleJ 4 (dblCanon P.toJPoint))
    rw [dblCanon_scaleJ]
    have hX : 4 * (pow4 k * (dblCanon P.toJPoint).X) = pow4 k * (4 * (dblCanon P.toJPoint).X) := by ac_rfl
    have hY : sq 4 * (sq (pow4 k) * (dblCanon P.toJPoint).Y) =
              sq (pow4 k) * (sq 4 * (dblCanon P.toJPoint).Y) := by ac_rfl
    have hZ : 4 * (pow4 k * (dblCanon P.toJPoint).Z) = pow4 k * (4 * (dblCanon P.toJPoint).Z) := by ac_rfl
    change JPoint.mk (4 * (pow4 k * (dblCanon P.toJPoint).X))
                     (sq 4 * (sq (pow4 k) * (dblCanon P.toJPoint).Y))
                     (4 * (pow4 k * (dblCanon P.toJPoint).Z)) =
           JPoint.mk (pow4 k * (4 * (dblCanon P.toJPoint).X))
                     (sq (pow4 k) * (sq 4 * (dblCanon P.toJPoint).Y))
                     (pow4 k * (4 * (dblCanon P.toJPoint).Z))
    rw [hX, hY, hZ]
  have hX : (dbl0M8S a (scaleExt k P)).X = pow4 k * (dbl0M8S a P).X := congrArg JPoint.X hto
  have hY : (dbl0M8S a (scaleExt k P)).Y = sq (pow4 k) * (dbl0M8S a P).Y := congrArg JPoint.Y hto
  have hZ : (dbl0M8S a (scaleExt k P)).Z = pow4 k * (dbl0M8S a P).Z := congrArg JPoint.Z hto
  have hXX : (dbl0M8S a (scaleExt k P)).XX = sq (pow4 k) * (dbl0M8S a P).XX := by
    change sq (dbl0M8S a (scaleExt k P)).X = sq (pow4 k) * sq (dbl0M8S a P).X; rw [hX, sq_mul]
  have hZZ : (dbl0M8S a (scaleExt k P)).ZZ = sq (pow4 k) * (dbl0M8S a P).ZZ := by
    change sq (dbl0M8S a (scaleExt k P)).Z = sq (pow4 k) * sq (dbl0M8S a P).Z; rw [hZ, sq_mul]
  cases ha : dbl0M8S a (scaleExt k P) with
  | mk X1 Y1 Z1 XX1 ZZ1 =>
    cases hb : dbl0M8S a P with
    | mk X2 Y2 Z2 XX2 ZZ2 =>
      rw [ha, hb] at hX hY hZ hXX hZZ
      change X1 = pow4 k * X2 at hX; change Y1 = sq (pow4 k) * Y2 at hY
      change Z1 = pow4 k * Z2 at hZ; change XX1 = sq (pow4 k) * XX2 at hXX
      change ZZ1 = sq (pow4 k) * ZZ2 at hZZ
      rw [hX, hY, hZ, hXX, hZZ]; rfl

/-- R5 negative control in Lean: mutating the sign of `8 * (1 - a^2) * E4` in `dbl0M8S`
    immediately breaks curve closure on a valid nonsingular point `(a=8, X=1, Y=9, Z=2)`. -/
theorem dbl0M8S_sign_mutation_fails :
    let a : Int := 8
    let P : ExtJPoint := ⟨1, 9, 2, 1, 4⟩
    let Q := dbl0M8S a P
    let E := sq (P.X + P.Z) - P.XX - P.ZZ
    let E4 := sq (sq E)
    let Q_bad : JPoint := ⟨Q.X, Q.ZZ + a * Q.XX - 8 * (1 - sq a) * E4, Q.Z⟩
    extValid a P ∧ ¬ onCurve a Q_bad := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  intro h
  have hnum : (89109414144 : Int) = (1637335296 : Int) := h
  omega

/-- Commutativity of canonical unified Jacobi quartic addition. -/
theorem addCanon_comm (a : Int) (P Q : JPoint) : addCanon a P Q = addCanon a Q P := by
  have hX : P.X * P.Z * Q.Y + P.Y * (Q.X * Q.Z) = Q.X * Q.Z * P.Y + Q.Y * (P.X * P.Z) := by
    have h1 : P.Y * (Q.X * Q.Z) = Q.X * Q.Z * P.Y := by ac_rfl
    have h2 : P.X * P.Z * Q.Y = Q.Y * (P.X * P.Z) := by ac_rfl
    rw [h1, h2, Int.add_comm]
  have hZ : sq P.Z * sq Q.Z - sq P.X * sq Q.X = sq Q.Z * sq P.Z - sq Q.X * sq P.X := by
    rw [Int.mul_comm (sq P.Z) (sq Q.Z), Int.mul_comm (sq P.X) (sq Q.X)]
  have hY1 : sq P.Z * sq Q.Z + sq P.X * sq Q.X = sq Q.Z * sq P.Z + sq Q.X * sq P.X := by
    rw [Int.mul_comm (sq P.Z) (sq Q.Z), Int.mul_comm (sq P.X) (sq Q.X)]
  have hY2 : P.Y * Q.Y + 2 * a * (P.X * P.Z) * (Q.X * Q.Z) =
             Q.Y * P.Y + 2 * a * (Q.X * Q.Z) * (P.X * P.Z) := by
    have hm1 : P.Y * Q.Y = Q.Y * P.Y := Int.mul_comm _ _
    have hm2 : 2 * a * (P.X * P.Z) * (Q.X * Q.Z) = 2 * a * (Q.X * Q.Z) * (P.X * P.Z) := by ac_rfl
    rw [hm1, hm2]
  have hY3 : 2 * (P.X * P.Z) * (Q.X * Q.Z) * (sq P.X * sq Q.Z + sq P.Z * sq Q.X) =
             2 * (Q.X * Q.Z) * (P.X * P.Z) * (sq Q.X * sq P.Z + sq Q.Z * sq P.X) := by
    have hm : 2 * (P.X * P.Z) * (Q.X * Q.Z) = 2 * (Q.X * Q.Z) * (P.X * P.Z) := by ac_rfl
    have hs : sq P.X * sq Q.Z + sq P.Z * sq Q.X = sq Q.X * sq P.Z + sq Q.Z * sq P.X := by
      rw [Int.mul_comm (sq P.X) (sq Q.Z), Int.mul_comm (sq P.Z) (sq Q.X), Int.add_comm]
    rw [hm, hs]
  change JPoint.mk _ _ _ = JPoint.mk _ _ _
  rw [hX, hZ, hY1, hY2, hY3]

/-- Unified addition specializes identically to `dblCanon` when `Q = P` on `E_a`. -/
theorem addCanon_self_eq_dblCanon (a : Int) (P : JPoint) (h : onCurve a P) :
    addCanon a P P = dblCanon P := by
  have hX : P.X * P.Z * P.Y + P.Y * (P.X * P.Z) = 2 * P.X * P.Y * P.Z := by
    have h1 : P.X * P.Z * P.Y = P.X * P.Y * P.Z := by ac_rfl
    have h2 : P.Y * (P.X * P.Z) = P.X * P.Y * P.Z := by ac_rfl
    rw [h1, h2]
    change P.X * P.Y * P.Z + P.X * P.Y * P.Z = (1 + 1) * P.X * P.Y * P.Z
    rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
  have hZ : sq P.Z * sq P.Z - sq P.X * sq P.X = pow4 P.Z - pow4 P.X := rfl
  have hY : (sq P.Z * sq P.Z + sq P.X * sq P.X) * (P.Y * P.Y + 2 * a * (P.X * P.Z) * (P.X * P.Z)) +
            2 * (P.X * P.Z) * (P.X * P.Z) * (sq P.X * sq P.Z + sq P.Z * sq P.X) =
            2 * sq P.Y * (pow4 P.X + pow4 P.Z) - sq (pow4 P.Z - pow4 P.X) := by
    have hu : sq P.Z * sq P.Z + sq P.X * sq P.X = pow4 P.X + pow4 P.Z := Int.add_comm _ _
    have h2a : 2 * a * (P.X * P.Z) * (P.X * P.Z) = 2 * a * sq P.X * sq P.Z := by
      change 2 * a * (P.X * P.Z) * (P.X * P.Z) = 2 * a * (P.X * P.X) * (P.Z * P.Z); ac_rfl
    have hy2a : P.Y * P.Y + 2 * a * sq P.X * sq P.Z = 2 * sq P.Y - (pow4 P.X + pow4 P.Z) := by
      unfold onCurve at h; change sq P.Y + 2 * a * sq P.X * sq P.Z = _; omega
    have hterm2 : 2 * (P.X * P.Z) * (P.X * P.Z) * (sq P.X * sq P.Z + sq P.Z * sq P.X) =
                  4 * pow4 P.X * pow4 P.Z := by
      have hdup : sq P.X * sq P.Z + sq P.Z * sq P.X = 2 * (sq P.X * sq P.Z) := by
        rw [Int.mul_comm (sq P.Z) (sq P.X)]; omega
      rw [hdup]
      change 2 * (P.X * P.Z) * (P.X * P.Z) * (2 * ((P.X * P.X) * (P.Z * P.Z))) =
             (2 * 2) * ((P.X * P.X) * (P.X * P.X)) * ((P.Z * P.Z) * (P.Z * P.Z))
      ac_rfl
    have hdiff := diff_sq_eq_four_mul (pow4 P.X) (pow4 P.Z)
    rw [hu, h2a, hy2a, hterm2, Int.mul_sub,
        Int.mul_comm (pow4 P.X + pow4 P.Z) (2 * sq P.Y)]
    change 2 * sq P.Y * (pow4 P.X + pow4 P.Z) - sq (pow4 P.X + pow4 P.Z) + 4 * pow4 P.X * pow4 P.Z =
           2 * sq P.Y * (pow4 P.X + pow4 P.Z) - sq (pow4 P.Z - pow4 P.X)
    omega
  change JPoint.mk _ _ _ = JPoint.mk _ _ _
  rw [hX, hY, hZ]

/-- Exact right-identity law: `addCanon a P idJ = scaleJ P.Z P`. -/
theorem addCanon_id_right (a : Int) (P : JPoint) : addCanon a P idJ = scaleJ P.Z P := by
  have h1 : sq (1 : Int) = 1 := rfl
  have h0 : sq (0 : Int) = 0 := rfl
  have hX : P.X * P.Z * 1 + P.Y * (0 * 1) = P.Z * P.X := by
    rw [Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.mul_comm]
  have hZ : sq P.Z * sq 1 - sq P.X * sq 0 = P.Z * P.Z := by
    rw [h1, h0, Int.mul_one, Int.mul_zero, Int.sub_zero]; rfl
  have hY : (sq P.Z * sq 1 + sq P.X * sq 0) * (P.Y * 1 + 2 * a * (P.X * P.Z) * (0 * 1)) +
            2 * (P.X * P.Z) * (0 * 1) * (sq P.X * sq 1 + sq P.Z * sq 0) = sq P.Z * P.Y := by
    rw [h1, h0, Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_mul,
        Int.mul_zero, Int.add_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
  change JPoint.mk (P.X * P.Z * 1 + P.Y * (0 * 1))
    ((sq P.Z * sq 1 + sq P.X * sq 0) * (P.Y * 1 + 2 * a * (P.X * P.Z) * (0 * 1)) +
     2 * (P.X * P.Z) * (0 * 1) * (sq P.X * sq 1 + sq P.Z * sq 0))
    (sq P.Z * sq 1 - sq P.X * sq 0) =
    JPoint.mk (P.Z * P.X) (sq P.Z * P.Y) (P.Z * P.Z)
  rw [hX, hY, hZ]

/-- Exact left-identity law: `addCanon a idJ P = scaleJ P.Z P`. -/
theorem addCanon_id_left (a : Int) (P : JPoint) : addCanon a idJ P = scaleJ P.Z P := by
  rw [addCanon_comm, addCanon_id_right]

/-- Exact group inverse cancellation: `addCanon a P (negJ P) = scaleJ (Z^4 - X^4) idJ` on `E_a`. -/
theorem addCanon_neg_cancel (a : Int) (P : JPoint) (h : onCurve a P) :
    addCanon a P (negJ P) = scaleJ (pow4 P.Z - pow4 P.X) idJ := by
  have hX : P.X * P.Z * P.Y + P.Y * (-P.X * P.Z) = (pow4 P.Z - pow4 P.X) * 0 := by
    rw [Int.neg_mul, Int.mul_neg, Int.mul_comm P.Y (P.X * P.Z), Int.mul_zero]
    omega
  have hZ : sq P.Z * sq P.Z - sq P.X * sq (-P.X) = (pow4 P.Z - pow4 P.X) * 1 := by
    rw [sq_neg, Int.mul_one]; rfl
  have hY : (sq P.Z * sq P.Z + sq P.X * sq (-P.X)) * (P.Y * P.Y + 2 * a * (P.X * P.Z) * (-P.X * P.Z)) +
            2 * (P.X * P.Z) * (-P.X * P.Z) * (sq P.X * sq P.Z + sq P.Z * sq (-P.X)) =
            sq (pow4 P.Z - pow4 P.X) * 1 := by
    rw [sq_neg, Int.mul_one]
    have hu : sq P.Z * sq P.Z + sq P.X * sq P.X = pow4 P.X + pow4 P.Z := Int.add_comm _ _
    have hxz : (P.X * P.Z) * (-P.X * P.Z) = -(sq P.X * sq P.Z) := by
      rw [Int.neg_mul, Int.mul_neg]
      change -(P.X * P.Z * (P.X * P.Z)) = -((P.X * P.X) * (P.Z * P.Z))
      congr 1; ac_rfl
    have h2a : 2 * a * (P.X * P.Z) * (-P.X * P.Z) = -(2 * a * sq P.X * sq P.Z) := by
      rw [Int.mul_assoc (2 * a), hxz, Int.mul_neg, ← Int.mul_assoc (2 * a)]
    have hy2a : P.Y * P.Y + -(2 * a * sq P.X * sq P.Z) = pow4 P.X + pow4 P.Z := by
      unfold onCurve at h; change sq P.Y + _ = _; omega
    have hterm2 : 2 * (P.X * P.Z) * (-P.X * P.Z) * (sq P.X * sq P.Z + sq P.Z * sq P.X) =
                  -(4 * pow4 P.X * pow4 P.Z) := by
      have hdup : sq P.X * sq P.Z + sq P.Z * sq P.X = 2 * (sq P.X * sq P.Z) := by
        rw [Int.mul_comm (sq P.Z) (sq P.X)]; omega
      rw [hdup, Int.mul_assoc 2 (P.X * P.Z) (-P.X * P.Z), hxz, Int.mul_neg, Int.neg_mul]
      congr 1
      change 2 * ((P.X * P.X) * (P.Z * P.Z)) * (2 * ((P.X * P.X) * (P.Z * P.Z))) =
             (2 * 2) * ((P.X * P.X) * (P.X * P.X)) * ((P.Z * P.Z) * (P.Z * P.Z))
      ac_rfl
    have hdiff := diff_sq_eq_four_mul (pow4 P.X) (pow4 P.Z)
    rw [hu, h2a, hy2a, hterm2]
    change sq (pow4 P.X + pow4 P.Z) + -(4 * pow4 P.X * pow4 P.Z) = sq (pow4 P.Z - pow4 P.X)
    omega
  change JPoint.mk (P.X * P.Z * P.Y + P.Y * (-P.X * P.Z))
    ((sq P.Z * sq P.Z + sq P.X * sq (-P.X)) * (P.Y * P.Y + 2 * a * (P.X * P.Z) * (-P.X * P.Z)) +
     2 * (P.X * P.Z) * (-P.X * P.Z) * (sq P.X * sq P.Z + sq P.Z * sq (-P.X)))
    (sq P.Z * sq P.Z - sq P.X * sq (-P.X)) =
    JPoint.mk ((pow4 P.Z - pow4 P.X) * 0) (sq (pow4 P.Z - pow4 P.X) * 1) ((pow4 P.Z - pow4 P.X) * 1)
  rw [hX, hY, hZ]

/-- Forward map (cleared of denominators): Jacobi quartic `y^2 = x^4 + 2 a x^2 + 1`
    to the Weierstrass cubic `W^2 = 2 (S + a) (S^2 - 1)`. -/
theorem jacobi_to_weierstrass_cubic (a x y : Int) (h : sq y = pow4 x + 2 * a * sq x + 1) :
    sq (2 * (y + 1 + a * sq x)) = 2 * (y + 1 + a * sq x) * (sq (y + 1) - pow4 x) := by
  have h1 : sq (y + 1) - pow4 x = 2 * (y + 1 + a * sq x) := by
    rw [sq_add]
    have h1sq : sq (1 : Int) = 1 := rfl
    have h2y : 2 * y * 1 = 2 * y := Int.mul_one _
    rw [h1sq, h2y, h, Int.mul_add, Int.mul_add, ← Int.mul_assoc 2 a (sq x)]
    omega
  rw [h1]; rfl

/-- Inverse map (cleared of denominators): any point `(S, W)` on `W^2 = 2 (S + a) (S^2 - 1)` lifts
    to a projective point `(W : (S^2 + 2 a S + 1)(S^2 - 1) : S^2 - 1)` on `E_a`
    (full `F_p` round-trip verified in `verify_jacobi_dft.py` §2.2). -/
theorem weierstrass_cubic_to_jacobi (a S W : Int) (h : sq W = 2 * (S + a) * (sq S - 1)) :
    onCurve a ⟨W, (sq S + 2 * a * S + 1) * (sq S - 1), sq S - 1⟩ := by
  let d := sq S - 1
  have hW4 : pow4 W = 4 * sq (S + a) * sq d := by
    change sq (sq W) = 4 * sq (S + a) * sq (sq S - 1)
    rw [h, sq_mul, sq_mul]; rfl
  have hmid : 2 * a * sq W * sq d = 4 * a * (S + a) * d * sq d := by
    change 2 * a * sq W * sq (sq S - 1) = 4 * a * (S + a) * (sq S - 1) * sq (sq S - 1)
    rw [h]
    change 2 * a * (2 * (S + a) * (sq S - 1)) * sq (sq S - 1) =
           (2 * 2) * a * (S + a) * (sq S - 1) * sq (sq S - 1)
    ac_rfl
  have hpoly : sq (sq S + 2 * a * S + 1) = 4 * sq (S + a) + 4 * a * (S + a) * d + sq d := by
    change sq (sq S + 2 * a * S + 1) = 4 * sq (S + a) + 4 * a * (S + a) * (sq S - 1) + sq (sq S - 1)
    rw [sq_add, sq_add, sq_add, sq_sub]
    have h1 : sq (1 : Int) = 1 := rfl
    rw [h1, Int.mul_one, Int.mul_one]
    have hA : 2 * sq S * (2 * a * S) = 4 * a * sq S * S := by
      change 2 * sq S * (2 * a * S) = (2 * 2) * a * sq S * S; ac_rfl
    have hB : sq (2 * a * S) = 4 * sq a * sq S := by rw [sq_mul, sq_mul]; rfl
    have hC : 4 * (sq S + 2 * S * a + sq a) = 4 * sq S + 8 * a * S + 4 * sq a := by
      rw [Int.mul_add, Int.mul_add]
      have ht : 4 * (2 * S * a) = 8 * a * S := by change 4 * (2 * S * a) = (4 * 2) * a * S; ac_rfl
      rw [ht]
    have hD : 4 * a * (S + a) * (sq S - 1) = 4 * a * sq S * S + 4 * sq a * sq S - 4 * a * S - 4 * sq a := by
      rw [Int.mul_add (4 * a) S a, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      have ht1 : 4 * a * S * sq S = 4 * a * sq S * S := by ac_rfl
      have ht2 : 4 * a * a = 4 * sq a := by change 4 * a * a = 4 * (a * a); ac_rfl
      rw [ht1, ht2]; omega
    have hE : 2 * (sq S + 2 * a * S) = 2 * sq S + 4 * a * S := by
      rw [Int.mul_add]
      have ht : 2 * (2 * a * S) = 4 * a * S := by change 2 * (2 * a * S) = (2 * 2) * a * S; ac_rfl
      rw [ht]
    rw [hA, hB, hC, hD, hE, Int.mul_assoc 4 a S, Int.mul_assoc 8 a S]
    omega
  change sq ((sq S + 2 * a * S + 1) * d) = pow4 W + 2 * a * sq W * sq d + pow4 d
  have hpowd : pow4 d = sq d * sq d := rfl
  rw [sq_mul, hpoly, hW4, hmid, hpowd, Int.add_mul, Int.add_mul]

/-! ### Section 3: Weber-8 CM Quadratic Form `4 n - t^2 = D v^2` & Multi-Base Hazard Bounds -/

/-- Exact twist-product factorization: `(n + 1 - t)(n + 1 + t) = (n - 1)^2 + (4 n - t^2)`. -/
theorem cm_norm_twist_product (n t : Int) :
    (n + 1 - t) * (n + 1 + t) = sq (n - 1) + (4 * n - sq t) := by
  have h1 : (n + 1 - t) * (n + 1 + t) = sq (n + 1) - sq t := by
    rw [Int.sub_mul, Int.mul_add (n + 1) (n + 1) t, Int.mul_add t (n + 1) t]
    have hm : (n + 1) * t = t * (n + 1) := Int.mul_comm _ _
    change sq (n + 1) + (n + 1) * t - (t * (n + 1) + sq t) = sq (n + 1) - sq t
    omega
  have h2 : sq (n + 1) - sq (n - 1) = 4 * n := by
    have hs := sq_add_sub_sq_sub n 1
    rw [Int.mul_one] at hs; exact hs
  omega

/-- CM norm twist-product identity under `4 n - t^2 = D v^2`. -/
theorem cm_norm_twist_product_Dv2 (n t D v : Int) (heq : 4 * n - sq t = D * sq v) :
    (n + 1 - t) * (n + 1 + t) = sq (n - 1) + D * sq v := by
  rw [cm_norm_twist_product, heq]

/-- Weber-8 parity forcing: `n ≡ 1 (mod 8)`, `D ≡ 7 (mod 8)`, `4 n - t^2 = D v^2` forces
    `2 | t` and `2 | v`. -/
theorem weber8_parity (n t D v : Int)
    (hn : n % 8 = 1) (hD : D % 8 = 7) (heq : 4 * n - sq t = D * sq v) :
    t % 2 = 0 ∧ v % 2 = 0 := by
  have hmod8 : (4 * n - sq t) % 8 = (D * sq v) % 8 := congrArg (· % 8) heq
  rw [Int.sub_emod, Int.mul_emod 4 n 8, Int.mul_emod D (sq v) 8, hn, hD] at hmod8
  have hts := sq_emod_8 t
  have hvs := sq_emod_8 v
  have ht_even : t % 2 = 0 := by
    rcases hts with ht0 | ht1 | ht4
    · have := sq_emod_8_eq_0 t ht0; omega
    · rcases hvs with hv0 | hv1 | hv4
      · rw [ht1, hv0] at hmod8; omega
      · rw [ht1, hv1] at hmod8; omega
      · rw [ht1, hv4] at hmod8; omega
    · have ht2 : sq t % 2 = 0 := by omega
      have := sq_emod_2 t; omega
  have hv_even : v % 2 = 0 := by
    have hmod2 : (4 * n - sq t) % 2 = (D * sq v) % 2 := congrArg (· % 2) heq
    rw [Int.sub_emod, Int.mul_emod 4 n 2, Int.mul_emod D (sq v) 2, sq_emod_2 t, sq_emod_2 v] at hmod2
    have hD2 : D % 2 = 1 := by omega
    rw [ht_even, hD2] at hmod2
    omega
  exact ⟨ht_even, hv_even⟩

/-- Weber-8 divisibility by 8: `n ≡ 1 (mod 8)`, `D ≡ 7 (mod 8)`, `4 n - t^2 = D v^2` forces
    `8 | v` and `t ≡ 2 (mod 4)`. -/
theorem weber8_div8_v_and_t_mod4 (n t D v : Int)
    (hn : n % 8 = 1) (hD : D % 8 = 7) (heq : 4 * n - sq t = D * sq v) :
    v % 8 = 0 ∧ t % 4 = 2 := by
  have ⟨ht2, hv2⟩ := weber8_parity n t D v hn hD heq
  let t1 := t / 2
  let v1 := v / 2
  have ht_eq : t = 2 * t1 := by omega
  have hv_eq : v = 2 * v1 := by omega
  have heq1 : n - sq t1 = D * sq v1 := by
    rw [ht_eq, hv_eq, sq_two_mul, sq_two_mul] at heq
    have hm : D * (4 * sq v1) = 4 * (D * sq v1) := by ac_rfl
    rw [hm] at heq
    omega
  have hmod8 : (n - sq t1) % 8 = (D * sq v1) % 8 := congrArg (· % 8) heq1
  rw [Int.sub_emod, Int.mul_emod D (sq v1) 8, hn, hD] at hmod8
  have ht1s := sq_emod_8 t1
  have hv1s := sq_emod_8 v1
  have hboth : sq t1 % 8 = 1 ∧ sq v1 % 8 = 0 := by
    rcases ht1s with ht0 | ht1 | ht4 <;> rcases hv1s with hv0 | hv1 | hv4
    · rw [ht0, hv0] at hmod8; omega
    · rw [ht0, hv1] at hmod8; omega
    · rw [ht0, hv4] at hmod8; omega
    · exact ⟨ht1, hv0⟩
    · rw [ht1, hv1] at hmod8; omega
    · rw [ht1, hv4] at hmod8; omega
    · rw [ht4, hv0] at hmod8; omega
    · rw [ht4, hv1] at hmod8; omega
    · rw [ht4, hv4] at hmod8; omega
  have hv1_4 : v1 % 4 = 0 := sq_emod_8_eq_0 v1 hboth.2
  have ht1_odd : t1 % 2 = 1 := sq_emod_8_eq_1 t1 hboth.1
  exact ⟨by omega, by omega⟩

/-- Core Weber-8 Mod-16 Theorem: for ALL `n, t, D, v : Int`, if `n ≡ 1 (mod 16)`, `D ≡ 7 (mod 8)`,
    and `4 n - t^2 = D v^2`, then `16 | (n + 1 - t)` OR `16 | (n + 1 + t)`. -/
theorem weber8_mod16_divisibility (n t D v : Int)
    (hn : n % 16 = 1) (hD : D % 8 = 7) (heq : 4 * n - sq t = D * sq v) :
    (n + 1 - t) % 16 = 0 ∨ (n + 1 + t) % 16 = 0 := by
  have hn8 : n % 8 = 1 := by omega
  have ⟨hv8, ht4⟩ := weber8_div8_v_and_t_mod4 n t D v hn8 hD heq
  let t1 := t / 2
  let v2 := v / 8
  have ht_eq : t = 2 * t1 := by omega
  have hv_eq : v = 8 * v2 := by omega
  have hsqv : sq v = 64 * sq v2 := by rw [hv_eq, sq_mul]; rfl
  have ht1_sq : sq t1 = n - 16 * (D * sq v2) := by
    rw [ht_eq, sq_two_mul, hsqv] at heq
    have hm : D * (64 * sq v2) = 4 * (16 * (D * sq v2)) := by
      change D * ((4 * 16) * sq v2) = 4 * (16 * (D * sq v2)); ac_rfl
    rw [hm] at heq
    omega
  have ht1_mod16 : sq t1 % 16 = 1 := by omega
  have ht1_mod8 : t1 % 8 = 1 ∨ t1 % 8 = 7 := sq_emod_16_eq_1 t1 ht1_mod16
  rcases ht1_mod8 with h1 | h7
  · left; omega
  · right; omega

/-- Full twist congruence split: one of `M_±` is `0 (mod 16)` and its quadratic twist is `4 (mod 16)`. -/
theorem weber8_twist_other_mod16 (n t D v : Int)
    (hn : n % 16 = 1) (hD : D % 8 = 7) (heq : 4 * n - sq t = D * sq v) :
    ((n + 1 - t) % 16 = 0 ∧ (n + 1 + t) % 16 = 4) ∨
    ((n + 1 + t) % 16 = 0 ∧ (n + 1 - t) % 16 = 4) := by
  have h := weber8_mod16_divisibility n t D v hn hD heq
  rcases h with h1 | h2
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h2, by omega⟩

/-- Product divisibility by 64: `64 | M_- * M_+` unconditionally under Weber-8 hypotheses. -/
theorem weber8_product_div64 (n t D v : Int)
    (hn : n % 16 = 1) (hD : D % 8 = 7) (heq : 4 * n - sq t = D * sq v) :
    ((n + 1 - t) * (n + 1 + t)) % 64 = 0 := by
  have h := weber8_twist_other_mod16 n t D v hn hD heq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hq1 : n + 1 - t = 16 * ((n + 1 - t) / 16) := by omega
    have hq2 : n + 1 + t = 4 * ((n + 1 + t) / 4) := by omega
    have hprod : (n + 1 - t) * (n + 1 + t) = 64 * (((n + 1 - t) / 16) * ((n + 1 + t) / 4)) := by
      conv => lhs; rw [hq1, hq2]
      change 16 * ((n + 1 - t) / 16) * (4 * ((n + 1 + t) / 4)) =
             (16 * 4) * (((n + 1 - t) / 16) * ((n + 1 + t) / 4))
      ac_rfl
    rw [hprod]; omega
  · have hq1 : n + 1 + t = 16 * ((n + 1 + t) / 16) := by omega
    have hq2 : n + 1 - t = 4 * ((n + 1 - t) / 4) := by omega
    have hprod : (n + 1 - t) * (n + 1 + t) = 64 * (((n + 1 - t) / 4) * ((n + 1 + t) / 16)) := by
      conv => lhs; rw [hq1, hq2]
      change 4 * ((n + 1 - t) / 4) * (16 * ((n + 1 + t) / 16)) =
             (4 * 16) * (((n + 1 - t) / 4) * ((n + 1 + t) / 16))
      ac_rfl
    rw [hprod]; omega

/-- Mod-64 refinement (even `v/8`): if `n ≡ 1 (mod 64)`, `D ≡ 7 (mod 8)`, and `16 | v`,
    then `64 | M_-` OR `64 | M_+`. -/
theorem weber8_mod64_v_div16 (n t D v : Int)
    (hn : n % 64 = 1) (hD : D % 8 = 7) (hv16 : v % 16 = 0) (heq : 4 * n - sq t = D * sq v) :
    (n + 1 - t) % 64 = 0 ∨ (n + 1 + t) % 64 = 0 := by
  have hn8 : n % 8 = 1 := by omega
  have ⟨_, ht4⟩ := weber8_div8_v_and_t_mod4 n t D v hn8 hD heq
  let t1 := t / 2
  let v3 := v / 16
  have ht_eq : t = 2 * t1 := by omega
  have hv_eq : v = 16 * v3 := by omega
  have hsqv : sq v = 256 * sq v3 := by rw [hv_eq, sq_mul]; rfl
  have ht1_sq : sq t1 = n - 64 * (D * sq v3) := by
    rw [ht_eq, sq_two_mul, hsqv] at heq
    have hm : D * (256 * sq v3) = 4 * (64 * (D * sq v3)) := by
      change D * ((4 * 64) * sq v3) = 4 * (64 * (D * sq v3)); ac_rfl
    rw [hm] at heq
    omega
  have ht1_mod64 : sq t1 % 64 = 1 := by omega
  have ht1_mod32 : t1 % 32 = 1 ∨ t1 % 32 = 31 := sq_emod_64_eq_1 t1 ht1_mod64
  rcases ht1_mod32 with h1 | h31
  · left; omega
  · right; omega

/-- Mod-64 refinement (odd `v/8`): if `n ≡ 1 (mod 64)`, `D ≡ 7 (mod 8)`, and `v ≡ 8 (mod 16)`,
    then exact 2-adic valuation is `v_2(M_±) = 4` (`M_± ≡ 16 (mod 32)`, never divisible by 32). -/
theorem weber8_mod64_v_mod16_eq8_exact_v2 (n t D v : Int)
    (hn : n % 64 = 1) (hD : D % 8 = 7) (hv8 : v % 16 = 8) (heq : 4 * n - sq t = D * sq v) :
    ((n + 1 - t) % 32 = 16 ∧ (n + 1 + t) % 16 = 4) ∨
    ((n + 1 + t) % 32 = 16 ∧ (n + 1 - t) % 16 = 4) := by
  have hn8 : n % 8 = 1 := by omega
  have ⟨_, ht4⟩ := weber8_div8_v_and_t_mod4 n t D v hn8 hD heq
  let t1 := t / 2
  let v2 := v / 8
  have ht_eq : t = 2 * t1 := by omega
  have hv_eq : v = 8 * v2 := by omega
  have hv2_odd : v2 % 2 = 1 := by omega
  have hsqv : sq v = 64 * sq v2 := by rw [hv_eq, sq_mul]; rfl
  have ht1_sq : sq t1 = n - 16 * (D * sq v2) := by
    rw [ht_eq, sq_two_mul, hsqv] at heq
    have hm : D * (64 * sq v2) = 4 * (16 * (D * sq v2)) := by
      change D * ((4 * 16) * sq v2) = 4 * (16 * (D * sq v2)); ac_rfl
    rw [hm] at heq
    omega
  have hv2_sq4 : sq v2 % 4 = 1 := by
    rw [sq_emod]
    have hr : v2 % 4 = 1 ∨ v2 % 4 = 3 := by omega
    rcases hr with h | h <;> rw [h] <;> omega
  have hD4 : D % 4 = 3 := by omega
  have hDv2_mod4 : (D * sq v2) % 4 = 3 := by
    rw [Int.mul_emod, hD4, hv2_sq4]; omega
  have h16Dv2 : (16 * (D * sq v2)) % 64 = 48 := by
    have hq : D * sq v2 = 4 * ((D * sq v2) / 4) + 3 := by omega
    have hmul : 16 * (D * sq v2) = 64 * ((D * sq v2) / 4) + 48 := by omega
    omega
  have ht1_mod64 : sq t1 % 64 = 17 := by omega
  have ht1_mod16 : t1 % 16 = 7 ∨ t1 % 16 = 9 := sq_emod_64_eq_17 t1 ht1_mod64
  rcases ht1_mod16 with h7 | h9
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

/-- Sharpness negative control (`R5`): relaxing `D ≡ 7 (mod 8)` to `D ≡ 3 (mod 8)` breaks
    `16 | M_±` completely (`n = 1, t = 1, D = 3, v = 1` gives odd `M_- = 1, M_+ = 3`). -/
theorem weber8_sharpness_D_mod8_eq3 :
    ∃ n t D v : Int, n % 64 = 1 ∧ D % 8 = 3 ∧ 4 * n - sq t = D * sq v ∧
      (n + 1 - t) % 16 ≠ 0 ∧ (n + 1 + t) % 16 ≠ 0 :=
  ⟨1, 1, 3, 1, by omega, by omega, rfl, by omega, by omega⟩

/-- Cleared-denominator multi-base cross-hazard monotonicity: `(K1 - 1) * (2 K2) ≤ (K2 - 1) * (2 K1)`,
    encoding `(K1 - 1) / (2 K1) ≤ (K2 - 1) / (2 K2)` for `1 ≤ K1 ≤ K2` (`_h1` unused in the cleared form). -/
theorem multiBase_hazard_monotone (K1 K2 : Int) (_h1 : 1 ≤ K1) (h12 : K1 ≤ K2) :
    (K1 - 1) * (2 * K2) ≤ (K2 - 1) * (2 * K1) := by
  have hL : (K1 - 1) * (2 * K2) = 2 * (K1 * K2) - 2 * K2 := by
    rw [Int.sub_mul, Int.one_mul]
    have hm : K1 * (2 * K2) = 2 * (K1 * K2) := by ac_rfl
    omega
  have hR : (K2 - 1) * (2 * K1) = 2 * (K1 * K2) - 2 * K1 := by
    rw [Int.sub_mul, Int.one_mul]
    have hm : K2 * (2 * K1) = 2 * (K1 * K2) := by ac_rfl
    omega
  omega

/-- Cleared-denominator multi-base hazard ceiling: `0 ≤ 2 (K - 1) < 2 K`,
    encoding `(K - 1) / (2 K) < 1 / 2` for all `K ≥ 1`. -/
theorem multiBase_hazard_lt_half (K : Int) (hK : 1 ≤ K) :
    0 ≤ 2 * (K - 1) ∧ 2 * (K - 1) < 2 * K :=
  ⟨by omega, by omega⟩

/-- Cleared-denominator multi-base speedup threshold: for `K ≥ 3`, `K < 2 (K - 1)`,
    encoding `K / (2 (K - 1)) < 1` (strictly beats single-base). -/
theorem multiBase_speedup_strict (K : Int) (hK : 3 ≤ K) :
    K < 2 * (K - 1) := by omega

/-! ### Section 4: Universal Vieta Polynomial Factorization & Newton Power-Sum Identities -/

/-- Coefficient `k` of a formal polynomial (ascending list of coefficients; `0` past degree). -/
def polyCoeff : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

/-- Multiply a formal polynomial `p(X)` by the linear factor `(X - r)`. -/
def polyMulLin (r : Int) (p : List Int) : List Int :=
  let rec go (prev : Int) : List Int → List Int
    | [] => [prev]
    | c :: cs => (prev - r * c) :: go c cs
  go 0 p

/-- Construct the monic polynomial `∏_{r ∈ roots} (X - r)` in ascending coefficient order. -/
def polyFromRoots : List Int → List Int
  | [] => [1]
  | r :: rs => polyMulLin r (polyFromRoots rs)

/-- Elementary symmetric polynomial `e_k(roots)`. -/
def elemSym : Nat → List Int → Int
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, r :: rs => elemSym (k + 1) rs + r * elemSym k rs

/-- Integer power `x^k` via structural recursion on `k : Nat`. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * intPow x k

/-- Newton `k`-th power sum `p_k(roots) = ∑_{r ∈ roots} r^k`. -/
def powerSum (k : Nat) : List Int → Int
  | [] => 0
  | r :: rs => intPow r k + powerSum k rs

/-- Alternating sign `(-1)^j`. -/
def altSign (j : Nat) : Int :=
  if j % 2 = 0 then 1 else -1

private theorem elemSym_zero (L : List Int) : elemSym 0 L = 1 := by
  cases L <;> rfl

private theorem altSign_succ (j : Nat) : altSign (j + 1) = -altSign j := by
  unfold altSign
  split
  · split
    · omega
    · rfl
  · split
    · rfl
    · omega

private theorem polyMulLin_go_coeff_zero (r prev : Int) (p : List Int) :
    polyCoeff (polyMulLin.go r prev p) 0 = prev - r * polyCoeff p 0 := by
  cases p with
  | nil => change prev = prev - r * 0; rw [Int.mul_zero, Int.sub_zero]
  | cons c cs => rfl

private theorem polyMulLin_go_coeff_succ (r prev : Int) (p : List Int) (j : Nat) :
    polyCoeff (polyMulLin.go r prev p) (j + 1) = polyCoeff p j - r * polyCoeff p (j + 1) := by
  induction p generalizing prev j with
  | nil =>
    cases j with
    | zero => change (0 : Int) = 0 - r * 0; rw [Int.mul_zero, Int.sub_zero]
    | succ j' => change (0 : Int) = 0 - r * 0; rw [Int.mul_zero, Int.sub_zero]
  | cons c cs ih =>
    cases j with
    | zero => exact polyMulLin_go_coeff_zero r c cs
    | succ j' => exact ih c j'

theorem polyMulLin_coeff_zero (r : Int) (p : List Int) :
    polyCoeff (polyMulLin r p) 0 = 0 - r * polyCoeff p 0 :=
  polyMulLin_go_coeff_zero r 0 p

theorem polyMulLin_coeff_succ (r : Int) (p : List Int) (j : Nat) :
    polyCoeff (polyMulLin r p) (j + 1) = polyCoeff p j - r * polyCoeff p (j + 1) :=
  polyMulLin_go_coeff_succ r 0 p j

private theorem polyFromRoots_coeff_above (roots : List Int) (k : Nat) (hk : roots.length < k) :
    polyCoeff (polyFromRoots roots) k = 0 := by
  induction roots generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => rfl
      | succ j' => rfl
  | cons r rs ih =>
    change polyCoeff (polyMulLin r (polyFromRoots rs)) k = 0
    cases k with
    | zero => omega
    | succ j =>
      rw [polyMulLin_coeff_succ]
      have hj1 : rs.length < j := by change rs.length + 1 < j + 1 at hk; omega
      have hj2 : rs.length < j + 1 := by omega
      rw [ih j hj1, ih (j + 1) hj2, Int.mul_zero, Int.sub_zero]

private theorem elemSym_above (roots : List Int) (k : Nat) (hk : roots.length < k) :
    elemSym k roots = 0 := by
  induction roots generalizing k with
  | nil => cases k with | zero => omega | succ k' => rfl
  | cons x xs ih =>
    cases k with
    | zero => omega
    | succ k' =>
      change elemSym (k' + 1) xs + x * elemSym k' xs = 0
      have h1 := ih (k' + 1) (by change xs.length + 1 < k' + 1 at hk; omega)
      have h2 := ih k' (by change xs.length + 1 < k' + 1 at hk; omega)
      rw [h1, h2, Int.mul_zero, Int.add_zero]

/-- Universal Vieta's Theorem: for EVERY root list `roots : List Int` of length `m` and EVERY
    `j ≤ m`, the coefficient of `X^(m - j)` in `∏ (X - r)` equals `(-1)^j * e_j(roots)`. -/
theorem polyFromRoots_vieta_full (roots : List Int) (j : Nat) (hj : j ≤ roots.length) :
    polyCoeff (polyFromRoots roots) (roots.length - j) = altSign j * elemSym j roots := by
  induction roots generalizing j with
  | nil =>
    have hj0 : j = 0 := by change j ≤ 0 at hj; omega
    rw [hj0]; rfl
  | cons r rs ih =>
    change polyCoeff (polyMulLin r (polyFromRoots rs)) (rs.length + 1 - j) =
           altSign j * elemSym j (r :: rs)
    cases j with
    | zero =>
      have hsub : rs.length + 1 - 0 = rs.length + 1 := by omega
      rw [hsub, polyMulLin_coeff_succ]
      have habove : polyCoeff (polyFromRoots rs) (rs.length + 1) = 0 :=
        polyFromRoots_coeff_above rs (rs.length + 1) (by omega)
      have h0 := ih 0 (by omega)
      have hsub0 : rs.length - 0 = rs.length := by omega
      rw [hsub0] at h0
      rw [habove, Int.mul_zero, Int.sub_zero, h0, elemSym_zero, elemSym_zero]
    | succ j' =>
      have hsub1 : rs.length + 1 - (j' + 1) = rs.length - j' := by omega
      rw [hsub1]
      have hj' : j' ≤ rs.length := by change j' + 1 ≤ rs.length + 1 at hj; omega
      have h_ih2 := ih j' hj'
      by_cases hlt : j' < rs.length
      · have hpos : rs.length - j' = (rs.length - (j' + 1)) + 1 := by omega
        have h_ih1 := ih (j' + 1) (by omega)
        rw [hpos, polyMulLin_coeff_succ, ← hpos, h_ih1, h_ih2, altSign_succ]
        change (-altSign j') * elemSym (j' + 1) rs - r * (altSign j' * elemSym j' rs) =
               (-altSign j') * (elemSym (j' + 1) rs + r * elemSym j' rs)
        rw [Int.neg_mul, Int.neg_mul, Int.mul_add]
        have hm : r * (altSign j' * elemSym j' rs) = altSign j' * (r * elemSym j' rs) := by ac_rfl
        rw [hm]; omega
      · have hzero : rs.length - j' = 0 := by omega
        have h_e0 : elemSym (j' + 1) rs = 0 := elemSym_above rs (j' + 1) (by omega)
        rw [hzero, polyMulLin_coeff_zero, ← hzero, h_ih2, altSign_succ]
        change 0 - r * (altSign j' * elemSym j' rs) =
               (-altSign j') * (elemSym (j' + 1) rs + r * elemSym j' rs)
        rw [h_e0, Int.zero_add, Int.neg_mul]
        have hm : r * (altSign j' * elemSym j' rs) = altSign j' * (r * elemSym j' rs) := by ac_rfl
        rw [hm]; omega

/-- Universal Newton Identity #1: `p_1(roots) = e_1(roots)`. -/
theorem newton_p1 (roots : List Int) : powerSum 1 roots = elemSym 1 roots := by
  induction roots with
  | nil => rfl
  | cons r rs ih =>
    change r * 1 + powerSum 1 rs = elemSym 1 rs + r * elemSym 0 rs
    rw [elemSym_zero, Int.mul_one, ih, Int.add_comm]

/-- Universal Newton Identity #2: `p_2(roots) = e_1(roots)^2 - 2 e_2(roots)`. -/
theorem newton_p2 (roots : List Int) :
    powerSum 2 roots = sq (elemSym 1 roots) - 2 * elemSym 2 roots := by
  induction roots with
  | nil => rfl
  | cons r rs ih =>
    change r * (r * 1) + powerSum 2 rs =
           sq (elemSym 1 rs + r * elemSym 0 rs) - 2 * (elemSym 2 rs + r * elemSym 1 rs)
    rw [elemSym_zero, Int.mul_one, ih, sq_add, Int.mul_add]
    have h1 : 2 * elemSym 1 rs * r = 2 * (r * elemSym 1 rs) := by ac_rfl
    have h2 : r * r = sq r := rfl
    rw [h1, h2]; omega

/-- Universal Newton Identity #3: `p_3 = e_1^3 - 3 e_1 e_2 + 3 e_3`. -/
theorem newton_p3 (roots : List Int) :
    powerSum 3 roots =
      cube (elemSym 1 roots) - 3 * elemSym 1 roots * elemSym 2 roots + 3 * elemSym 3 roots := by
  induction roots with
  | nil => rfl
  | cons r rs ih =>
    let e1 := elemSym 1 rs
    let e2 := elemSym 2 rs
    let e3 := elemSym 3 rs
    change r * (r * (r * 1)) + powerSum 3 rs =
           cube (e1 + r * elemSym 0 rs) - 3 * (e1 + r * elemSym 0 rs) * (e2 + r * e1) + 3 * (e3 + r * e2)
    rw [elemSym_zero, Int.mul_one, ih]
    have hcube : cube (e1 + r) = cube e1 + 3 * sq e1 * r + 3 * e1 * sq r + cube r := by
      have hsq : cube (e1 + r) = sq (e1 + r) * (e1 + r) := rfl
      rw [hsq, sq_add, Int.mul_add (sq e1 + 2 * e1 * r + sq r) e1 r,
          Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have h1 : sq e1 * e1 = cube e1 := rfl
      have h2 : sq r * r = cube r := rfl
      have h3 : 2 * e1 * r * e1 = 2 * (sq e1 * r) := by change 2 * e1 * r * e1 = 2 * ((e1 * e1) * r); ac_rfl
      have h4 : sq r * e1 = e1 * sq r := Int.mul_comm _ _
      have h5 : 2 * e1 * r * r = 2 * (e1 * sq r) := by change 2 * e1 * r * r = 2 * (e1 * (r * r)); ac_rfl
      have h6 : 3 * sq e1 * r = 3 * (sq e1 * r) := Int.mul_assoc 3 _ _
      have h7 : 3 * e1 * sq r = 3 * (e1 * sq r) := Int.mul_assoc 3 _ _
      rw [h1, h2, h3, h4, h5, h6, h7]; omega
    have hmid : 3 * (e1 + r) * (e2 + r * e1) =
                3 * e1 * e2 + 3 * sq e1 * r + 3 * r * e2 + 3 * e1 * sq r := by
      rw [Int.mul_add 3 e1 r, Int.add_mul, Int.mul_add, Int.mul_add]
      have hA : 3 * e1 * (r * e1) = 3 * sq e1 * r := by change 3 * e1 * (r * e1) = 3 * (e1 * e1) * r; ac_rfl
      have hB : 3 * r * (r * e1) = 3 * e1 * sq r := by change 3 * r * (r * e1) = 3 * e1 * (r * r); ac_rfl
      rw [hA, hB]; omega
    have hr3 : r * (r * r) = cube r := by change r * (r * r) = r * r * r; ac_rfl
    have h3e3 : 3 * (e3 + r * e2) = 3 * e3 + 3 * r * e2 := by
      rw [Int.mul_add, ← Int.mul_assoc 3 r e2]
    rw [hr3, hcube, hmid, h3e3]
    change cube r + (cube e1 - 3 * e1 * e2 + 3 * e3) = _
    omega

/-- Universal shifted-root sum #1 (algebraic counterpart to `csc^2 = 1 + cot^2`): `∑ (r + 1) = len + ∑ r`. -/
theorem shifted_sum_p1 (roots : List Int) :
    powerSum 1 (roots.map (· + 1)) = (roots.length : Int) + powerSum 1 roots := by
  induction roots with
  | nil => rfl
  | cons r rs ih =>
    change (r + 1) * 1 + powerSum 1 (rs.map (· + 1)) =
           ((rs.length + 1 : Nat) : Int) + (r * 1 + powerSum 1 rs)
    rw [Int.mul_one, Int.mul_one, ih]; omega

/-- Universal shifted-root sum #2 (algebraic counterpart to `csc^4 = (1 + cot^2)^2`): `∑ (r + 1)^2 = len + 2 p_1 + p_2`. -/
theorem shifted_sum_p2 (roots : List Int) :
    powerSum 2 (roots.map (· + 1)) =
      (roots.length : Int) + 2 * powerSum 1 roots + powerSum 2 roots := by
  induction roots with
  | nil => rfl
  | cons r rs ih =>
    change (r + 1) * ((r + 1) * 1) + powerSum 2 (rs.map (· + 1)) =
           ((rs.length + 1 : Nat) : Int) + 2 * (r * 1 + powerSum 1 rs) + (r * (r * 1) + powerSum 2 rs)
    have h1 : (r + 1) * 1 = r + 1 := Int.mul_one (r + 1)
    have h2 : r * 1 = r := Int.mul_one r
    rw [h1, h2, ih]
    have hsq : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
      change sq (r + 1) = sq r + 2 * r + 1; rw [sq_add, Int.mul_one]; rfl
    rw [hsq]; omega

/-! ### Section 5: Cleared-Denominator Combinatorial Binomial Vieta/Newton Identities (Odd `n = 2 m + 1`) -/

/-- Exact Pascal binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_1 (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change choose n 0 + choose n 1 = n + 1
    rw [choose_zero, ih]; omega

theorem choose_2 (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (choose n 1 + choose n 2) = (n + 1) * n
    rw [Nat.mul_add, choose_1, ih]
    cases n with
    | zero => rfl
    | succ k =>
      change 2 * (k + 1) + (k + 1) * k = (k + 2) * (k + 1)
      have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
      have h2k : k + 2 = 2 + k := Nat.add_comm k 2
      rw [hcomm, h2k, Nat.add_mul]

theorem choose_3 (n : Nat) : 6 * choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 6 * (choose n 2 + choose n 3) = (n + 1) * n * (n - 1)
    rw [Nat.mul_add, ih]
    have h2 : 6 * choose n 2 = 3 * (2 * choose n 2) := by omega
    rw [h2, choose_2]
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        change 3 * ((j + 2) * (j + 1)) + (j + 2) * (j + 1) * j = (j + 3) * (j + 2) * (j + 1)
        have h1 : (j + 2) * (j + 1) * j = j * ((j + 2) * (j + 1)) := Nat.mul_comm _ _
        have h2' : (j + 3) * (j + 2) * (j + 1) = (3 + j) * ((j + 2) * (j + 1)) := by
          have : j + 3 = 3 + j := Nat.add_comm j 3
          rw [this, Nat.mul_assoc]
        rw [h1, h2', ← Nat.add_mul]

theorem choose_4 (n : Nat) : 24 * choose n 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 24 * (choose n 3 + choose n 4) = (n + 1) * n * (n - 1) * (n - 2)
    rw [Nat.mul_add, ih]
    have h3 : 24 * choose n 3 = 4 * (6 * choose n 3) := by omega
    rw [h3, choose_3]
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ i =>
          change 4 * ((i + 3) * (i + 2) * (i + 1)) + (i + 3) * (i + 2) * (i + 1) * i =
                 (i + 4) * (i + 3) * (i + 2) * (i + 1)
          let P := (i + 3) * (i + 2) * (i + 1)
          have h1 : P * i = i * P := Nat.mul_comm P i
          have h2 : (i + 4) * (i + 3) * (i + 2) * (i + 1) = (4 + i) * P := by
            have : i + 4 = 4 + i := Nat.add_comm i 4
            rw [this]
            change (4 + i) * (i + 3) * (i + 2) * (i + 1) = (4 + i) * ((i + 3) * (i + 2) * (i + 1))
            ac_rfl
          change 4 * P + P * i = (i + 4) * (i + 3) * (i + 2) * (i + 1)
          rw [h1, h2, ← Nat.add_mul]

theorem choose_5 (n : Nat) : 120 * choose n 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 120 * (choose n 4 + choose n 5) = (n + 1) * n * (n - 1) * (n - 2) * (n - 3)
    rw [Nat.mul_add, ih]
    have h4 : 120 * choose n 4 = 5 * (24 * choose n 4) := by omega
    rw [h4, choose_4]
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ l =>
            change 5 * ((l + 4) * (l + 3) * (l + 2) * (l + 1)) +
                   (l + 4) * (l + 3) * (l + 2) * (l + 1) * l =
                   (l + 5) * (l + 4) * (l + 3) * (l + 2) * (l + 1)
            let P := (l + 4) * (l + 3) * (l + 2) * (l + 1)
            have h1 : P * l = l * P := Nat.mul_comm P l
            have h2 : (l + 5) * (l + 4) * (l + 3) * (l + 2) * (l + 1) = (5 + l) * P := by
              have : l + 5 = 5 + l := Nat.add_comm l 5
              rw [this]
              change (5 + l) * (l + 4) * (l + 3) * (l + 2) * (l + 1) =
                     (5 + l) * ((l + 4) * (l + 3) * (l + 2) * (l + 1))
              ac_rfl
            change 5 * P + P * l = (l + 5) * (l + 4) * (l + 3) * (l + 2) * (l + 1)
            rw [h1, h2, ← Nat.add_mul]

/-- Exact `Int` cast of `6 * C(2m+1, 3)` for all `m : Nat` (cotangent Vieta `e_1`). -/
theorem cot_vieta_e1_exact (m : Nat) :
    let n : Int := 2 * (m : Int) + 1
    6 * (choose (2 * m + 1) 3 : Int) = n * ((n - 1) * (n - 2)) := by
  have hN := choose_3 (2 * m + 1)
  cases m with
  | zero => rfl
  | succ k =>
    have hcast : ((6 * choose (2 * (k + 1) + 1) 3 : Nat) : Int) =
                 (((2 * (k + 1) + 1) * (2 * (k + 1)) * (2 * k + 1) : Nat) : Int) :=
      congrArg Int.ofNat hN
    have hL : ((6 * choose (2 * (k + 1) + 1) 3 : Nat) : Int) = 6 * (choose (2 * (k + 1) + 1) 3 : Int) :=
      Int.natCast_mul 6 _
    have hR : (((2 * (k + 1) + 1) * (2 * (k + 1)) * (2 * k + 1) : Nat) : Int) =
              (2 * ((k + 1 : Nat) : Int) + 1) * (((2 * ((k + 1 : Nat) : Int) + 1) - 1) *
              ((2 * ((k + 1 : Nat) : Int) + 1) - 2)) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
      have ha : ((2 * (k + 1) + 1 : Nat) : Int) = 2 * ((k + 1 : Nat) : Int) + 1 := by omega
      have hb : ((2 * (k + 1) : Nat) : Int) = 2 * ((k + 1 : Nat) : Int) + 1 - 1 := by omega
      have hc : ((2 * k + 1 : Nat) : Int) = 2 * ((k + 1 : Nat) : Int) + 1 - 2 := by omega
      rw [ha, hb, hc]
    rw [hL, hR] at hcast
    exact hcast

/-- Cleared-denominator binomial identity corresponding to `∑_{k=1}^{n-1} cot^2(π k / n) = (n - 1)(n - 2)/3`:
    direct algebraic rewrite (`3 * (2 * e_1) = 6 * e_1`) of `cot_vieta_e1_exact` where `n * e_1 = C(n, 3)`.
    (Pure-`Init` Lean proves the universal binomial identity; the analytic `cot^2` root-placement bridge is verified numerically in `verify_jacobi_dft.py` §2.4.) -/
theorem cot_sq_full_sum_identity (m : Nat) :
    let n : Int := 2 * (m : Int) + 1
    3 * (2 * (choose (2 * m + 1) 3 : Int)) = n * ((n - 1) * (n - 2)) := by
  have h := cot_vieta_e1_exact m
  have h6 : 3 * (2 * (choose (2 * m + 1) 3 : Int)) = 6 * (choose (2 * m + 1) 3 : Int) := by
    rw [← Int.mul_assoc]; rfl
  change 3 * (2 * (choose (2 * m + 1) 3 : Int)) = _
  rw [h6]; exact h

/-- Cleared-denominator combinatorial binomial Vieta identity for ALL `m : Nat` (`n = 2 m + 1`):
    `6 * (m * n + C(n, 3)) = n * (n^2 - 1)`, encoding the closed form `(n^2 - 1) / 3`
    corresponding to `∑_{k=1}^{n-1} csc^2(π k / n)` via `csc^2 = 1 + cot^2`.
    (The analytic trigonometric root-placement bridge is verified numerically in `verify_jacobi_dft.py` §2.4.) -/
theorem csc_sq_vieta_exact (m : Nat) :
    let n : Int := 2 * (m : Int) + 1
    6 * ((m : Int) * n + (choose (2 * m + 1) 3 : Int)) = n * (sq n - 1) := by
  have h := cot_vieta_e1_exact m
  let n : Int := 2 * (m : Int) + 1
  have hm : 6 * (m : Int) = 3 * (n - 1) := by omega
  have h1 : 6 * ((m : Int) * n + (choose (2 * m + 1) 3 : Int)) =
            n * (3 * (n - 1)) + 6 * (choose (2 * m + 1) 3 : Int) := by
    rw [Int.mul_add, ← Int.mul_assoc 6 (m : Int) n, hm, Int.mul_comm (3 * (n - 1)) n]
  have h2 : 3 * (n - 1) + (n - 1) * (n - 2) = sq n - 1 := by
    have hmul : (n - 1) * (n - 2) = sq n - 3 * n + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      change sq n - n * 2 - (n - 2) = sq n - 3 * n + 2
      have : n * 2 = 2 * n := Int.mul_comm n 2
      omega
    omega
  change 6 * ((m : Int) * n + (choose (2 * m + 1) 3 : Int)) = n * (sq n - 1)
  rw [h1, h, ← Int.mul_add, h2]

/-- Exact `Int` cast of `120 * C(2m+1, 5)` for all `m : Nat` (cotangent Vieta `e_2`). -/
theorem cot_vieta_e2_exact (m : Nat) :
    let n : Int := 2 * (m : Int) + 1
    120 * (choose (2 * m + 1) 5 : Int) = n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by
  have hN := choose_5 (2 * m + 1)
  cases m with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ j =>
      have hcast : ((120 * choose (2 * (j + 2) + 1) 5 : Nat) : Int) =
                   (((2 * (j + 2) + 1) * (2 * (j + 2)) * (2 * j + 3) * (2 * j + 2) * (2 * j + 1) : Nat) : Int) :=
        congrArg Int.ofNat hN
      have hL : ((120 * choose (2 * (j + 2) + 1) 5 : Nat) : Int) = 120 * (choose (2 * (j + 2) + 1) 5 : Int) :=
        Int.natCast_mul 120 _
      let n : Int := 2 * ((j + 2 : Nat) : Int) + 1
      have hR : (((2 * (j + 2) + 1) * (2 * (j + 2)) * (2 * j + 3) * (2 * j + 2) * (2 * j + 1) : Nat) : Int) =
                n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
        have h0 : ((2 * (j + 2) + 1 : Nat) : Int) = n := by omega
        have h1 : ((2 * (j + 2) : Nat) : Int) = n - 1 := by omega
        have h2 : ((2 * j + 3 : Nat) : Int) = n - 2 := by omega
        have h3 : ((2 * j + 2 : Nat) : Int) = n - 3 := by omega
        have h4 : ((2 * j + 1 : Nat) : Int) = n - 4 := by omega
        rw [h0, h1, h2, h3, h4]; ac_rfl
      rw [hL, hR] at hcast
      exact hcast

/-- Cleared-denominator combinatorial Newton-Vieta binomial identity for ALL `m : Nat` (`n = 2 m + 1`):
    `90 * (C(n,3)^2 - 2 n C(n,5)) = n^2 (n - 1)(n - 2)(n^2 + 3 n - 13)`,
    encoding the half-sum closed form corresponding to `cot^4(π k / n)`. -/
theorem cot_pow4_newton_exact (m : Nat) :
    let n : Int := 2 * (m : Int) + 1
    let c3 : Int := (choose (2 * m + 1) 3 : Int)
    let c5 : Int := (choose (2 * m + 1) 5 : Int)
    90 * (sq c3 - 2 * n * c5) = sq n * (n - 1) * (n - 2) * (sq n + 3 * n - 13) := by
  let n : Int := 2 * (m : Int) + 1
  let c3 : Int := (choose (2 * m + 1) 3 : Int)
  let c5 : Int := (choose (2 * m + 1) 5 : Int)
  have h1 : 6 * c3 = n * ((n - 1) * (n - 2)) := cot_vieta_e1_exact m
  have h2 : 120 * c5 = n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := cot_vieta_e2_exact m
  have hsq : 36 * sq c3 = sq n * (sq (n - 1) * sq (n - 2)) := by
    have h6sq : sq (6 * c3) = 36 * sq c3 := by rw [sq_mul]; rfl
    rw [← h6sq, h1, sq_mul, sq_mul]
  have hlin : 120 * (n * c5) = sq n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by
    have hm : 120 * (n * c5) = n * (120 * c5) := by ac_rfl
    rw [hm, h2]; change n * (n * _) = (n * n) * _; ac_rfl
  have hpoly : 5 * (n - 1) * (n - 2) - 3 * (n - 3) * (n - 4) = 2 * (sq n + 3 * n - 13) := by
    have ha : (n - 1) * (n - 2) = sq n - 3 * n + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have : n * 2 = 2 * n := Int.mul_comm n 2; change sq n - n * 2 - (n - 2) = _; omega
    have hb : (n - 3) * (n - 4) = sq n - 7 * n + 12 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h3 : 3 * n = n * 3 := Int.mul_comm 3 n
      have h4 : n * 4 = 4 * n := Int.mul_comm n 4
      change sq n - n * 4 - (3 * n - 12) = _; omega
    rw [Int.mul_assoc 5, ha, Int.mul_assoc 3, hb]; omega
  have h2x : 2 * (90 * (sq c3 - 2 * n * c5)) =
             2 * (sq n * (n - 1) * (n - 2) * (sq n + 3 * n - 13)) := by
    have hL : 2 * (90 * (sq c3 - 2 * n * c5)) = 5 * (36 * sq c3) - 3 * (120 * (n * c5)) := by
      rw [Int.mul_sub, Int.mul_sub]
      have hA : 2 * (90 * sq c3) = 5 * (36 * sq c3) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
      have hB : 2 * (90 * (2 * n * c5)) = 3 * (120 * (n * c5)) := by
        have hx : 2 * (90 * (2 * n * c5)) = (2 * 90 * 2) * (n * c5) := by ac_rfl
        have hy : 3 * (120 * (n * c5)) = (3 * 120) * (n * c5) := by ac_rfl
        rw [hx, hy]; rfl
      rw [hA, hB]
    rw [hL, hsq, hlin]
    have hF1 : 5 * (sq n * (sq (n - 1) * sq (n - 2))) =
               (sq n * (n - 1) * (n - 2)) * (5 * (n - 1) * (n - 2)) := by
      change 5 * (sq n * (((n - 1) * (n - 1)) * ((n - 2) * (n - 2)))) =
             (sq n * (n - 1) * (n - 2)) * (5 * (n - 1) * (n - 2))
      ac_rfl
    have hF2 : 3 * (sq n * ((n - 1) * (n - 2) * (n - 3) * (n - 4))) =
               (sq n * (n - 1) * (n - 2)) * (3 * (n - 3) * (n - 4)) := by ac_rfl
    rw [hF1, hF2, ← Int.mul_sub, hpoly]; ac_rfl
  change 90 * (sq c3 - 2 * n * c5) = sq n * (n - 1) * (n - 2) * (sq n + 3 * n - 13)
  omega

/-- Cleared-denominator combinatorial Newton-Vieta binomial identity for ALL `m : Nat` (`n = 2 m + 1`):
    `90 * (m * n^2 + 2 n C(n,3) + (C(n,3)^2 - 2 n C(n,5))) = n^2 (n^2 - 1)(n^2 + 11)`,
    encoding the closed form `(n^2 - 1)(n^2 + 11) / 45` corresponding to `∑_{k=1}^{n-1} csc^4(π k / n)`.
    (The analytic trigonometric root-placement bridge is verified numerically in `verify_jacobi_dft.py` §2.4.) -/
theorem csc_pow4_newton_exact (m : Nat) :
    let n : Int := 2 * (m : Int) + 1
    let c3 : Int := (choose (2 * m + 1) 3 : Int)
    let c5 : Int := (choose (2 * m + 1) 5 : Int)
    90 * ((m : Int) * sq n + 2 * n * c3 + (sq c3 - 2 * n * c5)) =
      sq n * (sq n - 1) * (sq n + 11) := by
  let n : Int := 2 * (m : Int) + 1
  let c3 : Int := (choose (2 * m + 1) 3 : Int)
  let c5 : Int := (choose (2 * m + 1) 5 : Int)
  have h1 : 6 * c3 = n * ((n - 1) * (n - 2)) := cot_vieta_e1_exact m
  have h4 : 90 * (sq c3 - 2 * n * c5) = sq n * (n - 1) * (n - 2) * (sq n + 3 * n - 13) :=
    cot_pow4_newton_exact m
  have hm : 90 * (m : Int) = 45 * (n - 1) := by omega
  have hterm1 : 90 * ((m : Int) * sq n) = sq n * (45 * (n - 1)) := by
    rw [← Int.mul_assoc 90 (m : Int) (sq n), hm, Int.mul_comm]
  have hterm2 : 90 * (2 * n * c3) = sq n * (30 * (n - 1) * (n - 2)) := by
    have hsplit : 90 * (2 * n * c3) = 30 * n * (6 * c3) := by
      have hc : (90 : Int) * 2 = 30 * 6 := rfl
      have ha : 90 * (2 * n * c3) = (90 * 2) * (n * c3) := by ac_rfl
      have hb : 30 * n * (6 * c3) = (30 * 6) * (n * c3) := by ac_rfl
      rw [ha, hb, hc]
    rw [hsplit, h1]
    change 30 * n * (n * ((n - 1) * (n - 2))) = (n * n) * (30 * (n - 1) * (n - 2))
    ac_rfl
  have hterm3 : sq n * (n - 1) * (n - 2) * (sq n + 3 * n - 13) =
                sq n * ((n - 1) * (n - 2) * (sq n + 3 * n - 13)) := by ac_rfl
  have hpoly : 45 * (n - 1) + 30 * (n - 1) * (n - 2) + (n - 1) * (n - 2) * (sq n + 3 * n - 13) =
               (sq n - 1) * (sq n + 11) := by
    have ha : (n - 1) * (n - 2) = sq n - 3 * n + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have : n * 2 = 2 * n := Int.mul_comm n 2; change sq n - n * 2 - (n - 2) = _; omega
    have hb : (n - 2) * (sq n + 3 * n - 13) = cube n + sq n - 19 * n + 26 := by
      rw [Int.sub_mul, Int.mul_sub n (sq n + 3 * n) 13, Int.mul_add n (sq n) (3 * n),
          Int.mul_sub 2 (sq n + 3 * n) 13, Int.mul_add 2 (sq n) (3 * n)]
      have h1' : n * sq n = cube n := by change n * (n * n) = n * n * n; ac_rfl
      have h2' : n * (3 * n) = 3 * sq n := by change n * (3 * n) = 3 * (n * n); ac_rfl
      have h3' : n * 13 = 13 * n := Int.mul_comm n 13
      have h4' : 2 * (3 * n) = 6 * n := by omega
      rw [h1', h2', h3', h4']; omega
    have hc : (n - 1) * (cube n + sq n - 19 * n + 26) = pow4 n - 20 * sq n + 45 * n - 26 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_add n, Int.mul_sub n, Int.mul_add n]
      have h1' : n * cube n = pow4 n := by
        change n * (n * n * n) = (n * n) * (n * n); ac_rfl
      have h2' : n * sq n = cube n := by change n * (n * n) = n * n * n; ac_rfl
      have h3' : n * (19 * n) = 19 * sq n := by change n * (19 * n) = 19 * (n * n); ac_rfl
      have h4' : n * 26 = 26 * n := Int.mul_comm n 26
      rw [h1', h2', h3', h4']; omega
    have hrhs : (sq n - 1) * (sq n + 11) = pow4 n + 10 * sq n - 11 := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul]
      have h1' : sq n * sq n = pow4 n := rfl
      have h2' : sq n * 11 = 11 * sq n := Int.mul_comm _ _
      rw [h1', h2']; omega
    rw [Int.mul_assoc 30 (n - 1) (n - 2), Int.mul_assoc (n - 1) (n - 2), hb, hc, ha, hrhs]
    omega
  change 90 * ((m : Int) * sq n + 2 * n * c3 + (sq c3 - 2 * n * c5)) =
         sq n * (sq n - 1) * (sq n + 11)
  rw [Int.mul_add, Int.mul_add, hterm1, hterm2, h4, hterm3, ← Int.mul_add, ← Int.mul_add, hpoly,
      Int.mul_assoc (sq n)]

/-! ### Section 6: Odd Dirichlet Character Sums & Generalized Bernoulli `B_{3, χ}` Identities -/

/-- Sum over `a = 1, ..., k` of `f a`. -/
def sumPos : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumPos k f + f (k + 1)

/-- Sum over `a = 1, ..., p - 1` of `f a`. -/
def sumModP (p : Nat) (f : Nat → Int) : Int :=
  sumPos (p - 1) f

theorem sumPos_add (k : Nat) (f g : Nat → Int) :
    sumPos k (fun a => f a + g a) = sumPos k f + sumPos k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumPos k (fun a => f a + g a) + (f (k + 1) + g (k + 1)) =
           (sumPos k f + f (k + 1)) + (sumPos k g + g (k + 1))
    rw [ih]; omega

theorem sumPos_sub (k : Nat) (f g : Nat → Int) :
    sumPos k (fun a => f a - g a) = sumPos k f - sumPos k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumPos k (fun a => f a - g a) + (f (k + 1) - g (k + 1)) =
           (sumPos k f + f (k + 1)) - (sumPos k g + g (k + 1))
    rw [ih]; omega

theorem sumPos_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    sumPos k (fun a => c * f a) = c * sumPos k f := by
  induction k with
  | zero => change (0 : Int) = c * 0; rw [Int.mul_zero]
  | succ k ih => change sumPos k _ + c * f (k + 1) = c * (sumPos k f + f (k + 1)); rw [ih, Int.mul_add]

theorem sumPos_congr (k : Nat) (f g : Nat → Int) (h : ∀ a, 1 ≤ a → a ≤ k → f a = g a) :
    sumPos k f = sumPos k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change sumPos k f + f (k + 1) = sumPos k g + g (k + 1)
    rw [ih (fun a ha1 ha2 => h a ha1 (by omega)), h (k + 1) (by omega) (by omega)]

private theorem sumPos_shift_split (m n : Nat) (f : Nat → Int) :
    sumPos (m + n) f = sumPos m f + sumPos n (fun j => f (m + j)) := by
  induction n with
  | zero => change sumPos m f = sumPos m f + 0; rw [Int.add_zero]
  | succ n ih =>
    change sumPos (m + n) f + f (m + n + 1) = sumPos m f + (sumPos n _ + f (m + (n + 1)))
    rw [ih, Nat.add_assoc]; omega

/-- Index-reversal invariance: `∑_{a=1}^{k} f(k + 1 - a) = ∑_{a=1}^{k} f(a)`. -/
theorem sumPos_rev (k : Nat) (f : Nat → Int) :
    sumPos k (fun a => f (k + 1 - a)) = sumPos k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit := sumPos_shift_split 1 k (fun a => f (k + 2 - a))
    have hcomm : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [hcomm] at hsplit
    rw [hsplit]
    have hfirst : sumPos 1 (fun a => f (k + 2 - a)) = f (k + 1) := by
      change 0 + f (k + 2 - 1) = f (k + 1)
      have hidx : k + 2 - 1 = k + 1 := by omega
      rw [Int.zero_add, hidx]
    have hrest : sumPos k (fun j => f (k + 2 - (1 + j))) = sumPos k (fun j => f (k + 1 - j)) :=
      sumPos_congr k _ _ (fun a _ _ => by congr 1; omega)
    rw [hfirst, hrest, ih]
    change f (k + 1) + sumPos k f = sumPos k f + f (k + 1)
    exact Int.add_comm _ _

/-- Universal odd character sum `S_0 = ∑_{a=1}^{p-1} χ(a) = 0`. -/
theorem oddChar_S0_eq_zero (p : Nat) (hp : 1 ≤ p) (χ : Nat → Int)
    (hodd : ∀ a, 1 ≤ a → a < p → χ (p - a) = -χ a) :
    sumModP p χ = 0 := by
  unfold sumModP
  have hrev := sumPos_rev (p - 1) χ
  have hneg : sumPos (p - 1) (fun a => χ (p - 1 + 1 - a)) = -sumPos (p - 1) χ := by
    have h1 : sumPos (p - 1) (fun a => χ (p - 1 + 1 - a)) = sumPos (p - 1) (fun a => (-1) * χ a) :=
      sumPos_congr (p - 1) _ _ (fun a ha1 ha2 => by
        have hp1 : p - 1 + 1 - a = p - a := by omega
        rw [hp1, hodd a ha1 (by omega), Int.neg_mul, Int.one_mul])
    rw [h1, sumPos_mul_left, Int.neg_mul, Int.one_mul]
  omega

/-- Universal odd character quadratic-moment identity `S_2 = p * S_1`. -/
theorem oddChar_S2_eq_p_S1 (p : Nat) (hp : 1 ≤ p) (χ : Nat → Int)
    (hodd : ∀ a, 1 ≤ a → a < p → χ (p - a) = -χ a) :
    sumModP p (fun a => χ a * sq (a : Int)) = (p : Int) * sumModP p (fun a => χ a * (a : Int)) := by
  unfold sumModP
  let k := p - 1
  have hS0 : sumPos k χ = 0 := oddChar_S0_eq_zero p hp χ hodd
  have hrev := sumPos_rev k (fun a => χ a * sq (a : Int))
  have hstep : sumPos k (fun a => χ (k + 1 - a) * sq ((k + 1 - a : Nat) : Int)) =
               sumPos k (fun a => (-sq (p : Int)) * χ a + 2 * (p : Int) * (χ a * (a : Int)) - χ a * sq (a : Int)) := by
    apply sumPos_congr k
    intro a ha1 ha2
    have hp1 : k + 1 - a = p - a := by omega
    rw [hp1, hodd a ha1 (by omega)]
    have hcast : ((p - a : Nat) : Int) = (p : Int) - (a : Int) := by omega
    rw [hcast, sq_sub, Int.neg_mul, Int.mul_add, Int.mul_sub]
    have hm1 : χ a * sq (p : Int) = sq (p : Int) * χ a := Int.mul_comm _ _
    have hm2 : χ a * (2 * (p : Int) * (a : Int)) = 2 * (p : Int) * (χ a * (a : Int)) := by ac_rfl
    rw [hm1, hm2, Int.neg_mul]
    omega
  rw [hstep, sumPos_sub, sumPos_add, sumPos_mul_left, sumPos_mul_left, hS0, Int.mul_zero, Int.zero_add] at hrev
  have h2p : 2 * (p : Int) * sumPos k (fun a => χ a * (a : Int)) =
             2 * ((p : Int) * sumPos k (fun a => χ a * (a : Int))) := Int.mul_assoc 2 _ _
  rw [h2p] at hrev
  change sumPos k (fun a => χ a * sq (a : Int)) = (p : Int) * sumPos k (fun a => χ a * (a : Int))
  omega

/-- Universal generalized Bernoulli `B_{3, χ}` identity (cleared of `2 p^3`):
    `∑_{a=1}^{p-1} χ(a) (2 a^3 - 3 p a^2 + p^2 a) = 2 (S_3 - p^2 S_1)`. -/
theorem oddChar_B3_identity (p : Nat) (hp : 1 ≤ p) (χ : Nat → Int)
    (hodd : ∀ a, 1 ≤ a → a < p → χ (p - a) = -χ a) :
    sumModP p (fun a => χ a * (2 * cube (a : Int) - 3 * (p : Int) * sq (a : Int) + sq (p : Int) * (a : Int))) =
      2 * (sumModP p (fun a => χ a * cube (a : Int)) -
           sq (p : Int) * sumModP p (fun a => χ a * (a : Int))) := by
  have hS2 := oddChar_S2_eq_p_S1 p hp χ hodd
  unfold sumModP at *
  have hexp : sumPos (p - 1) (fun a => χ a * (2 * cube (a : Int) - 3 * (p : Int) * sq (a : Int) + sq (p : Int) * (a : Int))) =
              sumPos (p - 1) (fun a => 2 * (χ a * cube (a : Int)) - 3 * (p : Int) * (χ a * sq (a : Int)) + sq (p : Int) * (χ a * (a : Int))) := by
    apply sumPos_congr
    intro a _ _
    rw [Int.mul_add, Int.mul_sub]
    have h1 : χ a * (2 * cube (a : Int)) = 2 * (χ a * cube (a : Int)) := by ac_rfl
    have h2 : χ a * (3 * (p : Int) * sq (a : Int)) = 3 * (p : Int) * (χ a * sq (a : Int)) := by ac_rfl
    have h3 : χ a * (sq (p : Int) * (a : Int)) = sq (p : Int) * (χ a * (a : Int)) := by ac_rfl
    rw [h1, h2, h3]
  rw [hexp, sumPos_add, sumPos_sub, sumPos_mul_left, sumPos_mul_left, sumPos_mul_left, hS2]
  have hp2 : 3 * (p : Int) * ((p : Int) * sumPos (p - 1) (fun a => χ a * (a : Int))) =
             3 * (sq (p : Int) * sumPos (p - 1) (fun a => χ a * (a : Int))) := by
    change 3 * (p : Int) * ((p : Int) * _) = 3 * (((p : Int) * (p : Int)) * _); ac_rfl
  rw [hp2]; omega

/-- Universal mod-6 divisibility of `S_3(p) - p^2 S_1(p)` for EVERY `p` coprime to `6`
    (in particular every prime `p > 3`), holding for arbitrary `χ : Nat → Int` (without requiring oddness)
    and proving no factor of `3` remains in `2(S_3 - p^2 S_1)/(3 p^3)`. -/
theorem oddChar_B3_div6 (p : Nat) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) (χ : Nat → Int) :
    (sumModP p (fun a => χ a * cube (a : Int)) -
     sq (p : Int) * sumModP p (fun a => χ a * (a : Int))) % 6 = 0 := by
  unfold sumModP
  rw [← sumPos_mul_left, ← sumPos_sub]
  have hp2 : sq (p : Int) % 6 = 1 := sq_mod_6_coprime (p : Int) (by omega) (by omega)
  have hterm : ∀ k : Nat, sumPos k (fun a => χ a * cube (a : Int) - sq (p : Int) * (χ a * (a : Int))) % 6 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (sumPos k _ + (χ (k + 1) * cube ((k + 1 : Nat) : Int) -
              sq (p : Int) * (χ (k + 1) * ((k + 1 : Nat) : Int)))) % 6 = 0
      let a : Int := ((k + 1 : Nat) : Int)
      have hfac : χ (k + 1) * cube a - sq (p : Int) * (χ (k + 1) * a) =
                  χ (k + 1) * ((cube a - a) - (sq (p : Int) - 1) * a) := by
        rw [Int.mul_sub (χ (k + 1)), Int.mul_sub (χ (k + 1)), Int.sub_mul, Int.one_mul,
            Int.mul_sub (χ (k + 1))]
        have hm : χ (k + 1) * (sq (p : Int) * a) = sq (p : Int) * (χ (k + 1) * a) := by ac_rfl
        rw [hm]; omega
      rw [hfac, Int.add_emod, ih, Int.zero_add, Int.emod_emod, Int.mul_emod, Int.sub_emod,
          cube_sub_self_mod_6 a, Int.mul_emod (sq (p : Int) - 1) a 6]
      have hp1 : (sq (p : Int) - 1) % 6 = 0 := by omega
      rw [hp1, Int.zero_mul]
      have hz : ((0 : Int) - 0 % 6) % 6 = 0 := rfl
      rw [hz, Int.mul_zero]; rfl
  exact hterm (p - 1)

/-- Modular exponentiation `base^exp mod m` for exact Legendre symbols. -/
def powMod (base exp m : Nat) : Nat :=
  match exp with
  | 0 => 1 % m
  | e + 1 => (base * powMod base e m) % m

/-- Exact Legendre symbol `(a / p) ∈ {-1, 0, +1}` for odd prime `p`. -/
def legendreP (p a : Nat) : Int :=
  if a % p = 0 then 0
  else if powMod (a % p) ((p - 1) / 2) p = 1 then 1 else -1

/-- Concrete verified exact Dirichlet `L(3, χ_{-p})` integer numerators `S_3(p) - p^2 S_1(p)`
    and `S_1(p)` for `p ∈ {3, 7, 11, 19, 23}` (kernel-reduced, zero axioms). -/
theorem dirichlet_B3_witness_p3 :
    sumModP 3 (fun a => legendreP 3 a * (a : Int)) = -1 ∧
    sumModP 3 (fun a => legendreP 3 a * cube (a : Int)) - sq 3 * sumModP 3 (fun a => legendreP 3 a * (a : Int)) = 2 :=
  ⟨rfl, rfl⟩

theorem dirichlet_B3_witness_p7 :
    sumModP 7 (fun a => legendreP 7 a * (a : Int)) = -7 ∧
    sumModP 7 (fun a => legendreP 7 a * cube (a : Int)) - sq 7 * sumModP 7 (fun a => legendreP 7 a * (a : Int)) = 48 :=
  ⟨rfl, rfl⟩

theorem dirichlet_B3_witness_p11 :
    sumModP 11 (fun a => legendreP 11 a * (a : Int)) = -11 ∧
    sumModP 11 (fun a => legendreP 11 a * cube (a : Int)) - sq 11 * sumModP 11 (fun a => legendreP 11 a * (a : Int)) = 198 :=
  ⟨rfl, rfl⟩

theorem dirichlet_B3_witness_p19 :
    sumModP 19 (fun a => legendreP 19 a * (a : Int)) = -19 ∧
    sumModP 19 (fun a => legendreP 19 a * cube (a : Int)) - sq 19 * sumModP 19 (fun a => legendreP 19 a * (a : Int)) = 1254 :=
  ⟨rfl, rfl⟩

theorem dirichlet_B3_witness_p23 :
    sumModP 23 (fun a => legendreP 23 a * (a : Int)) = -69 ∧
    sumModP 23 (fun a => legendreP 23 a * cube (a : Int)) - sq 23 * sumModP 23 (fun a => legendreP 23 a * (a : Int)) = 3312 :=
  ⟨rfl, rfl⟩

end JacobiDoubling
