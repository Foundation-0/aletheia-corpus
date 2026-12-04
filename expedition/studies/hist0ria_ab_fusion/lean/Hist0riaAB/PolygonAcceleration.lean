/-
  Hist0riaAB/PolygonAcceleration.lean

  Phase-A -> Phase-B Pure-Init Lean 4.36.0 Lift (`bayt-al-hikma#26` x `#27` x `hist0ria#1` W05/W12).
  LITERAL ZERO AXIOMS (`[]`: zero Classical.choice, zero propext, zero Quot.sound,
  zero sorryAx, zero Lean.ofReduceBool).

  Contents:
    1. Liu Hui (263 CE) exact doubling recurrence, rationalized recurrence equivalence,
       universal `1/3` extrapolation cancellation identity (over `Int` & `QFrac`), and
       exact `263 CE` `625`-ths area identity (`35/625` vs `36/625` -> `314 4/25`).
    2. Seki Takakazu (1712) / Aitken `Delta^2` exact rational cancellation identity
       (universal elimination of geometric error `c * r^k` for any ratio `r != 1`,
       over cleared `Int` and `QFrac`) and exact `1/4`-ratio coincidence theorem with Liu Hui.
    3. al-Kashi (1424) doubling error-exponent crossover (`4^k` vs `16^k`, exact `k = 27`
       decimal jump `10^-17` -> `10^-35`, and sharp crossover proof: `k = 12` fails,
       `k = 13` beats raw `805,306,368`-gon).
    4. `hist0ria#1` W12 Sharaf al-Din al-Tusi (d. ~1213) cubic invariant
       `4 a^3 - 27 x^2 (a - x) = (3x - 2a)^2 (3x + a)`, universal maximum bound,
       depressed-cubic discriminant equivalence, and nonneg-root impossibility theorem.
-/

import Hist0riaAB.NineChaptersQ2

namespace Hist0riaAB

-- ============================================================================
-- 1. Liu Hui (263 CE) Exact Recurrence & `1/3` Extrapolation Identity
-- ============================================================================

/-- Universal cleared-by-4 Liu Hui polygon-doubling identity:
    if `4 g^2 + s_n^2 = 4 R^2`, then `4 * (s_n^2/4 + (R - g)^2) = 8 R (R - g)`. -/
theorem liu_hui_doubling_algebraic_identity (R s2 g : Int)
    (hg : 4 * (g * g) + s2 = 4 * (R * R)) :
    s2 + 4 * ((R - g) * (R - g)) = 8 * R * (R - g) := by
  have hid : s2 + 4 * ((R - g) * (R - g)) = (4 * (g * g) + s2 - 4 * (R * R)) + 8 * R * (R - g) := by
    let eR := ZExpr.var 0; let es := ZExpr.var 1; let eg := ZExpr.var 2
    exact zpoly_eq_of_znorm_eq [R, s2, g]
      (es + 4 * ((eR - eg) * (eR - eg)))
      ((4 * (eg * eg) + es - 4 * (eR * eR)) + 8 * eR * (eR - eg)) rfl
  rw [hid, hg, z_sub_eq_add_neg, z_add_right_neg, z_zero_add]

/-- Universal rationalized doubling identity (`bayt-al-hikma#27` zero-cancellation step):
    if `4 g^2 + s_n^2 = 4 R^2`, then `(2 R (R - g)) * (2 R + 2 g) = R * s_n^2`. -/
theorem liu_hui_rationalized_step_identity (R s2 g : Int)
    (hg : 4 * (g * g) + s2 = 4 * (R * R)) :
    (2 * R * (R - g)) * (2 * R + 2 * g) = R * s2 := by
  have hid : (2 * R * (R - g)) * (2 * R + 2 * g) =
      R * (4 * (R * R) - 4 * (g * g)) := by
    let eR := ZExpr.var 0; let eg := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [R, g]
      ((2 * eR * (eR - eg)) * (2 * eR + 2 * eg))
      (eR * (4 * (eR * eR) - 4 * (eg * eg))) rfl
  have hs2 : 4 * (R * R) - 4 * (g * g) = s2 := by
    rw [← hg]
    let ea := ZExpr.var 0; let eb := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [4 * (g * g), s2] ((ea + eb) - ea) eb rfl
  rw [hid, hs2]

/-- Universal Liu Hui `1/3` extrapolation algebraic identity over `Int`:
    on any `1/4`-decaying error sequence `b = L - 4e`, `c = L - e`, `3 c + (c - b) = 3 L`. -/
theorem liu_hui_one_third_elim_int (L e : Int) :
    let b := L - 4 * e
    let c := L - e
    3 * c + (c - b) = 3 * L := by
  let eL := ZExpr.var 0; let ee := ZExpr.var 1
  exact zpoly_eq_of_znorm_eq [L, e]
    (3 * (eL - ee) + ((eL - ee) - (eL - 4 * ee)))
    (3 * eL) rfl

/-- Exact `QFrac` Liu Hui `1/3` extrapolation rule: `c + (c - b) / 3`. -/
def liuHuiRuleQ (b c : QFrac) : QFrac :=
  QFrac.add c (QFrac.mul (QFrac.sub c b) ⟨1, 3, z_pos_ofNat_succ 2⟩)

private def liuHuiQFracPair : ZExpr × ZExpr :=
  let a := ZExpr.var 0; let b := ZExpr.var 1; let c := ZExpr.var 2; let d := ZExpr.var 3
  (((a * d + (-c) * b) * (((b * d) * (b * (1 * d))) * 3) +
    (((a * d + (-c) * b) * (b * (1 * d)) +
      (-(a * (1 * d) + (-(4 * c)) * b)) * (b * d)) * 1) * (b * d)) * b,
   a * ((b * d) * (((b * d) * (b * (1 * d))) * 3)))

/-- Universal `QFrac` Liu Hui `1/3` extrapolation cancellation identity:
    `liuHuiRuleQ (L - 4e) (L - e) == L` for ALL `L, e : QFrac`. -/
theorem liu_hui_one_third_elim_qfrac (L e : QFrac) :
    let b := QFrac.sub L (QFrac.mul (QFrac.ofInt 4) e)
    let c := QFrac.sub L e
    QFrac.eqv (liuHuiRuleQ b c) L :=
  zpoly_eq_of_znorm_eq [L.num, L.den, e.num, e.den] liuHuiQFracPair.1 liuHuiQFracPair.2 rfl

/-- Exact Liu Hui `263 CE` `625`-ths area arithmetic:
    `314 64/625 - 313 584/625 = 105/625`, `(1/3)(105/625) = 35/625`,
    `314 64/625 + 35/625 = 314.1584`, and `314 64/625 + 36/625 = 314 4/25 = 314.16`. -/
theorem liu_hui_263ce_area_35_vs_36 :
    let a96 : Int := 313 * 625 + 584
    let a192 : Int := 314 * 625 + 64
    a192 - a96 = 105 ∧
    105 = 3 * 35 ∧
    (a192 + 35) * 16 = 3141584 ∧
    (a192 + 36) * 4 = 31416 * 25 ∧
    (a192 + 36) = (314 * 25 + 4) * 25 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 2. Seki Takakazu (1712) / Aitken `Delta^2` Exact Rational Cancellation
-- ============================================================================

private def sekiIntDenPair : ZExpr × ZExpr :=
  let eL := ZExpr.var 0; let ee := ZExpr.var 1; let er := ZExpr.var 2; let ed := ZExpr.var 3
  let eA := ed * ed * eL - ed * ed * ee
  let eB := ed * ed * eL - ed * er * ee
  let eC := ed * ed * eL - er * er * ee
  ((eB - eA) - (eC - eB), ee * (ed - er) * (ed - er))

private def sekiIntNumPair : ZExpr × ZExpr :=
  let eL := ZExpr.var 0; let ee := ZExpr.var 1; let er := ZExpr.var 2; let ed := ZExpr.var 3
  let eA := ed * ed * eL - ed * ed * ee
  let eB := ed * ed * eL - ed * er * ee
  let eC := ed * ed * eL - er * er * ee
  let eDen := (eB - eA) - (eC - eB)
  (eB * eDen + (eB - eA) * (eC - eB), (ed * ed * eL) * eDen)

/-- Universal cleared-denominator Seki Takakazu / Aitken `Delta^2` cancellation identity:
    for ANY limit `L`, error scale `e`, and ratio `r / d`, on
    `A = d^2(L - e)`, `B = d^2 L - d r e`, `C = d^2 L - r^2 e`,
    the denominator `(B - A) - (C - B)` factors as `e * (d - r)^2` AND
    `B * denom + (B - A) * (C - B) = (d^2 * L) * denom` identically! -/
theorem seki_aitken_exact_elim_int (L e r d : Int) :
    let A := d * d * L - d * d * e
    let B := d * d * L - d * r * e
    let C := d * d * L - r * r * e
    let denom := (B - A) - (C - B)
    denom = e * (d - r) * (d - r) ∧
    B * denom + (B - A) * (C - B) = (d * d * L) * denom :=
  ⟨zpoly_eq_of_znorm_eq [L, e, r, d] sekiIntDenPair.1 sekiIntDenPair.2 rfl,
   zpoly_eq_of_znorm_eq [L, e, r, d] sekiIntNumPair.1 sekiIntNumPair.2 rfl⟩

/-- Non-vanishing of the Seki / Aitken `Delta^2` denominator whenever `e != 0` and `r != d`
    (i.e., geometric ratio `r / d != 1`). -/
theorem seki_aitken_denom_ne_zero (L e r d : Int) (he : e ≠ 0) (hrd : r ≠ d) :
    let A := d * d * L - d * d * e
    let B := d * d * L - d * r * e
    let C := d * d * L - r * r * e
    (B - A) - (C - B) ≠ 0 := by
  intro A B C h0
  have hfac := (seki_aitken_exact_elim_int L e r d).1
  change (B - A) - (C - B) = e * (d - r) * (d - r) at hfac
  rw [hfac] at h0
  rcases z_mul_eq_zero h0 with h1 | hdr
  · rcases z_mul_eq_zero h1 with he0 | hdr
    · exact he he0
    · apply hrd
      exact (z_eq_of_sub_eq_zero hdr).symm
  · apply hrd
    exact (z_eq_of_sub_eq_zero hdr).symm

private def sekiQDenPair : ZExpr × ZExpr :=
  let lN := ZExpr.var 0; let lD := ZExpr.var 1
  let eN := ZExpr.var 2; let eD := ZExpr.var 3
  let rN := ZExpr.var 4; let rD := ZExpr.var 5
  let qSubN (an ad bn bd : ZExpr) := an * bd + (-bn) * ad
  let qSubD (ad bd : ZExpr) := ad * bd
  let aN := qSubN lN lD eN eD; let aD := qSubD lD eD
  let bN := qSubN lN lD (rN * eN) (rD * eD); let bD := qSubD lD (rD * eD)
  let cN := qSubN lN lD ((rN * rN) * eN) ((rD * rD) * eD); let cD := qSubD lD ((rD * rD) * eD)
  let d1N := qSubN bN bD aN aD; let d1D := qSubD bD aD
  let d2N := qSubN cN cD bN bD; let d2D := qSubD cD bD
  (qSubN d1N d1D d2N d2D,
   eN * ((rD - rN) * (rD - rN)) *
     ((lD * lD) * (lD * lD) * (eD * eD * eD) * (rD * rD)))

private def sekiQD1Pair : ZExpr × ZExpr :=
  let lN := ZExpr.var 0; let lD := ZExpr.var 1
  let eN := ZExpr.var 2; let eD := ZExpr.var 3
  let rN := ZExpr.var 4; let rD := ZExpr.var 5
  let qSubN (an ad bn bd : ZExpr) := an * bd + (-bn) * ad
  let qSubD (ad bd : ZExpr) := ad * bd
  let aN := qSubN lN lD eN eD; let aD := qSubD lD eD
  let bN := qSubN lN lD (rN * eN) (rD * eD); let bD := qSubD lD (rD * eD)
  (qSubN bN bD aN aD, eN * (rD - rN) * (lD * lD * eD))

private def sekiQD2Pair : ZExpr × ZExpr :=
  let lN := ZExpr.var 0; let lD := ZExpr.var 1
  let eN := ZExpr.var 2; let eD := ZExpr.var 3
  let rN := ZExpr.var 4; let rD := ZExpr.var 5
  let qSubN (an ad bn bd : ZExpr) := an * bd + (-bn) * ad
  let qSubD (ad bd : ZExpr) := ad * bd
  let bN := qSubN lN lD (rN * eN) (rD * eD); let bD := qSubD lD (rD * eD)
  let cN := qSubN lN lD ((rN * rN) * eN) ((rD * rD) * eD); let cD := qSubD lD ((rD * rD) * eD)
  (qSubN cN cD bN bD, eN * rN * (rD - rN) * (lD * lD * eD * rD))

private def sekiQCorePair : ZExpr × ZExpr :=
  let lN := ZExpr.var 0; let lD := ZExpr.var 1
  let eN := ZExpr.var 2; let eD := ZExpr.var 3
  let rN := ZExpr.var 4; let rD := ZExpr.var 5
  (((lN * (rD * eD) + (-(rN * eN)) * lD) *
    (eN * ((rD - rN) * (rD - rN)) *
      ((lD * lD) * (lD * lD) * (eD * eD * eD) * (rD * rD))) +
    (eN * (rD - rN) * (lD * lD * eD) *
      (eN * rN * (rD - rN) * (lD * lD * eD * rD))) *
      (lD * (rD * eD))) * lD,
   (lN * (eN * ((rD - rN) * (rD - rN)) *
     ((lD * lD) * (lD * lD) * (eD * eD * eD) * (rD * rD)))) *
     (lD * (rD * eD)))

/-- Universal `QFrac` Seki / Aitken `Delta^2` exact cancellation theorem:
    for ANY `L, e, r : QFrac` with `e != 0` and `r != 1`,
    let `a = L - e`, `b = L - r*e`, `c = L - r^2*e`; then the cleared Seki equation
    `b * ((b - a) - (c - b)) + (b - a) * (c - b) == L * ((b - a) - (c - b))` holds AND
    the denominator `((b - a) - (c - b))` is strictly nonzero! -/
theorem seki_aitken_exact_elim_qfrac (L e r : QFrac) (he : e.num ≠ 0)
    (hr : ¬ QFrac.eqv r QFrac.one) :
    let d1 := QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e)
    let d2 := QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e))
    let den := QFrac.sub d1 d2
    let b := QFrac.sub L (QFrac.mul r e)
    den.num ≠ 0 ∧
    QFrac.eqv (QFrac.add (QFrac.mul b den) (QFrac.mul d1 d2)) (QFrac.mul L den) := by
  have hne_rd : r.num ≠ r.den := by
    intro heq
    apply hr
    change r.num * 1 = 1 * r.den
    rw [z_mul_one, z_one_mul]
    exact heq
  have hLden : L.den ≠ 0 := z_ne_zero_of_pos L.den_pos
  have heden : e.den ≠ 0 := z_ne_zero_of_pos e.den_pos
  have hrden : r.den ≠ 0 := z_ne_zero_of_pos r.den_pos
  have hden_fac :
      (QFrac.sub (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e))
        (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e)))).num =
      e.num * ((r.den - r.num) * (r.den - r.num)) *
        ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den)) :=
    zpoly_eq_of_znorm_eq [L.num, L.den, e.num, e.den, r.num, r.den] sekiQDenPair.1 sekiQDenPair.2 rfl
  constructor
  · intro h0
    rw [hden_fac] at h0
    have hmul_ne : ∀ {x y : Int}, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
      intro x y hx hy hxy
      rcases z_mul_eq_zero hxy with h | h
      · exact hx h
      · exact hy h
    have hdr_ne : r.den - r.num ≠ 0 := by
      intro hsub
      exact hne_rd (z_eq_of_sub_eq_zero hsub).symm
    have hpow_ne : ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den)) ≠ 0 :=
      hmul_ne (hmul_ne (hmul_ne (hmul_ne hLden hLden) (hmul_ne hLden hLden))
        (hmul_ne (hmul_ne heden heden) heden)) (hmul_ne hrden hrden)
    exact hmul_ne (hmul_ne he (hmul_ne hdr_ne hdr_ne)) hpow_ne h0
  · have hd1 : (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e)).num =
        e.num * (r.den - r.num) * (L.den * L.den * e.den) :=
      zpoly_eq_of_znorm_eq [L.num, L.den, e.num, e.den, r.num, r.den] sekiQD1Pair.1 sekiQD1Pair.2 rfl
    have hd2 : (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e))
        (QFrac.sub L (QFrac.mul r e))).num =
        e.num * r.num * (r.den - r.num) * (L.den * L.den * e.den * r.den) :=
      zpoly_eq_of_znorm_eq [L.num, L.den, e.num, e.den, r.num, r.den] sekiQD2Pair.1 sekiQD2Pair.2 rfl
    change (((QFrac.sub L (QFrac.mul r e)).num *
        (QFrac.sub (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e))
          (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e)))).num) *
        ((QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e)).den *
          (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e))).den) +
        ((QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e)).num *
          (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e))).num) *
        ((QFrac.sub L (QFrac.mul r e)).den *
          (QFrac.sub (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e))
            (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e)))).den)) *
      (L.den *
        (QFrac.sub (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e))
          (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e)))).den) =
      (L.num *
        (QFrac.sub (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e))
          (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e)))).num) *
      (((QFrac.sub L (QFrac.mul r e)).den *
        (QFrac.sub (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e))
          (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e)))).den) *
        ((QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e)).den *
          (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e))).den))
    rw [hden_fac, hd1, hd2]
    let D1 := (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e)).den
    let D2 := (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e))).den
    have hdenD : (QFrac.sub (QFrac.sub (QFrac.sub L (QFrac.mul r e)) (QFrac.sub L e))
        (QFrac.sub (QFrac.sub L (QFrac.mul (QFrac.mul r r) e)) (QFrac.sub L (QFrac.mul r e)))).den =
        D1 * D2 := rfl
    rw [hdenD]
    have hcore :
        ((L.num * (r.den * e.den) + (-(r.num * e.num)) * L.den) *
          (e.num * ((r.den - r.num) * (r.den - r.num)) *
            ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den))) +
          (e.num * (r.den - r.num) * (L.den * L.den * e.den) *
            (e.num * r.num * (r.den - r.num) * (L.den * L.den * e.den * r.den))) *
            (L.den * (r.den * e.den))) * L.den =
        (L.num * (e.num * ((r.den - r.num) * (r.den - r.num)) *
          ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den)))) *
          (L.den * (r.den * e.den)) :=
      zpoly_eq_of_znorm_eq [L.num, L.den, e.num, e.den, r.num, r.den] sekiQCorePair.1 sekiQCorePair.2 rfl
    -- Multiply `hcore` by `(D1 * D2) * (D1 * D2)`
    have hlhs_eq :
        ((L.num * (r.den * e.den) + (-(r.num * e.num)) * L.den) *
          (e.num * ((r.den - r.num) * (r.den - r.num)) *
            ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den))) * (D1 * D2) +
          (e.num * (r.den - r.num) * (L.den * L.den * e.den) *
            (e.num * r.num * (r.den - r.num) * (L.den * L.den * e.den * r.den))) *
            ((L.den * (r.den * e.den)) * (D1 * D2))) * (L.den * (D1 * D2)) =
        (((L.num * (r.den * e.den) + (-(r.num * e.num)) * L.den) *
          (e.num * ((r.den - r.num) * (r.den - r.num)) *
            ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den))) +
          (e.num * (r.den - r.num) * (L.den * L.den * e.den) *
            (e.num * r.num * (r.den - r.num) * (L.den * L.den * e.den * r.den))) *
            (L.den * (r.den * e.den))) * L.den) * ((D1 * D2) * (D1 * D2)) := by
      let p := ZExpr.var 0; let q := ZExpr.var 1; let s := ZExpr.var 2
      let u := ZExpr.var 3; let w := ZExpr.var 4
      exact zpoly_eq_of_znorm_eq
        [(L.num * (r.den * e.den) + (-(r.num * e.num)) * L.den) *
          (e.num * ((r.den - r.num) * (r.den - r.num)) *
            ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den))),
         (e.num * (r.den - r.num) * (L.den * L.den * e.den) *
            (e.num * r.num * (r.den - r.num) * (L.den * L.den * e.den * r.den))),
         L.den * (r.den * e.den),
         L.den,
         D1 * D2]
        ((p * w + q * (s * w)) * (u * w))
        (((p + q * s) * u) * (w * w)) rfl
    have hrhs_eq :
        (L.num * (e.num * ((r.den - r.num) * (r.den - r.num)) *
          ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den)))) *
          ((L.den * (r.den * e.den) * (D1 * D2)) * (D1 * D2)) =
        ((L.num * (e.num * ((r.den - r.num) * (r.den - r.num)) *
          ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den)))) *
          (L.den * (r.den * e.den))) * ((D1 * D2) * (D1 * D2)) := by
      let p := ZExpr.var 0; let s := ZExpr.var 1; let w := ZExpr.var 2
      exact zpoly_eq_of_znorm_eq
        [L.num * (e.num * ((r.den - r.num) * (r.den - r.num)) *
          ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den))),
         L.den * (r.den * e.den),
         D1 * D2]
        (p * ((s * w) * w)) ((p * s) * (w * w)) rfl
    change ((L.num * (r.den * e.den) + (-(r.num * e.num)) * L.den) *
          (e.num * ((r.den - r.num) * (r.den - r.num)) *
            ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den))) * (D1 * D2) +
          (e.num * (r.den - r.num) * (L.den * L.den * e.den) *
            (e.num * r.num * (r.den - r.num) * (L.den * L.den * e.den * r.den))) *
            ((L.den * (r.den * e.den)) * (D1 * D2))) * (L.den * (D1 * D2)) =
      (L.num * (e.num * ((r.den - r.num) * (r.den - r.num)) *
        ((L.den * L.den) * (L.den * L.den) * (e.den * e.den * e.den) * (r.den * r.den)))) *
        ((L.den * (r.den * e.den) * (D1 * D2)) * (D1 * D2))
    rw [hlhs_eq, hrhs_eq, hcore]

private def sekiEqLiuHuiPair : ZExpr × ZExpr :=
  let ea := ZExpr.var 0; let eb := ZExpr.var 1; let ec := ZExpr.var 2
  (3 * (eb * ((eb - ea) - (ec - eb)) + (eb - ea) * (ec - eb)) -
    (3 * ec + (ec - eb)) * ((eb - ea) - (ec - eb)),
   (4 * (ec - eb) - (eb - ea)) * (ec - eb))

/-- Exact characterization of when Seki's `Delta^2` rule coincides with Liu Hui's `1/3` rule:
    their cleared difference factors as `(4*(c - b) - (b - a)) * (c - b)`, vanishing iff
    `(c - b) / (b - a) = 1/4` (or `c = b`). -/
theorem seki_eq_liu_hui_iff_quarter (a b c : Int) :
    3 * (b * ((b - a) - (c - b)) + (b - a) * (c - b)) -
      (3 * c + (c - b)) * ((b - a) - (c - b)) =
    (4 * (c - b) - (b - a)) * (c - b) :=
  zpoly_eq_of_znorm_eq [a, b, c] sekiEqLiuHuiPair.1 sekiEqLiuHuiPair.2 rfl

-- ============================================================================
-- 3. al-Kashi (1424) Error-Exponent Crossover (`4^k` vs `16^k`, exact `k = 13`)
-- ============================================================================

/-- Universal integer power law for polygon doubling: `16^k = (4^k)^2` for ALL `k : Nat`. -/
theorem kashi_pow16_eq_pow4_sq : ∀ k : Nat, (16 : Int) ^ k = (4 : Int) ^ k * (4 : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    change (16 : Int) ^ k * 16 = ((4 : Int) ^ k * 4) * ((4 : Int) ^ k * 4)
    rw [kashi_pow16_eq_pow4_sq k]
    let x := ZExpr.var 0
    exact zpoly_eq_of_znorm_eq [(4 : Int) ^ k] ((x * x) * 16) ((x * 4) * (x * 4)) rfl

/-- Exact polygon side counts `n_k = 6 * 2^k` at `k = 12, 13, 27`. -/
theorem kashi_polygon_sides_count :
    6 * (2 : Int) ^ 12 = 24576 ∧
    6 * (2 : Int) ^ 13 = 49152 ∧
    6 * (2 : Int) ^ 27 = 805306368 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact decimal-digit error jump at al-Kashi's `k = 27` (`n_27 = 805,306,368` sides)
    for inscribed perimeter `P(n) = 2 n sin(pi/n)` approximating `2 pi`,
    using rigorous rational bracket `314159265 / 10^8 < pi < 314159266 / 10^8`:
    - Raw `k = 27` leading error `pi^3 / (3 * n_27^2)` lies strictly in `(15 / 10^18, 16 / 10^18)` (`~1.594e-17`);
    - Liu Hui `1/3` accelerated leading error `pi^5 / (15 * n_27^4)` lies strictly in `(4 / 10^35, 5 / 10^35)` (`~4.851e-35`);
    - Seki `Delta^2` accelerated leading error `4 * pi^5 / (15 * n_27^4)` lies strictly in `(19 / 10^35, 20 / 10^35)` (`~1.940e-34`). -/
theorem kashi_error_bound_k27_decimal_jump :
    let piLo : Int := 314159265
    let piHi : Int := 314159266
    let S : Int := 10 ^ 8
    let n27 : Int := 6 * 2 ^ 27
    -- Raw: 15/10^18 < piLo^3 / (3 * S^3 * n27^2) and piHi^3 / (3 * S^3 * n27^2) < 16/10^18
    15 * (3 * S ^ 3 * n27 ^ 2) < piLo ^ 3 * 10 ^ 18 ∧
    piHi ^ 3 * 10 ^ 18 < 16 * (3 * S ^ 3 * n27 ^ 2) ∧
    -- Liu Hui: 4/10^35 < piLo^5 / (15 * S^5 * n27^4) and piHi^5 / (15 * S^5 * n27^4) < 5/10^35
    4 * (15 * S ^ 5 * n27 ^ 4) < piLo ^ 5 * 10 ^ 35 ∧
    piHi ^ 5 * 10 ^ 35 < 5 * (15 * S ^ 5 * n27 ^ 4) ∧
    -- Seki: 19/10^35 < 4 * piLo^5 / (15 * S^5 * n27^4) and 4 * piHi^5 / (15 * S^5 * n27^4) < 20/10^35
    19 * (15 * S ^ 5 * n27 ^ 4) < 4 * piLo ^ 5 * 10 ^ 35 ∧
    4 * piHi ^ 5 * 10 ^ 35 < 20 * (15 * S ^ 5 * n27 ^ 4) :=
  ⟨Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _⟩

/-- Exact sharp crossover theorem at `k = 13` (`49,152` sides) vs `k = 12` (`24,576` sides)
    against raw al-Kashi `k = 27` (`805,306,368` sides):
    - At `k = 13`: BOTH Liu Hui (`pi^5 / (15 n_13^4) ~ 3.495e-18`) AND Seki
      (`4 pi^5 / (15 n_13^4) ~ 1.398e-17`) strictly beat raw `k = 27` (`pi^3 / (3 n_27^2) ~ 1.594e-17`);
    - At `k = 12`: BOTH Liu Hui (`~ 5.593e-17`) AND Seki (`~ 2.237e-16`) strictly fail to beat raw `k = 27`! -/
theorem kashi_crossover_exact_k13 :
    let piLo : Int := 314159265
    let piHi : Int := 314159266
    let S : Int := 10 ^ 8
    let n12 : Int := 6 * 2 ^ 12
    let n13 : Int := 6 * 2 ^ 13
    let n27 : Int := 6 * 2 ^ 27
    -- k = 13 Liu Hui < raw k = 27
    piHi ^ 5 * (3 * n27 ^ 2) < piLo ^ 3 * (15 * S ^ 2 * n13 ^ 4) ∧
    -- k = 13 Seki < raw k = 27
    4 * piHi ^ 5 * (3 * n27 ^ 2) < piLo ^ 3 * (15 * S ^ 2 * n13 ^ 4) ∧
    -- k = 12 Liu Hui > raw k = 27
    piHi ^ 3 * (15 * S ^ 2 * n12 ^ 4) < piLo ^ 5 * (3 * n27 ^ 2) ∧
    -- k = 12 Seki > raw k = 27
    piHi ^ 3 * (15 * S ^ 2 * n12 ^ 4) < 4 * piLo ^ 5 * (3 * n27 ^ 2) :=
  ⟨Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _⟩

-- ============================================================================
-- 4. `hist0ria#1` W12: Sharaf al-Din al-Tusi (d. ~1213) Cubic Invariant
-- ============================================================================

private def tusiCubicPair : ZExpr × ZExpr :=
  let ea := ZExpr.var 0; let ex := ZExpr.var 1
  (4 * (ea * ea * ea) - 27 * (ex * ex * (ea - ex)),
   (3 * ex - 2 * ea) * (3 * ex - 2 * ea) * (3 * ex + ea))

/-- Universal Sharaf al-Din al-Tusi cubic invariant identity (cleared of `/27`):
    `4 a^3 - 27 x^2 (a - x) = (3 x - 2 a)^2 (3 x + a)` for ALL `a, x : Int`. -/
theorem tusi_cubic_invariant_identity (a x : Int) :
    4 * (a * a * a) - 27 * (x * x * (a - x)) =
      (3 * x - 2 * a) * (3 * x - 2 * a) * (3 * x + a) :=
  zpoly_eq_of_znorm_eq [a, x] tusiCubicPair.1 tusiCubicPair.2 rfl

private theorem pa_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  change Int.NonNeg ((b - a) - 0) at h
  have hsub0 : (b - a) - 0 = b - a := by rw [z_sub_eq_add_neg]; exact z_add_zero (b - a)
  rw [hsub0] at h
  exact h

private theorem pa_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  change Int.NonNeg ((b - a) - 0)
  have hsub0 : (b - a) - 0 = b - a := by rw [z_sub_eq_add_neg]; exact z_add_zero (b - a)
  rw [hsub0]
  exact h

/-- Universal Sharaf al-Din al-Tusi maximum bound:
    whenever `3 x + a >= 0` (in particular for all `a >= 0, x >= 0`),
    `27 x^2 (a - x) <= 4 a^3`. -/
theorem tusi_cubic_max_bound (a x : Int) (h : (0 : Int) ≤ 3 * x + a) :
    27 * (x * x * (a - x)) ≤ 4 * (a * a * a) := by
  have hnonneg : (0 : Int) ≤ 4 * (a * a * a) - 27 * (x * x * (a - x)) := by
    rw [tusi_cubic_invariant_identity a x]
    exact z_mul_nonneg (z_sq_nonneg (3 * x - 2 * a)) h
  exact pa_le_of_sub_nonneg hnonneg

/-- Exact attainment of Sharaf al-Din al-Tusi's maximum at `x = 2a / 3` (`a = 3k, x = 2k`). -/
theorem tusi_cubic_max_attained (k : Int) :
    let a := 3 * k
    let x := 2 * k
    27 * (x * x * (a - x)) = 4 * (a * a * a) := by
  let ek := ZExpr.var 0
  exact zpoly_eq_of_znorm_eq [k]
    (27 * ((2 * ek) * (2 * ek) * (3 * ek - 2 * ek)))
    (4 * ((3 * ek) * (3 * ek) * (3 * ek))) rfl

private def tusiDepressedPair : ZExpr × ZExpr :=
  let ea := ZExpr.var 0; let ec := ZExpr.var 1
  let ep := -(3 * (ea * ea))
  let eq := 27 * ec - 2 * (ea * ea * ea)
  (-(4 * (ep * ep * ep) + 27 * (eq * eq)),
   729 * ec * (4 * (ea * ea * ea) - 27 * ec))

/-- Exact equivalence between the depressed-cubic discriminant `-(4 p^3 + 27 q^2)`
    for `y^3 + p y + q = 0` (`y = 3x - a`, `p = -3 a^2`, `q = 27 c - 2 a^3`) and
    al-Tusi's discriminant `729 * c * (4 a^3 - 27 c)`. -/
theorem tusi_cubic_depressed_discriminant (a c : Int) :
    -(4 * ((-(3 * (a * a))) * (-(3 * (a * a))) * (-(3 * (a * a)))) +
      27 * ((27 * c - 2 * (a * a * a)) * (27 * c - 2 * (a * a * a)))) =
      729 * c * (4 * (a * a * a) - 27 * c) :=
  zpoly_eq_of_znorm_eq [a, c] tusiDepressedPair.1 tusiDepressedPair.2 rfl

/-- Universal Sharaf al-Din al-Tusi impossibility theorem:
    if `a >= 0`, `x >= 0`, and `4 a^3 < 27 c` (strictly negative discriminant with `c > 0`),
    then `x^2 (a - x) != c` (no nonnegative root exists). -/
theorem tusi_cubic_no_nonneg_root_when_disc_neg (a c x : Int)
    (ha : (0 : Int) ≤ a) (hx : (0 : Int) ≤ x) (hdisc : 4 * (a * a * a) < 27 * c) :
    x * x * (a - x) ≠ c := by
  intro hroot
  have h3xa : (0 : Int) ≤ 3 * x + a :=
    z_add_nonneg (z_mul_nonneg (z_nonneg_ofNat 3) hx) ha
  have hle : 27 * (x * x * (a - x)) ≤ 4 * (a * a * a) := tusi_cubic_max_bound a x h3xa
  rw [hroot] at hle
  have hdiff1 : (0 : Int) < 27 * c - 4 * (a * a * a) := z_sub_pos_of_lt hdisc
  have hdiff2 : (0 : Int) ≤ 4 * (a * a * a) - 27 * c := pa_sub_nonneg_of_le hle
  have hsum : (0 : Int) < (27 * c - 4 * (a * a * a)) + (4 * (a * a * a) - 27 * c) :=
    z_add_pos_nonneg hdiff1 hdiff2
  have hzero : (27 * c - 4 * (a * a * a)) + (4 * (a * a * a) - 27 * c) = 0 := by
    let eu := ZExpr.var 0; let ev := ZExpr.var 1
    exact zpoly_eq_of_znorm_eq [27 * c, 4 * (a * a * a)] ((eu - ev) + (ev - eu)) 0 rfl
  rw [hzero] at hsum
  exact z_lt_irrefl 0 hsum

end Hist0riaAB
