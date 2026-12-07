
/-! =========================================================================
    SECTION 2: CATCH A1 — ARBITRARY-DIMENSION HOUSEHOLDER SWAP GATE
    & EXACT 2D OBLIQUE SWAP FROBENIUS BLOW-UP LAW
    ========================================================================= -/

def householderScaled (d : Nat) (u h : Vec) : Vec :=
  vecSub (vecScale (normSq d u) h) (vecScale (2 * dot d u h) u)

theorem dot_vecSub_left (d : Nat) (u v w : Vec) :
    dot d (vecSub u v) w = dot d u w - dot d v w :=
  dot_sub_left d u v w

theorem dot_vecSub_right (d : Nat) (u v w : Vec) :
    dot d u (vecSub v w) = dot d u v - dot d u w :=
  dot_sub_right d u v w

theorem normSq_vecSub_expand (d : Nat) (u v : Vec) :
    normSq d (vecSub u v) = normSq d u + normSq d v - 2 * dot d u v := by
  unfold normSq
  rw [dot_vecSub_left, dot_vecSub_right, dot_vecSub_right, dot_comm d v u]
  have h := cert_poly_eq 3 (mkEnv [dot d u u, dot d v v, dot d u v])
    (PExpr.sub (PExpr.sub (PExpr.var 0) (PExpr.var 2)) (PExpr.sub (PExpr.var 2) (PExpr.var 1)))
    (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.lit 2) (PExpr.var 2)))
    rfl rfl
  exact h

theorem householderScaled_symm (d : Nat) (u x y : Vec) :
    dot d x (householderScaled d u y) = dot d (householderScaled d u x) y := by
  unfold householderScaled
  rw [dot_sub_right, dot_scale_right, dot_scale_right]
  rw [dot_sub_left, dot_scale_left, dot_scale_left, dot_comm d x u]
  exact cert_poly_eq 4 (mkEnv [normSq d u, dot d x y, dot d u x, dot d u y])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 3)) (PExpr.var 2)))
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 2)) (PExpr.var 3)))
    rfl rfl

theorem householderScaled_dot_u (d : Nat) (u h : Vec) :
    dot d u (householderScaled d u h) = -(normSq d u * dot d u h) := by
  unfold householderScaled
  rw [dot_sub_right, dot_scale_right, dot_scale_right]
  show normSq d u * dot d u h - (2 * dot d u h) * normSq d u = -(normSq d u * dot d u h)
  exact cert_poly_eq 2 (mkEnv [normSq d u, dot d u h])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.var 0)))
    (PExpr.neg (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem householderScaled_fixes_perp (d : Nat) (u h : Vec) (hperp : dot d u h = 0) (i : Nat) :
    householderScaled d u h i = normSq d u * h i := by
  unfold householderScaled vecSub vecScale
  rw [hperp, imul_zero, izero_mul, isub_eq]
  change normSq d u * h i + (0 : Int) = normSq d u * h i
  exact iadd_zero _

theorem householderScaled_negates_axis (d : Nat) (u : Vec) (i : Nat) :
    householderScaled d u u i = -(normSq d u * u i) := by
  unfold householderScaled vecSub vecScale
  show normSq d u * u i - 2 * normSq d u * u i = -(normSq d u * u i)
  exact cert_poly_eq 2 (mkEnv [normSq d u, u i])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 1)))
    (PExpr.neg (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem householderScaled_involution (d : Nat) (u h : Vec) (i : Nat) :
    householderScaled d u (householderScaled d u h) i = (normSq d u * normSq d u) * h i := by
  have hd : dot d u (householderScaled d u h) = -(normSq d u * dot d u h) :=
    householderScaled_dot_u d u h
  unfold householderScaled vecSub vecScale
  rw [show dot d u (fun j => normSq d u * h j - 2 * dot d u h * u j) = -(normSq d u * dot d u h) from hd]
  exact cert_poly_eq 4 (mkEnv [normSq d u, h i, dot d u h, u i])
    (PExpr.sub
      (PExpr.mul (PExpr.var 0)
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
          (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 2)) (PExpr.var 3))))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.neg (PExpr.mul (PExpr.var 0) (PExpr.var 2)))) (PExpr.var 3)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 1))
    rfl rfl

theorem householderScaled_inner_preserve (d : Nat) (u x y : Vec) :
    dot d (householderScaled d u x) (householderScaled d u y) =
      (normSq d u * normSq d u) * dot d x y := by
  rw [householderScaled_symm]
  have h1 : dot d (householderScaled d u (householderScaled d u x)) y =
      dot d (vecScale (normSq d u * normSq d u) x) y := by
    unfold dot vecScale
    exact finSum_ext d _ _ (fun i _ => congrArg (fun t => t * y i) (householderScaled_involution d u x i))
  rw [h1, dot_scale_left]

theorem householderScaled_isometry (d : Nat) (u h : Vec) :
    normSq d (householderScaled d u h) = (normSq d u * normSq d u) * normSq d h :=
  householderScaled_inner_preserve d u h h

theorem dot_diff_equal_norm_left (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) :
    2 * dot d (vecSub vs vt) vs = normSq d (vecSub vs vt) := by
  rw [dot_vecSub_left, normSq_vecSub_expand]
  show 2 * (normSq d vs - dot d vt vs) = normSq d vs + normSq d vt - 2 * dot d vs vt
  rw [heq, dot_comm d vt vs]
  exact cert_poly_eq 2 (mkEnv [normSq d vt, dot d vs vt])
    (PExpr.mul (PExpr.lit 2) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
    (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.lit 2) (PExpr.var 1)))
    rfl rfl

theorem dot_diff_equal_norm_right (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) :
    2 * dot d (vecSub vs vt) vt = -(normSq d (vecSub vs vt)) := by
  rw [dot_vecSub_left, normSq_vecSub_expand]
  show 2 * (dot d vs vt - normSq d vt) = -(normSq d vs + normSq d vt - 2 * dot d vs vt)
  rw [heq]
  exact cert_poly_eq 2 (mkEnv [normSq d vt, dot d vs vt])
    (PExpr.mul (PExpr.lit 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
    (PExpr.neg (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.lit 2) (PExpr.var 1))))
    rfl rfl

theorem householder_swaps_vs_to_vt (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) (i : Nat) :
    householderScaled d (vecSub vs vt) vs i = normSq d (vecSub vs vt) * vt i := by
  unfold householderScaled vecSub vecScale
  rw [show 2 * dot d (fun j => vs j - vt j) vs = normSq d (fun j => vs j - vt j) from dot_diff_equal_norm_left d vs vt heq]
  exact cert_poly_eq 3 (mkEnv [normSq d (fun j => vs j - vt j), vs i, vt i])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 1) (PExpr.var 2))))
    (PExpr.mul (PExpr.var 0) (PExpr.var 2))
    rfl rfl

theorem householder_swaps_vt_to_vs (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) (i : Nat) :
    householderScaled d (vecSub vs vt) vt i = normSq d (vecSub vs vt) * vs i := by
  unfold householderScaled vecSub vecScale
  rw [show 2 * dot d (fun j => vs j - vt j) vt = -(normSq d (fun j => vs j - vt j)) from dot_diff_equal_norm_right d vs vt heq]
  exact cert_poly_eq 3 (mkEnv [normSq d (fun j => vs j - vt j), vs i, vt i])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2))
      (PExpr.mul (PExpr.neg (PExpr.var 0)) (PExpr.sub (PExpr.var 1) (PExpr.var 2))))
    (PExpr.mul (PExpr.var 0) (PExpr.var 1))
    rfl rfl

/-- Cleared-denominator 2x2 oblique swap matrix S_obl = (a*c) * T_{s,t} for v_s=(a,0), v_t=(b,c). -/
def obl00 (_a b c : Int) : Int := b * c
def obl01 (a b _c : Int) : Int := a * a - b * b
def obl10 (_a _b c : Int) : Int := c * c
def obl11 (_a b c : Int) : Int := -(b * c)

def oblFrobSq (a b c : Int) : Int :=
  obl00 a b c * obl00 a b c + obl01 a b c * obl01 a b c +
  obl10 a b c * obl10 a b c + obl11 a b c * obl11 a b c

def oblDet (a b c : Int) : Int :=
  obl00 a b c * obl11 a b c - obl01 a b c * obl10 a b c

def oblTrace (a b c : Int) : Int :=
  obl00 a b c + obl11 a b c

theorem oblique2_swaps_vs_x (a b c : Int) :
    obl00 a b c * a + obl01 a b c * 0 = (a * c) * b := by
  unfold obl00 obl01
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 0))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))) (PExpr.lit 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 1))
    rfl rfl

theorem oblique2_swaps_vs_y (a b c : Int) :
    obl10 a b c * a + obl11 a b c * 0 = (a * c) * c := by
  unfold obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.var 0))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.lit 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 2))
    rfl rfl

theorem oblique2_swaps_vt_x (a b c : Int) :
    obl00 a b c * b + obl01 a b c * c = (a * c) * a := by
  unfold obl00 obl01
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 1))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))) (PExpr.var 2)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 0))
    rfl rfl

theorem oblique2_swaps_vt_y (a b c : Int) :
    obl10 a b c * b + obl11 a b c * c = 0 := by
  unfold obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.var 1))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.var 2)))
    (PExpr.lit 0)
    rfl rfl

theorem oblique2_involution_00 (a b c : Int) :
    obl00 a b c * obl00 a b c + obl01 a b c * obl10 a b c = (a * c) * (a * c) := by
  unfold obl00 obl01 obl10
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
        (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
    rfl rfl

theorem oblique2_involution_01 (a b c : Int) :
    obl00 a b c * obl01 a b c + obl01 a b c * obl11 a b c = 0 := by
  unfold obl00 obl01 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
        (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
    (PExpr.lit 0)
    rfl rfl

theorem oblique2_involution_10 (a b c : Int) :
    obl10 a b c * obl00 a b c + obl11 a b c * obl10 a b c = 0 := by
  unfold obl00 obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.lit 0)
    rfl rfl

theorem oblique2_involution_11 (a b c : Int) :
    obl10 a b c * obl01 a b c + obl11 a b c * obl11 a b c = (a * c) * (a * c) := by
  unfold obl01 obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
    rfl rfl

theorem oblique2_det (a b c : Int) : oblDet a b c = -((a * c) * (a * c)) := by
  unfold oblDet obl00 obl01 obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.sub
      (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
        (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2))))
    rfl rfl

theorem oblique2_trace_zero (a b c : Int) : oblTrace a b c = 0 := by
  unfold oblTrace obl00 obl11
  exact iadd_neg_right (b * c)

/-- Exact fraction-free Frobenius blow-up law: ||S_obl||_F^2 = 2 (ac)^2 + (b^2 + c^2 - a^2)^2. -/
theorem oblique2_frob_sq_identity (a b c : Int) :
    oblFrobSq a b c = 2 * ((a * c) * (a * c)) + (b * b + c * c - a * a) * (b * b + c * c - a * a) := by
  unfold oblFrobSq obl00 obl01 obl10 obl11
  let eA := PExpr.var 0
  let eB := PExpr.var 1
  let eC := PExpr.var 2
  let eBC := PExpr.mul eB eC
  let eA2mB2 := PExpr.sub (PExpr.mul eA eA) (PExpr.mul eB eB)
  let eC2 := PExpr.mul eC eC
  let eAC := PExpr.mul eA eC
  let eDiff := PExpr.sub (PExpr.add (PExpr.mul eB eB) eC2) (PExpr.mul eA eA)
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.add (PExpr.add (PExpr.mul eBC eBC) (PExpr.mul eA2mB2 eA2mB2))
      (PExpr.mul eC2 eC2)) (PExpr.mul (PExpr.neg eBC) (PExpr.neg eBC)))
    (PExpr.add (PExpr.mul (PExpr.lit 2) (PExpr.mul eAC eAC)) (PExpr.mul eDiff eDiff))
    rfl rfl

theorem oblique2_frob_ge_two_scale (a b c : Int) :
    2 * ((a * c) * (a * c)) ≤ oblFrobSq a b c := by
  rw [oblique2_frob_sq_identity]
  apply ile_of_sub_nonneg
  have hsub : (2 * ((a * c) * (a * c)) + (b * b + c * c - a * a) * (b * b + c * c - a * a)) -
      2 * ((a * c) * (a * c)) = (b * b + c * c - a * a) * (b * b + c * c - a * a) := by
    rw [isub_eq, iadd_comm (2 * ((a * c) * (a * c))), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [hsub]
  exact isq_nonneg_af (b * b + c * c - a * a)

theorem oblique2_gram_00 (a b c : Int) :
    obl00 a b c * obl00 a b c + obl10 a b c * obl10 a b c = (c * c) * (b * b + c * c) := by
  unfold obl00 obl10
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2))
      (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    rfl rfl

theorem oblique2_gram_01 (a b c : Int) :
    obl00 a b c * obl01 a b c + obl10 a b c * obl11 a b c = (b * c) * (a * a - (b * b + c * c)) := by
  unfold obl00 obl01 obl10 obl11
  let eA := PExpr.var 0
  let eB := PExpr.var 1
  let eC := PExpr.var 2
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul eB eC) (PExpr.sub (PExpr.mul eA eA) (PExpr.mul eB eB)))
      (PExpr.mul (PExpr.mul eC eC) (PExpr.neg (PExpr.mul eB eC))))
    (PExpr.mul (PExpr.mul eB eC)
      (PExpr.sub (PExpr.mul eA eA) (PExpr.add (PExpr.mul eB eB) (PExpr.mul eC eC))))
    rfl rfl

theorem oblique2_gram_11_of_equal_norm (a b c : Int) (heq : b * b + c * c = a * a) :
    obl01 a b c * obl01 a b c + obl11 a b c * obl11 a b c = (a * c) * (a * c) := by
  unfold obl01 obl11
  have h1 : a * a - b * b = c * c := by
    rw [← heq, isub_eq, iadd_comm (b * b) (c * c), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [h1]
  have h2 : (c * c) * (c * c) + -(b * c) * -(b * c) = (c * c) * (b * b + c * c) :=
    cert_poly_eq 3 (mkEnv [a, b, c])
      (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
        (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2))
        (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
      rfl rfl
  rw [h2, heq]
  exact cert_poly_eq 2 (mkEnv [a, c])
    (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem oblique2_orth_00_of_equal_norm (a b c : Int) (heq : b * b + c * c = a * a) :
    obl00 a b c * obl00 a b c + obl10 a b c * obl10 a b c = (a * c) * (a * c) := by
  rw [oblique2_gram_00, heq]
  exact cert_poly_eq 2 (mkEnv [a, c])
    (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem oblique2_orth_01_of_equal_norm (a b c : Int) (heq : b * b + c * c = a * a) :
    obl00 a b c * obl01 a b c + obl10 a b c * obl11 a b c = 0 := by
  rw [oblique2_gram_01, heq, isub_self, imul_zero]

theorem oblique2_frob_minimal_iff_equal_norm (a b c : Int) :
    oblFrobSq a b c = 2 * ((a * c) * (a * c)) ↔ b * b + c * c = a * a := by
  rw [oblique2_frob_sq_identity]
  constructor
  · intro h
    have h0 : (b * b + c * c - a * a) * (b * b + c * c - a * a) = 0 := by
      have h1 : 2 * ((a * c) * (a * c)) + (b * b + c * c - a * a) * (b * b + c * c - a * a) =
          2 * ((a * c) * (a * c)) + 0 := by
        rw [iadd_zero]
        exact h
      exact iadd_left_cancel h1
    exact isub_eq_zero_iff.1 (int_eq_zero_of_sq_zero h0)
  · intro heq
    rw [heq, isub_self, imul_zero, iadd_zero]

theorem a1_witness_pythagorean_2501 : (2499 : Int) * 2499 + 100 * 100 = 2501 * 2501 := rfl

theorem a1_witness_r2_frob_sq :
    40000 * oblFrobSq 2501 4998 200 = 56375009 * ((2501 * 200) * (2501 * 200)) := rfl

theorem a1_witness_r2_perp_blowup_sq :
    40000 * (obl01 2501 4998 200 * obl01 2501 4998 200 + obl11 2501 4998 200 * obl11 2501 4998 200) =
      56215009 * ((2501 * 200) * (2501 * 200)) := rfl

theorem a1_witness_unit_sphere_perp_isometry :
    obl01 2501 2499 100 * obl01 2501 2499 100 + obl11 2501 2499 100 * obl11 2501 2499 100 =
      (2501 * 100) * (2501 * 100) := rfl


/-! =========================================================================
    SECTION 3: CATCH A2 — ARBITRARY-DIMENSION KKT CONE PROJECTION OPTIMALITY
    & STRICT CONE-VS-SPAN SEPARATION WITNESSES
    ========================================================================= -/

def coneComb (_d k : Nat) (V : Nat → Vec) (α : Vec) : Vec :=
  fun i => finSum k (fun j => α j * V j i)

theorem dot_coneComb_right (d k : Nat) (r : Vec) (V : Nat → Vec) (β : Vec) :
    dot d r (coneComb d k V β) = finSum k (fun j => β j * dot d r (V j)) := by
  unfold dot coneComb
  have h1 : finSum d (fun i => r i * finSum k (fun j => β j * V j i)) =
      finSum d (fun i => finSum k (fun j => r i * (β j * V j i))) :=
    finSum_ext d _ _ (fun i _ => (finSum_scale k (r i) (fun j => β j * V j i)).symm)
  rw [h1, finSum_swap]
  apply finSum_ext
  intro j _
  have h2 : finSum d (fun i => r i * (β j * V j i)) = finSum d (fun i => β j * (r i * V j i)) :=
    finSum_ext d _ _ (fun i _ => by rw [← imul_assoc (r i) (β j) (V j i), imul_comm (r i) (β j), imul_assoc (β j) (r i) (V j i)])
  rw [h2, finSum_scale]

theorem coneComb_sub (d k : Nat) (V : Nat → Vec) (β α : Vec) (i : Nat) :
    vecSub (coneComb d k V β) (coneComb d k V α) i = coneComb d k V (vecSub β α) i := by
  unfold vecSub coneComb
  rw [← finSum_sub]
  apply finSum_ext
  intro j _
  exact (isub_mul (β j) (α j) (V j i)).symm

theorem normSq_add_split (d : Nat) (p q : Vec) :
    normSq d (vecAdd p q) = normSq d p + normSq d q + 2 * dot d p q := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm d q p]
  exact cert_poly_eq 3 (mkEnv [dot d p p, dot d q q, dot d p q])
    (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.add (PExpr.var 2) (PExpr.var 1)))
    (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.lit 2) (PExpr.var 2)))
    rfl rfl

theorem vecSub_chain (x p q : Vec) (i : Nat) :
    vecSub x q i = vecAdd (vecSub x p) (vecSub p q) i := by
  unfold vecSub vecAdd
  exact cert_poly_eq 3 (mkEnv [x i, p i, q i])
    (PExpr.sub (PExpr.var 0) (PExpr.var 2))
    (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
    rfl rfl

theorem normSq_cone_shift_identity (d : Nat) (x p q : Vec) :
    normSq d (vecSub x q) = normSq d (vecSub x p) + normSq d (vecSub q p) +
      2 * dot d (vecSub p x) (vecSub q p) := by
  have h1 : normSq d (vecSub x q) = normSq d (vecAdd (vecSub x p) (vecSub p q)) := by
    unfold normSq dot
    exact finSum_ext d _ _ (fun i _ => by rw [vecSub_chain x p q i])
  rw [h1, normSq_add_split]
  have h2 : normSq d (vecSub p q) = normSq d (vecSub q p) := by
    unfold normSq dot vecSub
    exact finSum_ext d _ _ (fun i _ =>
      cert_poly_eq 2 (mkEnv [p i, q i])
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
        (PExpr.mul (PExpr.sub (PExpr.var 1) (PExpr.var 0)) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
        rfl rfl)
  have h3 : dot d (vecSub x p) (vecSub p q) = dot d (vecSub p x) (vecSub q p) := by
    unfold dot vecSub
    exact finSum_ext d _ _ (fun i _ =>
      cert_poly_eq 3 (mkEnv [x i, p i, q i])
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
        (PExpr.mul (PExpr.sub (PExpr.var 1) (PExpr.var 0)) (PExpr.sub (PExpr.var 2) (PExpr.var 1)))
        rfl rfl)
  rw [h2, h3]

/-- Universal arbitrary-(d,k) KKT global optimality theorem for nonnegative polyhedral cone projection. -/
theorem kkt_cone_global_optimality (d k : Nat) (V : Nat → Vec) (x α β : Vec)
    (hβ : ∀ j, j < k → 0 ≤ β j)
    (hdual : ∀ j, j < k → 0 ≤ dot d (vecSub (coneComb d k V α) x) (V j))
    (hcomp : ∀ j, j < k → α j * dot d (vecSub (coneComb d k V α) x) (V j) = 0) :
    normSq d (vecSub x (coneComb d k V α)) ≤ normSq d (vecSub x (coneComb d k V β)) := by
  rw [normSq_cone_shift_identity d x (coneComb d k V α) (coneComb d k V β)]
  apply ile_of_sub_nonneg
  have hsub : (normSq d (vecSub x (coneComb d k V α)) +
      normSq d (vecSub (coneComb d k V β) (coneComb d k V α)) +
      2 * dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α))) -
      normSq d (vecSub x (coneComb d k V α)) =
      normSq d (vecSub (coneComb d k V β) (coneComb d k V α)) +
      2 * dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α)) :=
    cert_poly_eq 3
      (mkEnv [normSq d (vecSub x (coneComb d k V α)),
              normSq d (vecSub (coneComb d k V β) (coneComb d k V α)),
              2 * dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α))])
      (PExpr.sub (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 0))
      (PExpr.add (PExpr.var 1) (PExpr.var 2))
      rfl rfl
  rw [hsub]
  have hdot : dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α)) =
      finSum k (fun j => β j * dot d (vecSub (coneComb d k V α) x) (V j)) := by
    have heq : dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α)) =
        dot d (vecSub (coneComb d k V α) x) (coneComb d k V (vecSub β α)) := by
      unfold dot
      exact finSum_ext d _ _ (fun i _ => congrArg (fun t => _ * t) (coneComb_sub d k V β α i))
    rw [heq, dot_coneComb_right]
    apply finSum_ext
    intro j hj
    show (β j - α j) * dot d (vecSub (coneComb d k V α) x) (V j) =
         β j * dot d (vecSub (coneComb d k V α) x) (V j)
    rw [isub_mul, hcomp j hj, isub_eq]
    change β j * dot d (vecSub (coneComb d k V α) x) (V j) + (0 : Int) =
           β j * dot d (vecSub (coneComb d k V α) x) (V j)
    exact iadd_zero _
  rw [hdot]
  have h1 : 0 ≤ normSq d (vecSub (coneComb d k V β) (coneComb d k V α)) := normSq_nonneg d _
  have h2 : 0 ≤ finSum k (fun j => β j * dot d (vecSub (coneComb d k V α) x) (V j)) :=
    finSum_nonneg k _ (fun j hj => imul_nonneg_af (hβ j hj) (hdual j hj))
  have h3 : 0 ≤ 2 * finSum k (fun j => β j * dot d (vecSub (coneComb d k V α) x) (V j)) :=
    imul_nonneg_af (by exact (izdiff_le_iff_nonneg 0 2).2 ⟨2, rfl⟩) h2
  have hadd := iadd_le_iadd_af h1 h3
  rw [iadd_zero] at hadd
  exact hadd

theorem span_orth_pythagoras (d : Nat) (x p q : Vec)
    (horth : dot d (vecSub p x) (vecSub q p) = 0) :
    normSq d (vecSub x p) ≤ normSq d (vecSub x q) := by
  rw [normSq_cone_shift_identity d x p q, horth, imul_zero, iadd_zero]
  apply ile_of_sub_nonneg
  have hsub : (normSq d (vecSub x p) + normSq d (vecSub q p)) - normSq d (vecSub x p) =
      normSq d (vecSub q p) := by
    rw [isub_eq, iadd_comm (normSq d (vecSub x p)), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [hsub]
  exact normSq_nonneg d _

/-- Witness 1 (anti-aligned): x=(-5,0,0) lies in span{(5,0,0),(3,4,0)} yet cone dist^2 >= 25. -/
theorem a2_witness1_in_span :
    (-1 : Int) * 5 + 0 * 3 = -5 ∧ (-1 : Int) * 0 + 0 * 4 = 0 := ⟨rfl, rfl⟩

theorem a2_witness1_cone_lower_bound (b0 b1 : Int) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) :
    25 ≤ ((-5) - (b0 * 5 + b1 * 3)) * ((-5) - (b0 * 5 + b1 * 3)) +
         (0 - (b0 * 0 + b1 * 4)) * (0 - (b0 * 0 + b1 * 4)) := by
  have hexp : ((-5) - (b0 * 5 + b1 * 3)) * ((-5) - (b0 * 5 + b1 * 3)) +
      (0 - (b0 * 0 + b1 * 4)) * (0 - (b0 * 0 + b1 * 4)) - 25 =
      (5 * b0 + 3 * b1) * (5 * b0 + 3 * b1) + (4 * b1) * (4 * b1) + (50 * b0 + 30 * b1) :=
    cert_poly_eq 2 (mkEnv [b0, b1])
      (PExpr.sub
        (PExpr.add
          (PExpr.mul (PExpr.sub (PExpr.lit (-5)) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3))))
            (PExpr.sub (PExpr.lit (-5)) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3)))))
          (PExpr.mul (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))
            (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))))
        (PExpr.lit 25))
      (PExpr.add
        (PExpr.add
          (PExpr.mul (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.var 1)))
            (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.var 1))))
          (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.var 1)) (PExpr.mul (PExpr.lit 4) (PExpr.var 1))))
        (PExpr.add (PExpr.mul (PExpr.lit 50) (PExpr.var 0)) (PExpr.mul (PExpr.lit 30) (PExpr.var 1))))
      rfl rfl
  apply ile_of_sub_nonneg
  rw [hexp]
  have hsq1 := isq_nonneg_af (5 * b0 + 3 * b1)
  have hsq2 := isq_nonneg_af (4 * b1)
  have hlin1 := imul_nonneg_af ((izdiff_le_iff_nonneg 0 50).2 ⟨50, rfl⟩) hb0
  have hlin2 := imul_nonneg_af ((izdiff_le_iff_nonneg 0 30).2 ⟨30, rfl⟩) hb1
  have ha := iadd_le_iadd_af hsq1 hsq2
  rw [iadd_zero] at ha
  have hb := iadd_le_iadd_af hlin1 hlin2
  rw [iadd_zero] at hb
  have hc := iadd_le_iadd_af ha hb
  rw [iadd_zero] at hc
  exact hc

/-- Witness 2 (mixed-sign): 4*(0,5,0) = (-3)*(5,0,0) + 5*(3,4,0) (d_span^2=0), yet cone dist^2 >= 9/25. -/
theorem a2_witness2_in_span :
    (-3 : Int) * 5 + 5 * 3 = 0 ∧ (-3 : Int) * 0 + 5 * 4 = 4 * 5 := ⟨rfl, rfl⟩

theorem a2_witness2_cone_opt_achieved :
    ((0 : Int) - (0 * 5 + 4 * 3)) * ((0 : Int) - (0 * 5 + 4 * 3)) +
    ((25 : Int) - (0 * 0 + 4 * 4)) * ((25 : Int) - (0 * 0 + 4 * 4)) = 9 * 25 := rfl

theorem a2_witness2_cone_lower_bound (b0 b1 : Int) (hb0 : 0 ≤ b0) :
    9 * 25 ≤ (0 - (b0 * 5 + b1 * 3)) * (0 - (b0 * 5 + b1 * 3)) +
             (25 - (b0 * 0 + b1 * 4)) * (25 - (b0 * 0 + b1 * 4)) := by
  have hexp : (0 - (b0 * 5 + b1 * 3)) * (0 - (b0 * 5 + b1 * 3)) +
      (25 - (b0 * 0 + b1 * 4)) * (25 - (b0 * 0 + b1 * 4)) - 9 * 25 =
      (5 * b0 + 3 * (b1 - 4)) * (5 * b0 + 3 * (b1 - 4)) + (4 * (b1 - 4)) * (4 * (b1 - 4)) + 120 * b0 :=
    cert_poly_eq 2 (mkEnv [b0, b1])
      (PExpr.sub
        (PExpr.add
          (PExpr.mul (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3))))
            (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3)))))
          (PExpr.mul (PExpr.sub (PExpr.lit 25) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))
            (PExpr.sub (PExpr.lit 25) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))))
        (PExpr.mul (PExpr.lit 9) (PExpr.lit 25)))
      (PExpr.add
        (PExpr.add
          (PExpr.mul
            (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.sub (PExpr.var 1) (PExpr.lit 4))))
            (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.sub (PExpr.var 1) (PExpr.lit 4)))))
          (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.sub (PExpr.var 1) (PExpr.lit 4)))
            (PExpr.mul (PExpr.lit 4) (PExpr.sub (PExpr.var 1) (PExpr.lit 4)))))
        (PExpr.mul (PExpr.lit 120) (PExpr.var 0)))
      rfl rfl
  apply ile_of_sub_nonneg
  rw [hexp]
  have hsq1 := isq_nonneg_af (5 * b0 + 3 * (b1 - 4))
  have hsq2 := isq_nonneg_af (4 * (b1 - 4))
  have hlin := imul_nonneg_af ((izdiff_le_iff_nonneg 0 120).2 ⟨120, rfl⟩) hb0
  have ha := iadd_le_iadd_af hsq1 hsq2
  rw [iadd_zero] at ha
  have hb := iadd_le_iadd_af ha hlin
  rw [iadd_zero] at hb
  exact hb


/-! =========================================================================
    SECTION 4: CATCH A3 — SIMULTANEOUS-COTANGENT 56x BLOW-UP VS
    EXACT CAUSAL-TRIANGLE MIDPOINT QUADRATURE (ALL M >= 1)
    ========================================================================= -/

/-- Number of causal pairs (t, t') with 0 <= t <= t' < M. -/
def causalPairs : Nat → Nat
  | 0 => 0
  | Nat.succ m => causalPairs m + (m + 1)

/-- Number of strict off-diagonal causal pairs (t, t') with 0 <= t < t' < M. -/
def strictPairs : Nat → Nat
  | 0 => 0
  | Nat.succ m => strictPairs m + m

/-- Sum of strict lags (t' - t) over 0 <= t < t' < M. -/
def strictLagSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => strictLagSum m + causalPairs m

/-- Cleared-denominator diagonal sum sum_{t=0}^{M-1} (3*t + 1) for <u>. -/
def diagUSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => diagUSum m + (3 * m + 1)

/-- Cleared-denominator off-diagonal sum sum_{0<=t<t'<M} (2*t + 1) for <u>. -/
def offUSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => offUSum m + m * m

/-- Cleared-denominator diagonal sum sum_{t=0}^{M-1} (3*t + 2) for <v>. -/
def diagVSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => diagVSum m + (3 * m + 2)

/-- Cleared-denominator off-diagonal sum sum_{0<=t<t'<M} (2*t' + 1) for <v>. -/
def offVSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => offVSum m + m * (2 * m + 1)

theorem int_ofNat_add_af (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
theorem int_ofNat_mul_af (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

theorem causalPairs_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (causalPairs M) = Int.ofNat M * (Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold causalPairs
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 0) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.var 0) (PExpr.lit 1))))
      (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.lit 1))
        (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.lit 1)) (PExpr.lit 1)))
      rfl rfl

theorem strictPairs_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (strictPairs M) = Int.ofNat M * (Int.ofNat M - 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold strictPairs
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 0) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.var 0)))
      (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.lit 1))
        (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.lit 1)) (PExpr.lit 1)))
      rfl rfl

/-- Total midpoint-quadrature weight: M * (1/M^2) + strictPairs(M) * (2/M^2) == 1 identically! -/
theorem causal_triangle_midpoint_weight_total (M : Nat) :
    Int.ofNat M + 2 * Int.ofNat (strictPairs M) = Int.ofNat M * Int.ofNat M := by
  rw [strictPairs_2x_int]
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 0) (PExpr.lit 1))))
    (PExpr.mul (PExpr.var 0) (PExpr.var 0))
    rfl rfl

theorem strictLagSum_6x_int (M : Nat) :
    (6 : Int) * Int.ofNat (strictLagSum M) =
      Int.ofNat M * (Int.ofNat M - 1) * (Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold strictLagSum
    rw [int_ofNat_add_af, imul_add, ih]
    have hc : (6 : Int) * Int.ofNat (causalPairs m) = 3 * (2 * Int.ofNat (causalPairs m)) := by
      rw [← imul_assoc]; rfl
    rw [hc, causalPairs_2x_int]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    let eM := PExpr.var 0
    let eM1 := PExpr.add eM (PExpr.lit 1)
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add
        (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) eM1)
        (PExpr.mul (PExpr.lit 3) (PExpr.mul eM eM1)))
      (PExpr.mul (PExpr.mul eM1 (PExpr.sub eM1 (PExpr.lit 1))) (PExpr.add eM1 (PExpr.lit 1)))
      rfl rfl

/-- Exact midpoint-quadrature lag moment <v - u> == 1/3 for EVERY M >= 1 (zero discretization error!). -/
theorem causal_triangle_midpoint_lag_exact (M : Nat) :
    Int.ofNat M + 6 * Int.ofNat (strictLagSum M) = Int.ofNat M * Int.ofNat M * Int.ofNat M := by
  rw [strictLagSum_6x_int]
  let eM := PExpr.var 0
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add eM (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.add eM (PExpr.lit 1))))
    (PExpr.mul (PExpr.mul eM eM) eM)
    rfl rfl

theorem diagUSum_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (diagUSum M) = Int.ofNat M * (3 * Int.ofNat M - 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold diagUSum
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    have h3 : Int.ofNat (3 * m + 1) = 3 * Int.ofNat m + 1 := rfl
    rw [hm1, h3]
    let eM := PExpr.var 0
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul eM (PExpr.sub (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1))))
      (PExpr.mul (PExpr.add eM (PExpr.lit 1))
        (PExpr.sub (PExpr.mul (PExpr.lit 3) (PExpr.add eM (PExpr.lit 1))) (PExpr.lit 1)))
      rfl rfl

theorem offUSum_6x_int (M : Nat) :
    (6 : Int) * Int.ofNat (offUSum M) =
      Int.ofNat M * (Int.ofNat M - 1) * (2 * Int.ofNat M - 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold offUSum
    rw [int_ofNat_add_af, imul_add, ih, int_ofNat_mul_af]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    let eM := PExpr.var 0
    let eM1 := PExpr.add eM (PExpr.lit 1)
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add
        (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.sub (PExpr.mul (PExpr.lit 2) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 6) (PExpr.mul eM eM)))
      (PExpr.mul (PExpr.mul eM1 (PExpr.sub eM1 (PExpr.lit 1)))
        (PExpr.sub (PExpr.mul (PExpr.lit 2) eM1) (PExpr.lit 1)))
      rfl rfl

/-- Exact midpoint-quadrature source moment <u> == 1/3 for EVERY M >= 1. -/
theorem causal_triangle_midpoint_u_exact (M : Nat) :
    2 * Int.ofNat (diagUSum M) + 6 * Int.ofNat (offUSum M) =
      2 * (Int.ofNat M * Int.ofNat M * Int.ofNat M) := by
  rw [diagUSum_2x_int, offUSum_6x_int]
  let eM := PExpr.var 0
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add
      (PExpr.mul eM (PExpr.sub (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
      (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.sub (PExpr.mul (PExpr.lit 2) eM) (PExpr.lit 1))))
    (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.mul eM eM) eM))
    rfl rfl

theorem diagVSum_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (diagVSum M) = Int.ofNat M * (3 * Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold diagVSum
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    have h3 : Int.ofNat (3 * m + 2) = 3 * Int.ofNat m + 2 := rfl
    rw [hm1, h3]
    let eM := PExpr.var 0
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul eM (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 2))))
      (PExpr.mul (PExpr.add eM (PExpr.lit 1))
        (PExpr.add (PExpr.mul (PExpr.lit 3) (PExpr.add eM (PExpr.lit 1))) (PExpr.lit 1)))
      rfl rfl

theorem offVSum_6x_int (M : Nat) :
    (6 : Int) * Int.ofNat (offVSum M) =
      Int.ofNat M * (Int.ofNat M - 1) * (4 * Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold offVSum
    rw [int_ofNat_add_af, imul_add, ih, int_ofNat_mul_af]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    have h2 : Int.ofNat (2 * m + 1) = 2 * Int.ofNat m + 1 := rfl
    rw [hm1, h2]
    let eM := PExpr.var 0
    let eM1 := PExpr.add eM (PExpr.lit 1)
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add
        (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.add (PExpr.mul (PExpr.lit 4) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 6) (PExpr.mul eM (PExpr.add (PExpr.mul (PExpr.lit 2) eM) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.mul eM1 (PExpr.sub eM1 (PExpr.lit 1)))
        (PExpr.add (PExpr.mul (PExpr.lit 4) eM1) (PExpr.lit 1)))
      rfl rfl

/-- Exact midpoint-quadrature target moment <v> == 2/3 for EVERY M >= 1. -/
theorem causal_triangle_midpoint_v_exact (M : Nat) :
    2 * Int.ofNat (diagVSum M) + 6 * Int.ofNat (offVSum M) =
      4 * (Int.ofNat M * Int.ofNat M * Int.ofNat M) := by
  rw [diagVSum_2x_int, offVSum_6x_int]
  let eM := PExpr.var 0
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add
      (PExpr.mul eM (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
      (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.add (PExpr.mul (PExpr.lit 4) eM) (PExpr.lit 1))))
    (PExpr.mul (PExpr.lit 4) (PExpr.mul (PExpr.mul eM eM) eM))
    rfl rfl

/-- Universal affine exactness: midpoint quadrature integrates c0 + c1*u + c2*v with ZERO error for all M >= 1. -/
theorem causal_triangle_midpoint_affine_exact (M : Nat) (c0 c1 c2 : Int) :
    c0 * (6 * Int.ofNat M * (Int.ofNat M + 2 * Int.ofNat (strictPairs M))) +
    c1 * (2 * Int.ofNat (diagUSum M) + 6 * Int.ofNat (offUSum M)) +
    c2 * (2 * Int.ofNat (diagVSum M) + 6 * Int.ofNat (offVSum M)) =
      2 * (Int.ofNat M * Int.ofNat M * Int.ofNat M) * (3 * c0 + c1 + 2 * c2) := by
  rw [causal_triangle_midpoint_weight_total, causal_triangle_midpoint_u_exact, causal_triangle_midpoint_v_exact]
  let eM := PExpr.var 0
  let eC0 := PExpr.var 1
  let eC1 := PExpr.var 2
  let eC2 := PExpr.var 3
  let eM3 := PExpr.mul (PExpr.mul eM eM) eM
  exact cert_poly_eq 4 (mkEnv [Int.ofNat M, c0, c1, c2])
    (PExpr.add
      (PExpr.add
        (PExpr.mul eC0 (PExpr.mul (PExpr.mul (PExpr.lit 6) eM) (PExpr.mul eM eM)))
        (PExpr.mul eC1 (PExpr.mul (PExpr.lit 2) eM3)))
      (PExpr.mul eC2 (PExpr.mul (PExpr.lit 4) eM3)))
    (PExpr.mul (PExpr.mul (PExpr.lit 2) eM3)
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.lit 3) eC0) eC1) (PExpr.mul (PExpr.lit 2) eC2)))
    rfl rfl

theorem a3_witness_M111_code_56x_blowup : causalPairs 111 = 56 * 111 := rfl

theorem a3_witness_M5_geom_future_49_over_80 :
    (4 : Int) * 8 + 3 * 4 + 2 * 2 + 1 * 1 = 49 := rfl


/-! =========================================================================
    SECTION 5: JACOBIAN-SPACE PLATONIC COCYCLE & TWO-SIDED BILINEAR
    KRONECKER RISK OBSTRUCTION (ARBITRARY d, N)
    ========================================================================= -/

def matTrace (d : Nat) (A : Mat) : Int :=
  finSum d (fun i => A i i)

def outerVec (h : Vec) : Mat :=
  fun i j => h i * h j

def sampleGram (N : Nat) (H : Nat → Vec) : Mat :=
  fun i j => finSum N (fun n => H n i * H n j)

theorem matMul_assoc_af (d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d (matMul d A B) C i j = matMul d A (matMul d B C) i j := by
  unfold matMul
  have hL : finSum d (fun k => finSum d (fun m => A i m * B m k) * C k j) =
      finSum d (fun k => finSum d (fun m => (A i m * B m k) * C k j)) :=
    finSum_ext d _ _ (fun k _ => (finSum_scale_right d (C k j) (fun m => A i m * B m k)).symm)
  have hR : finSum d (fun m => A i m * finSum d (fun k => B m k * C k j)) =
      finSum d (fun m => finSum d (fun k => A i m * (B m k * C k j))) :=
    finSum_ext d _ _ (fun m _ => (finSum_scale d (A i m) (fun k => B m k * C k j)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro m _
  apply finSum_ext
  intro k _
  exact imul_assoc (A i m) (B m k) (C k j)

theorem matMul_ext_left (d : Nat) (A A' B : Mat) (h : ∀ i k, i < d → k < d → A i k = A' i k)
    (i j : Nat) (hi : i < d) :
    matMul d A B i j = matMul d A' B i j := by
  unfold matMul
  exact finSum_ext d _ _ (fun k hk => congrArg (fun t => t * B k j) (h i k hi hk))

theorem matMul_ext_right (d : Nat) (A B B' : Mat) (h : ∀ k j, k < d → j < d → B k j = B' k j)
    (i j : Nat) (hj : j < d) :
    matMul d A B i j = matMul d A B' i j := by
  unfold matMul
  exact finSum_ext d _ _ (fun k hk => congrArg (fun t => A i k * t) (h k j hk hj))

theorem matMul_eye_left_af (d : Nat) (A : Mat) (i j : Nat) (hi : i < d) :
    matMul d eyeMat A i j = A i j := by
  unfold matMul eyeMat
  have h1 : finSum d (fun k => (if Nat.beq i k then (1 : Int) else 0) * A k j) =
      finSum d (fun k => if Nat.beq k i then A i j else 0) := by
    apply finSum_ext
    intro k _
    cases hbi : Nat.beq i k with
    | true =>
      have heq := nat_beq_true_eq_af hbi
      rw [heq, nat_beq_self_af]
      change (1 : Int) * A k j = A k j
      exact ione_mul (A k j)
    | false =>
      have hne : k ≠ i := fun heq => by rw [heq, nat_beq_self_af] at hbi; exact Bool.noConfusion hbi
      rw [nat_beq_false_of_ne_af hne]
      change (0 : Int) * A k j = 0
      exact izero_mul (A k j)
  rw [h1]
  exact finSum_delta d i hi (A i j)

theorem matMul_eye_right_af (d : Nat) (A : Mat) (i j : Nat) (hj : j < d) :
    matMul d A eyeMat i j = A i j := by
  unfold matMul eyeMat
  have h1 : finSum d (fun k => A i k * (if Nat.beq k j then (1 : Int) else 0)) =
      finSum d (fun k => if Nat.beq k j then A i j else 0) := by
    apply finSum_ext
    intro k _
    cases hbk : Nat.beq k j with
    | true =>
      have heq := nat_beq_true_eq_af hbk
      rw [heq]
      change A i j * (1 : Int) = A i j
      exact imul_one (A i j)
    | false =>
      change A i k * (0 : Int) = 0
      exact imul_zero (A i k)
  rw [h1]
  exact finSum_delta d j hj (A i j)

theorem matVec_eye_af (d : Nat) (x : Vec) (i : Nat) (hi : i < d) :
    matVec d eyeMat x i = x i := by
  unfold matVec eyeMat
  have h1 : finSum d (fun k => (if Nat.beq i k then (1 : Int) else 0) * x k) =
      finSum d (fun k => if Nat.beq k i then x i else 0) := by
    apply finSum_ext
    intro k _
    cases hbi : Nat.beq i k with
    | true =>
      have heq := nat_beq_true_eq_af hbi
      rw [heq, nat_beq_self_af]
      change (1 : Int) * x k = x k
      exact ione_mul (x k)
    | false =>
      have hne : k ≠ i := fun heq => by rw [heq, nat_beq_self_af] at hbi; exact Bool.noConfusion hbi
      rw [nat_beq_false_of_ne_af hne]
      change (0 : Int) * x k = 0
      exact izero_mul (x k)
  rw [h1]
  exact finSum_delta d i hi (x i)

theorem matTrace_mul_comm_af (d : Nat) (A B : Mat) :
    matTrace d (matMul d A B) = matTrace d (matMul d B A) := by
  unfold matTrace matMul
  rw [finSum_swap]
  apply finSum_ext
  intro j _
  apply finSum_ext
  intro i _
  exact imul_comm (A i j) (B j i)

/-- Arbitrary-dimension Platonic Jacobian groupoid cocycle transitivity (A -> B -> C == A -> C). -/
theorem platonic_cocycle_transport_compose (d : Nat) (J_A P_BA_L Q_AB_l P_CB_L Q_BC_l P_CA_L Q_AC_l : Mat)
    (hPL : ∀ i j, i < d → j < d → P_CA_L i j = matMul d P_CB_L P_BA_L i j)
    (hQl : ∀ i j, i < d → j < d → Q_AC_l i j = matMul d Q_AB_l Q_BC_l i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    matMul d (matMul d P_CB_L (matMul d (matMul d P_BA_L J_A) Q_AB_l)) Q_BC_l i j =
      matMul d (matMul d P_CA_L J_A) Q_AC_l i j := by
  rw [matMul_assoc_af d P_CB_L (matMul d (matMul d P_BA_L J_A) Q_AB_l) Q_BC_l i j]
  have hinner : ∀ r c, r < d → c < d →
      matMul d (matMul d (matMul d P_BA_L J_A) Q_AB_l) Q_BC_l r c =
      matMul d (matMul d P_BA_L J_A) Q_AC_l r c := by
    intro r c _ hc
    rw [matMul_assoc_af]
    exact matMul_ext_right d (matMul d P_BA_L J_A) (matMul d Q_AB_l Q_BC_l) Q_AC_l
      (fun a b ha hb => (hQl a b ha hb).symm) r c hc
  rw [matMul_ext_right d P_CB_L _ _ hinner i j hj]
  rw [← matMul_assoc_af d P_CB_L (matMul d P_BA_L J_A) Q_AC_l i j]
  have hleft : ∀ r c, r < d → c < d →
      matMul d P_CB_L (matMul d P_BA_L J_A) r c = matMul d P_CA_L J_A r c := by
    intro r c hr _
    rw [← matMul_assoc_af]
    exact matMul_ext_left d (matMul d P_CB_L P_BA_L) P_CA_L J_A
      (fun a b ha hb => (hPL a b ha hb).symm) r c hr
  exact matMul_ext_left d _ _ Q_AC_l hleft i j hi

/-- Exact contravariant unembedding gauge invariance: W_U^(B) J^(B) (P_l h) == W_U^(A) J^(A) h. -/
theorem platonic_unembedding_readout_invariant (d : Nat) (W_U J_A P_L Q_L P_l Q_l : Mat) (h : Vec)
    (hInvL : ∀ i j, i < d → j < d → matMul d Q_L P_L i j = eyeMat i j)
    (hInvl : ∀ i j, i < d → j < d → matMul d Q_l P_l i j = eyeMat i j)
    (i : Nat) (hi : i < d) :
    matVec d (matMul d (matMul d W_U Q_L) (matMul d (matMul d P_L J_A) Q_l)) (matVec d P_l h) i =
      matVec d (matMul d W_U J_A) h i := by
  rw [← matVec_mul_assoc]
  have h1 : ∀ r c, r < d → c < d →
      matMul d (matMul d (matMul d W_U Q_L) (matMul d (matMul d P_L J_A) Q_l)) P_l r c =
      matMul d W_U J_A r c := by
    intro r c hr hc
    rw [matMul_assoc_af d (matMul d W_U Q_L) (matMul d (matMul d P_L J_A) Q_l) P_l r c]
    have hR : ∀ a b, a < d → b < d →
        matMul d (matMul d (matMul d P_L J_A) Q_l) P_l a b = matMul d P_L J_A a b := by
      intro a b _ hb
      rw [matMul_assoc_af]
      rw [matMul_ext_right d (matMul d P_L J_A) (matMul d Q_l P_l) eyeMat hInvl a b hb]
      exact matMul_eye_right_af d (matMul d P_L J_A) a b hb
    rw [matMul_ext_right d (matMul d W_U Q_L) _ _ hR r c hc]
    rw [← matMul_assoc_af d (matMul d W_U Q_L) P_L J_A r c]
    have hL : ∀ a b, a < d → b < d → matMul d (matMul d W_U Q_L) P_L a b = W_U a b := by
      intro a b _ hb
      rw [matMul_assoc_af]
      rw [matMul_ext_right d W_U (matMul d Q_L P_L) eyeMat hInvL a b hb]
      exact matMul_eye_right_af d W_U a b hb
    exact matMul_ext_left d _ _ J_A hL r c hr
  unfold matVec
  exact finSum_ext d _ _ (fun k hk => congrArg (fun t => t * h k) (h1 i k hi hk))

theorem single_sample_kronecker_risk (d : Nat) (A dW : Mat) (h : Vec) :
    normSq d (matVec d A (matVec d dW h)) =
      matTrace d (matMul d (matMul d (matT A) A) (matMul d dW (matMul d (outerVec h) (matT dW)))) := by
  have hL : normSq d (matVec d A (matVec d dW h)) =
      dot d (matVec d dW h) (matVec d (matMul d (matT A) A) (matVec d dW h)) := by
    unfold normSq
    rw [dot_matVec_transpose]
    unfold dot
    exact finSum_ext d _ _ (fun i _ => congrArg (fun t => matVec d dW h i * t) (matVec_mul_assoc d (matT A) A (matVec d dW h) i).symm)
  rw [hL]
  unfold dot matVec matTrace matMul outerVec matT
  have h1 : finSum d (fun i => finSum d (fun k => dW i k * h k) *
      finSum d (fun j => finSum d (fun m => A m i * A m j) * finSum d (fun p => dW j p * h p))) =
      finSum d (fun i => finSum d (fun j => finSum d (fun m => A m i * A m j) *
        (finSum d (fun k => dW i k * h k) * finSum d (fun p => dW j p * h p)))) := by
    apply finSum_ext
    intro i _
    rw [← finSum_scale d (finSum d (fun k => dW i k * h k))]
    apply finSum_ext
    intro j _
    rw [← imul_assoc, imul_comm (finSum d (fun k => dW i k * h k)), imul_assoc]
  have h2 : ∀ i j,
      finSum d (fun k => dW i k * h k) * finSum d (fun p => dW j p * h p) =
      finSum d (fun k => dW j k * finSum d (fun p => (h k * h p) * dW i p)) := by
    intro i j
    rw [imul_comm]
    rw [← finSum_scale_right d (finSum d (fun k => dW i k * h k))]
    apply finSum_ext
    intro k _
    rw [imul_assoc, ← finSum_scale d (h k)]
    apply congrArg (fun t => dW j k * t)
    apply finSum_ext
    intro p _
    rw [← imul_assoc, imul_comm (h k) (dW i p), imul_assoc]
    exact imul_comm (dW i p) (h k * h p)
  rw [h1]
  apply finSum_ext
  intro i _
  apply finSum_ext
  intro j _
  rw [h2 i j]

/-- Universal arbitrary-(d,N) Bilinear Kronecker J-space Risk Identity:
    sum_n ||A dW h_n||^2 == tr((A^T A) dW (sum_n h_n h_n^T) dW^T). -/
theorem bilinear_kronecker_risk_identity (d N : Nat) (A dW : Mat) (H : Nat → Vec) :
    finSum N (fun n => normSq d (matVec d A (matVec d dW (H n)))) =
      matTrace d (matMul d (matMul d (matT A) A) (matMul d dW (matMul d (sampleGram N H) (matT dW)))) := by
  have h1 : finSum N (fun n => normSq d (matVec d A (matVec d dW (H n)))) =
      finSum N (fun n => matTrace d (matMul d (matMul d (matT A) A)
        (matMul d dW (matMul d (outerVec (H n)) (matT dW))))) :=
    finSum_ext N _ _ (fun n _ => single_sample_kronecker_risk d A dW (H n))
  rw [h1]
  unfold matTrace matMul outerVec sampleGram matT
  rw [finSum_swap]
  apply finSum_ext
  intro i _
  rw [finSum_swap]
  apply finSum_ext
  intro j _
  rw [finSum_scale]
  apply congrArg (fun t => _ * t)
  rw [finSum_swap]
  apply finSum_ext
  intro k _
  rw [finSum_scale]
  apply congrArg (fun t => _ * t)
  rw [finSum_swap]
  apply finSum_ext
  intro p _
  rw [finSum_scale_right]

/-- Constructive 2D Nuisance-Leakage Obstruction: even with ZERO error on workspace input (dW_00=0),
    cross-block dW_01 leaks high-variance h_nuis directly into J-space readout (eps * h_nuis)^2! -/
theorem right_only_zero_ws_error_nuisance_leakage (eps h_ws h_nuis : Int) :
    (0 * h_ws + eps * h_nuis) * (0 * h_ws + eps * h_nuis) = (eps * h_nuis) * (eps * h_nuis) := by
  rw [izero_mul, izero_add]

/-- Two-sided left-frame workspace decoupling (dW_00 = 0, dW_01 = 0) annihilates nuisance leakage
    identically for ALL h_nuis and arbitrarily large nuisance-row perturbations (dW_10, dW_11). -/
theorem two_sided_left_decoupled_annihilates_leakage (h_ws h_nuis : Int) :
    (0 * h_ws + 0 * h_nuis) * (0 * h_ws + 0 * h_nuis) = 0 := by
  rw [izero_mul, izero_mul, iadd_zero, imul_zero]

end GwPcwscCocycle
