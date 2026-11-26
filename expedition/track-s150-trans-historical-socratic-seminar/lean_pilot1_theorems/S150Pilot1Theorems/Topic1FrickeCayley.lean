/-
  S150Pilot1Theorems/Topic1FrickeCayley.lean

  Topic 1 (`continuum`) — Unified Fricke–Cayley Discriminant Theorem Across
  Definite Hurwitz/Lipschitz Quaternion Orders & Split GL_2(Z) Continued-Fraction
  Transpose Pairs:
    kappa(a, b, x, y, z) = 4*a*b - b*x^2 - a*y^2 - z^2 + x*y*z.
-/

import S150Pilot1Theorems.IntPoly

namespace S150Pilot1Theorems

/-- Universal Fricke–Cayley discriminant polynomial over `Int`. -/
def frickeDisc (a b x y z : Int) : Int :=
  4 * a * b - b * x * x - a * y * y - z * z + x * y * z

/-- Exact homogeneity under doubled Hurwitz coordinates:
    `kappa(4a, 4b, 2x, 2y, 4z) = 16 * kappa(a, b, x, y, z)`. -/
theorem t1_fricke_homogeneity_16 (a b x y z : Int) :
    frickeDisc (4 * a) (4 * b) (2 * x) (2 * y) (4 * z) = 16 * frickeDisc a b x y z := by
  let env := [a, b, x, y, z]
  let va := PExpr.var 0; let vb := PExpr.var 1
  let vx := PExpr.var 2; let vy := PExpr.var 3; let vz := PExpr.var 4
  let disc (pa pb px py pz : PExpr) : PExpr :=
    4 * pa * pb - pb * px * px - pa * py * py - pz * pz + px * py * pz
  exact poly_eq_of_norm_eq env
    (disc (4 * va) (4 * vb) (2 * vx) (2 * vy) (4 * vz))
    (16 * disc va vb vx vy vz)
    rfl

/-! ### Part 1A: Definite Hurwitz / `SU(2)` Quaternion Order Side -/

structure Quat4Z where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq

def quatConj4 (q : Quat4Z) : Quat4Z := ⟨q.w, -q.x, -q.y, -q.z⟩

def quatSub4 (p q : Quat4Z) : Quat4Z := ⟨p.w - q.w, p.x - q.x, p.y - q.y, p.z - q.z⟩

def quatMul4 (p q : Quat4Z) : Quat4Z :=
  ⟨ p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z
  , p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y
  , p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x
  , p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w ⟩

def quatNormSq4 (q : Quat4Z) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

def quatDot4 (p q : Quat4Z) : Int :=
  p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z

def crossSq3 (p q : Quat4Z) : Int :=
  let cx := p.y * q.z - p.z * q.y
  let cy := p.z * q.x - p.x * q.z
  let cz := p.x * q.y - p.y * q.x
  cx * cx + cy * cy + cz * cz

/-- **Definite Fricke–Quaternion Commutator Identity**:
    For all doubled-coordinate quaternions `A, B ∈ Z^4`,
    `frickeDisc ||A||^2 ||B||^2 (2*A.w) (2*B.w) (2*(AB).w) = ||AB - BA||^2 = 4 * ||A_vec × B_vec||^2`. -/
theorem t1_fricke_definite_commutator_exact (A B : Quat4Z) :
    let nA := quatNormSq4 A
    let nB := quatNormSq4 B
    let z2 := (quatMul4 A B).w
    frickeDisc nA nB (2 * A.w) (2 * B.w) (2 * z2) = quatNormSq4 (quatSub4 (quatMul4 A B) (quatMul4 B A)) ∧
    quatNormSq4 (quatSub4 (quatMul4 A B) (quatMul4 B A)) = 4 * crossSq3 A B := by
  let env := [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z]
  let a0 := PExpr.var 0; let a1 := PExpr.var 1; let a2 := PExpr.var 2; let a3 := PExpr.var 3
  let b0 := PExpr.var 4; let b1 := PExpr.var 5; let b2 := PExpr.var 6; let b3 := PExpr.var 7
  let pnA := a0*a0 + a1*a1 + a2*a2 + a3*a3
  let pnB := b0*b0 + b1*b1 + b2*b2 + b3*b3
  let pz2 := a0*b0 - a1*b1 - a2*b2 - a3*b3
  let px := 2 * a0; let py := 2 * b0; let pz := 2 * pz2
  let lhs := 4 * pnA * pnB - pnB * px * px - pnA * py * py - pz * pz + px * py * pz
  let d1 := (a0*b1 + a1*b0 + a2*b3 - a3*b2) - (b0*a1 + b1*a0 + b2*a3 - b3*a2)
  let d2 := (a0*b2 - a1*b3 + a2*b0 + a3*b1) - (b0*a2 - b1*a3 + b2*a0 + b3*a1)
  let d3 := (a0*b3 + a1*b2 - a2*b1 + a3*b0) - (b0*a3 + b1*a2 - b2*a1 + b3*a0)
  let mid := (pz2 - (b0*a0 - b1*a1 - b2*a2 - b3*a3)) * (pz2 - (b0*a0 - b1*a1 - b2*a2 - b3*a3)) + d1*d1 + d2*d2 + d3*d3
  let cx := a2*b3 - a3*b2; let cy := a3*b1 - a1*b3; let cz := a1*b2 - a2*b1
  let rhs := 4 * (cx*cx + cy*cy + cz*cz)
  exact ⟨poly_eq_of_norm_eq env lhs mid rfl, poly_eq_of_norm_eq env mid rhs rfl⟩

/-- **Multiplicative Group-Commutator Scalar Part & Norm Law**:
    `Re(A B conj(A) conj(B)) = ||A||^2 ||B||^2 - 2 * ||A_vec × B_vec||^2`, so in Hurwitz
    units (`||A||^2 = 4a, ||B||^2 = 4b, crossSq3 = 8D`), `Re(g h g_bar h_bar) = ab - D`
    and `trd[g, h] = 2 - kappa / (ab)`. -/
theorem t1_hurwitz_group_commutator_trace (A B : Quat4Z) :
    (quatMul4 (quatMul4 A B) (quatMul4 (quatConj4 A) (quatConj4 B))).w =
      quatNormSq4 A * quatNormSq4 B - 2 * crossSq3 A B ∧
    quatDot4 (quatMul4 A B) (quatMul4 B A) =
      quatNormSq4 A * quatNormSq4 B - 2 * crossSq3 A B := by
  let env := [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z]
  let a0 := PExpr.var 0; let a1 := PExpr.var 1; let a2 := PExpr.var 2; let a3 := PExpr.var 3
  let b0 := PExpr.var 4; let b1 := PExpr.var 5; let b2 := PExpr.var 6; let b3 := PExpr.var 7
  let ab0 := a0*b0 - a1*b1 - a2*b2 - a3*b3
  let ab1 := a0*b1 + a1*b0 + a2*b3 - a3*b2
  let ab2 := a0*b2 - a1*b3 + a2*b0 + a3*b1
  let ab3 := a0*b3 + a1*b2 - a2*b1 + a3*b0
  let ba0 := b0*a0 - b1*a1 - b2*a2 - b3*a3
  let ba1 := b0*a1 + b1*a0 + b2*a3 - b3*a2
  let ba2 := b0*a2 - b1*a3 + b2*a0 + b3*a1
  let ba3 := b0*a3 + b1*a2 - b2*a1 + b3*a0
  let ca0 := a0; let ca1 := -a1; let ca2 := -a2; let ca3 := -a3
  let cb0 := b0; let cb1 := -b1; let cb2 := -b2; let cb3 := -b3
  let cab0 := ca0*cb0 - ca1*cb1 - ca2*cb2 - ca3*cb3
  let cab1 := ca0*cb1 + ca1*cb0 + ca2*cb3 - ca3*cb2
  let cab2 := ca0*cb2 - ca1*cb3 + ca2*cb0 + ca3*cb1
  let cab3 := ca0*cb3 + ca1*cb2 - ca2*cb1 + ca3*cb0
  let lhs1 := ab0*cab0 - ab1*cab1 - ab2*cab2 - ab3*cab3
  let lhs2 := ab0*ba0 + ab1*ba1 + ab2*ba2 + ab3*ba3
  let pnA := a0*a0 + a1*a1 + a2*a2 + a3*a3
  let pnB := b0*b0 + b1*b1 + b2*b2 + b3*b3
  let cx := a2*b3 - a3*b2; let cy := a3*b1 - a1*b3; let cz := a1*b2 - a2*b1
  let rhs := pnA * pnB - 2 * (cx*cx + cy*cy + cz*cz)
  exact ⟨poly_eq_of_norm_eq env lhs1 rhs rfl, poly_eq_of_norm_eq env lhs2 rhs rfl⟩

structure Mat3Z where
  m00 : Int; m01 : Int; m02 : Int
  m10 : Int; m11 : Int; m12 : Int
  m20 : Int; m21 : Int; m22 : Int
  deriving Repr, DecidableEq

/-- Unnormalized integer `SO(3)` rotation numerator matrix (`||q||^2 * R_q`). -/
def so3Unnorm (q : Quat4Z) : Mat3Z :=
  let w := q.w; let x := q.x; let y := q.y; let z := q.z
  { m00 := w*w + x*x - y*y - z*z, m01 := 2*(x*y - w*z),         m02 := 2*(x*z + w*y)
  , m10 := 2*(x*y + w*z),         m11 := w*w - x*x + y*y - z*z, m12 := 2*(y*z - w*x)
  , m20 := 2*(x*z - w*y),         m21 := 2*(y*z + w*x),         m22 := w*w - x*x - y*y + z*z }

def matMul3 (A B : Mat3Z) : Mat3Z :=
  { m00 := A.m00*B.m00 + A.m01*B.m10 + A.m02*B.m20
  , m01 := A.m00*B.m01 + A.m01*B.m11 + A.m02*B.m21
  , m02 := A.m00*B.m02 + A.m01*B.m12 + A.m02*B.m22
  , m10 := A.m10*B.m00 + A.m11*B.m10 + A.m12*B.m20
  , m11 := A.m10*B.m01 + A.m11*B.m11 + A.m12*B.m21
  , m12 := A.m10*B.m02 + A.m11*B.m12 + A.m12*B.m22
  , m20 := A.m20*B.m00 + A.m21*B.m10 + A.m22*B.m20
  , m21 := A.m20*B.m01 + A.m21*B.m11 + A.m22*B.m21
  , m22 := A.m20*B.m02 + A.m21*B.m12 + A.m22*B.m22 }

def matSub3 (A B : Mat3Z) : Mat3Z :=
  { m00 := A.m00 - B.m00, m01 := A.m01 - B.m01, m02 := A.m02 - B.m02
  , m10 := A.m10 - B.m10, m11 := A.m11 - B.m11, m12 := A.m12 - B.m12
  , m20 := A.m20 - B.m20, m21 := A.m21 - B.m21, m22 := A.m22 - B.m22 }

def frobSq3 (A : Mat3Z) : Int :=
  A.m00*A.m00 + A.m01*A.m01 + A.m02*A.m02 +
  A.m10*A.m10 + A.m11*A.m11 + A.m12*A.m12 +
  A.m20*A.m20 + A.m21*A.m21 + A.m22*A.m22

private theorem so3Unnorm_hom (A B : Quat4Z) :
    so3Unnorm (quatMul4 A B) = matMul3 (so3Unnorm A) (so3Unnorm B) := by
  let env := [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z]
  let a0 := PExpr.var 0; let a1 := PExpr.var 1; let a2 := PExpr.var 2; let a3 := PExpr.var 3
  let b0 := PExpr.var 4; let b1 := PExpr.var 5; let b2 := PExpr.var 6; let b3 := PExpr.var 7
  let p0 := a0*b0 - a1*b1 - a2*b2 - a3*b3
  let p1 := a0*b1 + a1*b0 + a2*b3 - a3*b2
  let p2 := a0*b2 - a1*b3 + a2*b0 + a3*b1
  let p3 := a0*b3 + a1*b2 - a2*b1 + a3*b0
  let ra00 := a0*a0 + a1*a1 - a2*a2 - a3*a3; let ra01 := 2*(a1*a2 - a0*a3); let ra02 := 2*(a1*a3 + a0*a2)
  let ra10 := 2*(a1*a2 + a0*a3); let ra11 := a0*a0 - a1*a1 + a2*a2 - a3*a3; let ra12 := 2*(a2*a3 - a0*a1)
  let ra20 := 2*(a1*a3 - a0*a2); let ra21 := 2*(a2*a3 + a0*a1); let ra22 := a0*a0 - a1*a1 - a2*a2 + a3*a3
  let rb00 := b0*b0 + b1*b1 - b2*b2 - b3*b3; let rb01 := 2*(b1*b2 - b0*b3); let rb02 := 2*(b1*b3 + b0*b2)
  let rb10 := 2*(b1*b2 + b0*b3); let rb11 := b0*b0 - b1*b1 + b2*b2 - b3*b3; let rb12 := 2*(b2*b3 - b0*b1)
  let rb20 := 2*(b1*b3 - b0*b2); let rb21 := 2*(b2*b3 + b0*b1); let rb22 := b0*b0 - b1*b1 - b2*b2 + b3*b3
  have e00 : (so3Unnorm (quatMul4 A B)).m00 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m00 :=
    poly_eq_of_norm_eq env (p0*p0 + p1*p1 - p2*p2 - p3*p3) (ra00*rb00 + ra01*rb10 + ra02*rb20) rfl
  have e01 : (so3Unnorm (quatMul4 A B)).m01 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m01 :=
    poly_eq_of_norm_eq env (2*(p1*p2 - p0*p3)) (ra00*rb01 + ra01*rb11 + ra02*rb21) rfl
  have e02 : (so3Unnorm (quatMul4 A B)).m02 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m02 :=
    poly_eq_of_norm_eq env (2*(p1*p3 + p0*p2)) (ra00*rb02 + ra01*rb12 + ra02*rb22) rfl
  have e10 : (so3Unnorm (quatMul4 A B)).m10 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m10 :=
    poly_eq_of_norm_eq env (2*(p1*p2 + p0*p3)) (ra10*rb00 + ra11*rb10 + ra12*rb20) rfl
  have e11 : (so3Unnorm (quatMul4 A B)).m11 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m11 :=
    poly_eq_of_norm_eq env (p0*p0 - p1*p1 + p2*p2 - p3*p3) (ra10*rb01 + ra11*rb11 + ra12*rb21) rfl
  have e12 : (so3Unnorm (quatMul4 A B)).m12 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m12 :=
    poly_eq_of_norm_eq env (2*(p2*p3 - p0*p1)) (ra10*rb02 + ra11*rb12 + ra12*rb22) rfl
  have e20 : (so3Unnorm (quatMul4 A B)).m20 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m20 :=
    poly_eq_of_norm_eq env (2*(p1*p3 - p0*p2)) (ra20*rb00 + ra21*rb10 + ra22*rb20) rfl
  have e21 : (so3Unnorm (quatMul4 A B)).m21 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m21 :=
    poly_eq_of_norm_eq env (2*(p2*p3 + p0*p1)) (ra20*rb01 + ra21*rb11 + ra22*rb21) rfl
  have e22 : (so3Unnorm (quatMul4 A B)).m22 = (matMul3 (so3Unnorm A) (so3Unnorm B)).m22 :=
    poly_eq_of_norm_eq env (p0*p0 - p1*p1 - p2*p2 + p3*p3) (ra20*rb02 + ra21*rb12 + ra22*rb22) rfl
  cases hs1 : so3Unnorm (quatMul4 A B)
  cases hs2 : matMul3 (so3Unnorm A) (so3Unnorm B)
  rw [hs1, hs2] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  dsimp only at e00 e01 e02 e10 e11 e12 e20 e21 e22
  subst e00 e01 e02 e10 e11 e12 e20 e21 e22
  rfl

private theorem frobSq3_so3Unnorm_diff (P Q : Quat4Z) :
    let nP := quatNormSq4 P
    let nQ := quatNormSq4 Q
    let dPQ := quatDot4 P Q
    frobSq3 (matSub3 (so3Unnorm P) (so3Unnorm Q)) =
      3 * (nP - nQ) * (nP - nQ) + 8 * (nP * nQ - dPQ * dPQ) := by
  let env := [P.w, P.x, P.y, P.z, Q.w, Q.x, Q.y, Q.z]
  let p0 := PExpr.var 0; let p1 := PExpr.var 1; let p2 := PExpr.var 2; let p3 := PExpr.var 3
  let q0 := PExpr.var 4; let q1 := PExpr.var 5; let q2 := PExpr.var 6; let q3 := PExpr.var 7
  let d00 := (p0*p0 + p1*p1 - p2*p2 - p3*p3) - (q0*q0 + q1*q1 - q2*q2 - q3*q3)
  let d01 := 2*(p1*p2 - p0*p3) - 2*(q1*q2 - q0*q3)
  let d02 := 2*(p1*p3 + p0*p2) - 2*(q1*q3 + q0*q2)
  let d10 := 2*(p1*p2 + p0*p3) - 2*(q1*q2 + q0*q3)
  let d11 := (p0*p0 - p1*p1 + p2*p2 - p3*p3) - (q0*q0 - q1*q1 + q2*q2 - q3*q3)
  let d12 := 2*(p2*p3 - p0*p1) - 2*(q2*q3 - q0*q1)
  let d20 := 2*(p1*p3 - p0*p2) - 2*(q1*q3 - q0*q2)
  let d21 := 2*(p2*p3 + p0*p1) - 2*(q2*q3 + q0*q1)
  let d22 := (p0*p0 - p1*p1 - p2*p2 + p3*p3) - (q0*q0 - q1*q1 - q2*q2 + q3*q3)
  let lhs := d00*d00 + d01*d01 + d02*d02 + d10*d10 + d11*d11 + d12*d12 + d20*d20 + d21*d21 + d22*d22
  let nP := p0*p0 + p1*p1 + p2*p2 + p3*p3
  let nQ := q0*q0 + q1*q1 + q2*q2 + q3*q3
  let dt := p0*q0 + p1*q1 + p2*q2 + p3*q3
  let rhs := 3 * (nP - nQ) * (nP - nQ) + 8 * (nP * nQ - dt * dt)
  exact poly_eq_of_norm_eq env lhs rhs rfl

private theorem quatNormSq4_mul (A B : Quat4Z) :
    quatNormSq4 (quatMul4 A B) = quatNormSq4 A * quatNormSq4 B := by
  let env := [A.w, A.x, A.y, A.z, B.w, B.x, B.y, B.z]
  let a0 := PExpr.var 0; let a1 := PExpr.var 1; let a2 := PExpr.var 2; let a3 := PExpr.var 3
  let b0 := PExpr.var 4; let b1 := PExpr.var 5; let b2 := PExpr.var 6; let b3 := PExpr.var 7
  let p0 := a0*b0 - a1*b1 - a2*b2 - a3*b3
  let p1 := a0*b1 + a1*b0 + a2*b3 - a3*b2
  let p2 := a0*b2 - a1*b3 + a2*b0 + a3*b1
  let p3 := a0*b3 + a1*b2 - a2*b1 + a3*b0
  exact poly_eq_of_norm_eq env (p0*p0 + p1*p1 + p2*p2 + p3*p3)
    ((a0*a0 + a1*a1 + a2*a2 + a3*a3) * (b0*b0 + b1*b1 + b2*b2 + b3*b3)) rfl

/-- **Exact `SO(3)` Frobenius Commutator Law**:
    `||R_A R_B - R_B R_A||_F^2 = 32 * crossSq3(A, B) * (||A||^2 ||B||^2 - crossSq3(A, B))`,
    giving `F_cleared = 8 * D * (2 * a * b - D)` for Hurwitz units (`||A||^2 = 4a, ||B||^2 = 4b, crossSq3 = 8D`). -/
theorem t1_so3_frobenius_commutator_exact (A B : Quat4Z) :
    frobSq3 (matSub3 (matMul3 (so3Unnorm A) (so3Unnorm B)) (matMul3 (so3Unnorm B) (so3Unnorm A))) =
      32 * crossSq3 A B * (quatNormSq4 A * quatNormSq4 B - crossSq3 A B) := by
  rw [← so3Unnorm_hom A B, ← so3Unnorm_hom B A]
  rw [frobSq3_so3Unnorm_diff (quatMul4 A B) (quatMul4 B A)]
  rw [quatNormSq4_mul A B, quatNormSq4_mul B A, Int.mul_comm (quatNormSq4 B) (quatNormSq4 A)]
  rw [(t1_hurwitz_group_commutator_trace A B).2]
  let N := quatNormSq4 A * quatNormSq4 B
  let C := crossSq3 A B
  let env := [N, C]
  let vN := PExpr.var 0; let vC := PExpr.var 1
  exact poly_eq_of_norm_eq env
    (3 * (vN - vN) * (vN - vN) + 8 * (vN * vN - (vN - 2 * vC) * (vN - 2 * vC)))
    (32 * vC * (vN - vC))
    rfl

/-- **`SO(3)` Parity-Transfer Law**:
    `F_cleared = 8 * D * (2 * ab - D)` satisfies `F_cleared % 16 = (8 * D) % 16` for all `ab, D ∈ Z`. -/
theorem t1_so3_parity_transfer_mod16 (ab D : Int) :
    (8 * D * (2 * ab - D)) % 16 = (8 * D) % 16 := by
  have hexp : 8 * D * (2 * ab - D) = 16 * (D * ab) - 8 * (D * D) := by
    let env := [ab, D]
    exact poly_eq_of_norm_eq env (8 * PExpr.var 1 * (2 * PExpr.var 0 - PExpr.var 1))
      (16 * (PExpr.var 1 * PExpr.var 0) - 8 * (PExpr.var 1 * PExpr.var 1)) rfl
  rw [hexp]
  have hd_par : D % 2 = 0 ∨ D % 2 = 1 := by omega
  rcases hd_par with h0 | h1
  · have h2 : D = 2 * (D / 2) := by omega
    have hsq : D * D = 4 * ((D / 2) * (D / 2)) := by
      rw [h2]
      exact poly_eq_of_norm_eq [D / 2] ((2 * PExpr.var 0) * (2 * PExpr.var 0))
        (4 * (PExpr.var 0 * PExpr.var 0)) rfl
    rw [hsq, h2]
    omega
  · have h2 : D = 2 * (D / 2) + 1 := by omega
    have hsq : D * D = 4 * ((D / 2) * (D / 2) + (D / 2)) + 1 := by
      rw [h2]
      exact poly_eq_of_norm_eq [D / 2] ((2 * PExpr.var 0 + 1) * (2 * PExpr.var 0 + 1))
        (4 * (PExpr.var 0 * PExpr.var 0 + PExpr.var 0) + 1) rfl
    rw [hsq, h2]
    omega

/-- **Certified Definite Witnesses (`[]` zero axioms)**:
    1. Odd Hurwitz `(5,3,1,1), (13,5,1,1)`: `D = 1` (`crossSq3 = 8`), `F_cleared = 7048` (`256 * 7048 = 1804288`),
    2. Lipschitz `(4,4,2,0), (12,6,4,0)`: `D = 2` (`crossSq3 = 16`), `F_cleared = 14080`,
    3. Spinor-Hippopede `(i, j)` (`(0,2,0,0), (0,0,2,0)`): `SO(3)`-invisible spin holonomy (`frobSq3 = 0`, `Re C = -16 = 16 * (-1)`). -/
theorem t1_hurwitz_witnesses_and_spin_kernel :
    let hA : Quat4Z := ⟨5, 3, 1, 1⟩
    let hB : Quat4Z := ⟨13, 5, 1, 1⟩
    let lA : Quat4Z := ⟨4, 4, 2, 0⟩
    let lB : Quat4Z := ⟨12, 6, 4, 0⟩
    let iQ : Quat4Z := ⟨0, 2, 0, 0⟩
    let jQ : Quat4Z := ⟨0, 0, 2, 0⟩
    crossSq3 hA hB = 8 ∧
    frobSq3 (matSub3 (matMul3 (so3Unnorm hA) (so3Unnorm hB)) (matMul3 (so3Unnorm hB) (so3Unnorm hA))) = 256 * 7048 ∧
    crossSq3 lA lB = 16 ∧
    frobSq3 (matSub3 (matMul3 (so3Unnorm lA) (so3Unnorm lB)) (matMul3 (so3Unnorm lB) (so3Unnorm lA))) = 256 * 14080 ∧
    (quatMul4 (quatMul4 iQ jQ) (quatMul4 (quatConj4 iQ) (quatConj4 jQ))).w = -16 ∧
    frobSq3 (matSub3 (matMul3 (so3Unnorm iQ) (so3Unnorm jQ)) (matMul3 (so3Unnorm jQ) (so3Unnorm iQ))) = 0 := by
  decide

/-! ### Part 1B: Split `GL_2(Z)` Continued-Fraction Transpose-Pair Side -/

structure Mat2Z where
  p : Int; q : Int
  r : Int; s : Int
  deriving Repr, DecidableEq

def mat2Det (M : Mat2Z) : Int := M.p * M.s - M.q * M.r
def mat2Tr  (M : Mat2Z) : Int := M.p + M.s
def mat2Transpose (M : Mat2Z) : Mat2Z := ⟨M.p, M.r, M.q, M.s⟩
def mat2Adj (M : Mat2Z) : Mat2Z := ⟨M.s, -M.q, -M.r, M.p⟩
def mat2Scale (c : Int) (M : Mat2Z) : Mat2Z := ⟨c * M.p, c * M.q, c * M.r, c * M.s⟩

def mat2Mul (A B : Mat2Z) : Mat2Z :=
  ⟨ A.p * B.p + A.q * B.r, A.p * B.q + A.q * B.s
  , A.r * B.p + A.s * B.r, A.r * B.q + A.s * B.s ⟩

def mat2Sub (A B : Mat2Z) : Mat2Z :=
  ⟨A.p - B.p, A.q - B.q, A.r - B.r, A.s - B.s⟩

/-- **Split Fricke Transpose Factorization**:
    For every `W = [[p, q], [r, s']] ∈ M_2(Z)` and `V = W^T`, with `detW = p*s' - q*r`,
    `t = tr W`, and `z = tr(W V)`,
    `frickeDisc detW detW t t z = det(W V - V W) = -((p - s')^2 + (q + r)^2) * (q - r)^2`. -/
theorem t1_fricke_split_transpose_factorization (W : Mat2Z) :
    let V := mat2Transpose W
    let detW := mat2Det W
    let t := mat2Tr W
    let z := mat2Tr (mat2Mul W V)
    frickeDisc detW detW t t z = mat2Det (mat2Sub (mat2Mul W V) (mat2Mul V W)) ∧
    mat2Det (mat2Sub (mat2Mul W V) (mat2Mul V W)) =
      - (((W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r)) * ((W.q - W.r) * (W.q - W.r))) := by
  let env := [W.p, W.q, W.r, W.s]
  let vp := PExpr.var 0; let vq := PExpr.var 1; let vr := PExpr.var 2; let vs := PExpr.var 3
  let dW := vp * vs - vq * vr
  let vt := vp + vs
  let vz := (vp * vp + vq * vq) + (vr * vr + vs * vs)
  let lhs := 4 * dW * dW - dW * vt * vt - dW * vt * vt - vz * vz + vt * vt * vz
  let wv00 := vp*vp + vq*vq; let wv01 := vp*vr + vq*vs; let wv10 := vr*vp + vs*vq; let wv11 := vr*vr + vs*vs
  let vw00 := vp*vp + vr*vr; let vw01 := vp*vq + vr*vs; let vw10 := vq*vp + vs*vr; let vw11 := vq*vq + vs*vs
  let mid := (wv00 - vw00) * (wv11 - vw11) - (wv01 - vw01) * (wv10 - vw10)
  let rhs := - (((vp - vs) * (vp - vs) + (vq + vr) * (vq + vr)) * ((vq - vr) * (vq - vr)))
  exact ⟨poly_eq_of_norm_eq env lhs mid rfl, poly_eq_of_norm_eq env mid rhs rfl⟩

/-- **Universal Nonpositivity of Split Transpose Fricke Discriminant**:
    `frickeDisc (det W) (det W) (tr W) (tr W) (tr (W W^T)) ≤ 0` for all `W ∈ M_2(Z)`. -/
theorem t1_fricke_split_nonpos (W : Mat2Z) :
    let V := mat2Transpose W
    frickeDisc (mat2Det W) (mat2Det W) (mat2Tr W) (mat2Tr W) (mat2Tr (mat2Mul W V)) ≤ 0 := by
  dsimp only
  have hfac := t1_fricke_split_transpose_factorization W
  dsimp only at hfac
  rw [hfac.1, hfac.2]
  have h1 : 0 ≤ (W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r) := by
    have hp := int_sq_nonneg (W.p - W.s)
    have hq := int_sq_nonneg (W.q + W.r)
    omega
  have h2 : 0 ≤ (W.q - W.r) * (W.q - W.r) := int_sq_nonneg (W.q - W.r)
  have hprod : 0 ≤ ((W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r)) * ((W.q - W.r) * (W.q - W.r)) :=
    nonneg_mul_nonneg h1 h2
  omega

/-- **Palindromic SymmetryVanishing Criterion**:
    Whenever `q + r ≠ 0` (which holds for every non-empty positive CF matrix `W`),
    `frickeDisc (det W) (det W) (tr W) (tr W) (tr (W W^T)) = 0 ↔ W = W^T`. -/
theorem t1_fricke_split_vanishes_iff_symmetric (W : Mat2Z) (hqr : W.q + W.r ≠ 0) :
    frickeDisc (mat2Det W) (mat2Det W) (mat2Tr W) (mat2Tr W) (mat2Tr (mat2Mul W (mat2Transpose W))) = 0 ↔
      W = mat2Transpose W := by
  have hfac := t1_fricke_split_transpose_factorization W
  dsimp only at hfac
  rw [hfac.1, hfac.2]
  constructor
  · intro h0
    have hprod0 : ((W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r)) * ((W.q - W.r) * (W.q - W.r)) = 0 := by omega
    have hsum_pos : 0 < (W.p - W.s) * (W.p - W.s) + (W.q + W.r) * (W.q + W.r) := by
      have hp := int_sq_nonneg (W.p - W.s)
      have hq := int_sq_nonneg (W.q + W.r)
      have hq_ne : (W.q + W.r) * (W.q + W.r) ≠ 0 := fun hz => hqr ((int_sq_eq_zero_iff _).mp hz)
      omega
    rcases Int.mul_eq_zero.mp hprod0 with hleft | hright
    · omega
    · have hqr_eq : W.q - W.r = 0 := (int_sq_eq_zero_iff (W.q - W.r)).mp hright
      have heq : W.q = W.r := by omega
      cases W; dsimp only at heq; subst heq; rfl
  · intro hsym
    have heq : W.q = W.r := by cases W; injection hsym
    rw [heq]; simp

/-- **`GL_2(Z)` Group-Commutator Trace & Naive-`SL_2(Z)` Overshoot Theorem**:
    For any `W ∈ GL_2(Z)` (`(det W)^2 = 1`, `W^{-1} = det(W) * adj(W)`), the group commutator
    `C = W W^T W^{-1} (W^T)^{-1}` satisfies `tr C = 2 - kappa`, and the naive `SL_2(Z)` polynomial
    `2*t^2 + z^2 - t^2*z - 2` overshoots `tr C` by the exact formula `2 * (1 - det W) * t^2`. -/
theorem t1_fricke_split_group_commutator_and_overshoot (W : Mat2Z) (hgl : mat2Det W * mat2Det W = 1) :
    let V := mat2Transpose W
    let s := mat2Det W
    let t := mat2Tr W
    let z := mat2Tr (mat2Mul W V)
    let wInv := mat2Scale s (mat2Adj W)
    let vInv := mat2Scale s (mat2Adj V)
    let C := mat2Mul (mat2Mul W V) (mat2Mul wInv vInv)
    let kappa := frickeDisc s s t t z
    let naiveSL2 := 2 * t * t + z * z - t * t * z - 2
    mat2Tr C = 2 - kappa ∧
    naiveSL2 - mat2Tr C = 2 * (1 - s) * t * t := by
  dsimp only
  have htr_poly :
      let V := mat2Transpose W
      let s := mat2Det W
      let t := mat2Tr W
      let z := mat2Tr (mat2Mul W V)
      let wInv := mat2Scale s (mat2Adj W)
      let vInv := mat2Scale s (mat2Adj V)
      let C := mat2Mul (mat2Mul W V) (mat2Mul wInv vInv)
      mat2Tr C = (s * s) * (2 * (s * s) - frickeDisc s s t t z) := by
    let env := [W.p, W.q, W.r, W.s]
    let vp := PExpr.var 0; let vq := PExpr.var 1; let vr := PExpr.var 2; let vs := PExpr.var 3
    let ps := vp * vs - vq * vr
    let pt := vp + vs
    let pz := (vp*vp + vq*vq) + (vr*vr + vs*vs)
    let wv00 := vp*vp + vq*vq; let wv01 := vp*vr + vq*vs; let wv10 := vr*vp + vs*vq; let wv11 := vr*vr + vs*vs
    -- wInv * vInv = s^2 * adj(W) * adj(V)
    let wi00 := ps * vs; let wi01 := ps * (-vq); let wi10 := ps * (-vr); let wi11 := ps * vp
    let vi00 := ps * vs; let vi01 := ps * (-vr); let vi10 := ps * (-vq); let vi11 := ps * vp
    let u00 := wi00*vi00 + wi01*vi10; let u01 := wi00*vi01 + wi01*vi11
    let u10 := wi10*vi00 + wi11*vi10; let u11 := wi10*vi01 + wi11*vi11
    let trC := (wv00*u00 + wv01*u10) + (wv10*u01 + wv11*u11)
    let pkap := 4 * ps * ps - ps * pt * pt - ps * pt * pt - pz * pz + pt * pt * pz
    exact poly_eq_of_norm_eq env trC ((ps * ps) * (2 * (ps * ps) - pkap)) rfl
  dsimp only at htr_poly
  have htr : mat2Tr (mat2Mul (mat2Mul W (mat2Transpose W))
      (mat2Mul (mat2Scale (mat2Det W) (mat2Adj W)) (mat2Scale (mat2Det W) (mat2Adj (mat2Transpose W))))) =
      2 - frickeDisc (mat2Det W) (mat2Det W) (mat2Tr W) (mat2Tr W) (mat2Tr (mat2Mul W (mat2Transpose W))) := by
    rw [htr_poly, hgl, Int.one_mul]
  refine ⟨htr, ?_⟩
  rw [htr]
  have hov_poly :
      let s := mat2Det W
      let t := mat2Tr W
      let z := mat2Tr (mat2Mul W (mat2Transpose W))
      (2 * t * t + z * z - t * t * z - 2) - (2 - frickeDisc s s t t z) =
        2 * (1 - s) * t * t + 4 * (s * s - 1) := by
    let s := mat2Det W; let t := mat2Tr W; let z := mat2Tr (mat2Mul W (mat2Transpose W))
    let env := [s, t, z]
    let vs := PExpr.var 0; let vt := PExpr.var 1; let vz := PExpr.var 2
    let pkap := 4 * vs * vs - vs * vt * vt - vs * vt * vt - vz * vz + vt * vt * vz
    exact poly_eq_of_norm_eq env ((2 * vt * vt + vz * vz - vt * vt * vz - 2) - (2 - pkap))
      (2 * (1 - vs) * vt * vt + 4 * (vs * vs - 1)) rfl
  dsimp only at hov_poly
  rw [hov_poly, hgl]
  omega

/-- Continued-fraction matrix product `∏ Q(a_i)` with `Q(a) = [[a, 1], [1, 0]]`. -/
def cfMatrix : List Int → Mat2Z
  | [] => ⟨1, 0, 0, 1⟩
  | a :: as => mat2Mul ⟨a, 1, 1, 0⟩ (cfMatrix as)

/-- **Certified Split CF Witnesses (`5/3`, `8/3`, `13/8`, and Zu Chongzhi `355/113`, `[]` zero axioms)**. -/
theorem t1_split_cf_witnesses_exact :
    let w53 := cfMatrix [1, 1, 2]
    let w83 := cfMatrix [2, 1, 2]
    let w138 := cfMatrix [1, 1, 1, 1, 2]
    let w355 := cfMatrix [3, 7, 16]
    let kap (W : Mat2Z) := frickeDisc (mat2Det W) (mat2Det W) (mat2Tr W) (mat2Tr W) (mat2Tr (mat2Mul W (mat2Transpose W)))
    let naive (W : Mat2Z) :=
      let t := mat2Tr W; let z := mat2Tr (mat2Mul W (mat2Transpose W))
      2 * t * t + z * z - t * t * z - 2
    kap w53 = -41 ∧ (2 - kap w53) = 43 ∧ naive w53 = 187 ∧ naive w53 - (2 - kap w53) = 144 ∧
    kap w83 = 0 ∧ w83 = mat2Transpose w83 ∧
    kap w138 < 0 ∧
    w355.p = 355 ∧ w355.r = 113 ∧ naive w355 = 1154307627 ∧ (2 - kap w355) ≠ 1154307627 := by
  decide

end S150Pilot1Theorems
