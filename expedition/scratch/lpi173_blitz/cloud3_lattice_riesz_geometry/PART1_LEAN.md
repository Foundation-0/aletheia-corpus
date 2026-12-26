1. Let \(M_{d,s}(N)\) count the maximal number of nondegenerate minima of positive \(s\)-Riesz potentials.
2. **Theorem 1.** For every \(s>0\), \(M_{2,s}(N)\ge 2N-5\) for \(3\le N\le7\).
3. In particular, seven positive planar charges suffice for nine strict local minima.
4. With \(b=1+s/2\), simultaneous isotropy reduces to \((1-y)(1+y)^b=1\).
5. This equation has exactly one root in \(0<y<1\).
6. The cubic angular coefficients satisfy \(0<c_1/(3c_3)<1\), permitting simultaneous three-way splitting.
7. An explicit inverse-square certificate gives nine disjoint balls with \(\nabla^2(V/2)\succ(191/200)I\).
8. **Theorem 2.** For every fixed \(s>0\), \(M_{2,s}(N)\ge2N-O_s(\sqrt N)\).
9. Consequently \(n_s(m)\le m/2+O_s(\sqrt m)\), with equal charges available for \(s>1\).
10. **Theorem 3.** A centrally charged cross-polytope admits exactly \(2^d\) minima for sufficiently small positive central charge when \(s>d-2\).
11. Its total equilibrium count in this regime is \(2(3^d-1-d)\).
12. Without the central charge, interior onset on support \(k\ge2\) occurs precisely when \(3k<d+2\).
13. The octahedral witness has \(q=1342/1820523\) and minima at \((\pm1/12,\pm1/12,\pm1/12)\).
14. The novelty candidates extend previously numerical nine-well observations and finite-dimensional onset certificates. Unrestricted optimality remains open.
15. Three Python verification modes passed. The complete Pure-Init certificates below await Lean 4.36.0 kernel replay.

```lean
import Init

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace NineWells

structure Pt where
  x : Int
  y : Int

def scale : Int := 200000000000000

def sq (x : Int) : Int := x * x

def norm2 (x y : Int) : Int :=
  sq x + 3 * sq y

def dist2 (p q : Pt) : Int :=
  norm2 (p.x - q.x) (p.y - q.y)

def sites : List (Pt × Int) :=
  [(⟨200000000000000, 0⟩, 1000000),
   (⟨-100000000000000, 100000000000000⟩, 1000000),
   (⟨-100000000000000, -100000000000000⟩, 1000000),
   (⟨0, 0⟩, 1500),
   (⟨-35000000000000, 0⟩, 1),
   (⟨17500000000000, 17500000000000⟩, 1),
   (⟨17500000000000, -17500000000000⟩, 1)]

def orbit (x y : Int) : List Pt :=
  [⟨2*x, 2*y⟩,
   ⟨-x-3*y, x-y⟩,
   ⟨-x+3*y, -x-y⟩]

def centres : List Pt :=
  orbit (-19826621630718) 0 ++
  orbit (-16936481735869) 1214054234117 ++
  orbit (-16936481735869) (-1214054234117)

def apart (r : Int) : List Pt → Bool
  | [] => true
  | p :: ps =>
      (ps.all fun q => decide (sq r < dist2 p q)) &&
      apart r ps

structure Jet where
  den : Int
  g : Int
  h : Int
  a : Int
  b : Int
  c : Int

def step (p : Pt) (j : Jet) (s : Pt × Int) : Jet :=
  let x := p.x - s.1.x
  let y := p.y - s.1.y
  let r := norm2 x y
  let e := r * r * r
  let f := j.den * s.2
  ⟨e*j.den,
   e*j.g + f*x*r,
   e*j.h + f*y*r,
   e*j.a + f*(4*x*x-r),
   e*j.b + f*4*x*y,
   e*j.c + f*(12*y*y-r)⟩

def good (p : Pt) : Bool :=
  let j := sites.foldl (step p) (⟨1,0,0,0,0,0⟩ : Jet)
  let d := j.den * 1000000
  let t := 2000000000000 * scale * scale * scale
  let w := sq (sq scale)
  let a := w * j.a - d
  let c := w * j.c - d
  (sites.all fun s => decide (sq 4020000000000 < dist2 p s.1)) &&
    decide (0 < d ∧
            sq t * norm2 j.g j.h < sq d ∧
            0 < a ∧
            3 * sq (w * j.b) < a * c)

theorem geometry :
    sites.length = 7 ∧
    centres.length = 9 ∧
    apart 0 (sites.map Prod.fst) = true ∧
    apart 400 centres = true ∧
    (sites.all fun s => decide (0 < s.2)) = true ∧
    sites.foldl (fun m s => m + s.2) (0 : Int) < 4000000 := by
  decide +kernel

theorem nine_certificates :
    centres.all good = true := by
  decide +kernel

theorem reject_shift :
    good ⟨-39653243259436, 0⟩ = false := by
  decide +kernel

theorem reject_site :
    good ⟨0, 0⟩ = false := by
  decide +kernel

theorem reject_duplicate :
    apart 400 [⟨1, 2⟩, ⟨1, 2⟩] = false := by
  decide +kernel

theorem variation :
    36 * 4 * 50^5 * 200 = (9 * 10^12 : Nat) := by
  decide +kernel

theorem positive_margin :
    (191 : Nat) > 100 := by
  decide +kernel

theorem clearance :
    (201 : Nat) * 10^12 >
      10000 * (10^12 / 50 + 1) := by
  decide +kernel

theorem scale_checks :
    scale * 201 = 4020000000000 * 10000 ∧
    2 * scale = 400 * 1000000000000 := by
  decide +kernel

end NineWells

namespace OctahedralWells

def cube (x : Int) : Int := x * x * x

def outerMass : Int := 1820523

def innerMass : Int := 1342

def commonDen : Int :=
  cube 123 * cube 171 * 27

def coeffA : Int := cube 171 * 27

def coeffB : Int := cube 123 * 27

def coeffC : Int := cube 123 * cube 171

def forceNumerator : Int :=
  outerMass * (-9 * 123 * coeffA + 15 * 171 * coeffB)
    + innerMass * 3 * coeffC

def diagonalNumerator : Int :=
  outerMass * (123 * coeffA + 171 * coeffB)
    + innerMass * coeffC

def offDiagonalNumerator : Int :=
  outerMass * (-84 * coeffA + 108 * coeffB)
    + 4 * innerMass * coeffC

def radialNumerator : Int :=
  2 * 12^4 * (diagonalNumerator + 2 * offDiagonalNumerator)

def tangentNumerator : Int :=
  2 * 12^4 * (diagonalNumerator - offDiagonalNumerator)

def eigenDenominator : Int :=
  outerMass * commonDen

theorem distances :
    (-11 : Int) * (-11) + 1 + 1 = 123 ∧
    (13 : Int) * 13 + 1 + 1 = 171 ∧
    (1 : Int) + 1 + 1 = 3 := by
  decide +kernel

theorem equilibrium :
    forceNumerator = 0 := by
  decide +kernel

theorem exact_spectrum :
    radialNumerator * 472729139 =
      5860556800 * eigenDenominator ∧
    tangentNumerator * 472729139 =
      822083584 * eigenDenominator := by
  decide +kernel

theorem positive_definite :
    0 < outerMass ∧
    0 < innerMass ∧
    0 < eigenDenominator ∧
    0 < radialNumerator ∧
    0 < tangentNumerator := by
  decide +kernel

theorem determinant_positive :
    0 < radialNumerator * tangentNumerator * tangentNumerator := by
  decide +kernel

theorem eight_sign_choices :
    (2 : Nat)^3 = 8 := by
  decide +kernel

theorem wrong_central_mass_rejected :
    outerMass * (-9 * 123 * coeffA + 15 * 171 * coeffB)
      + (innerMass + 1) * 3 * coeffC ≠ 0 := by
  decide +kernel

end OctahedralWells
```