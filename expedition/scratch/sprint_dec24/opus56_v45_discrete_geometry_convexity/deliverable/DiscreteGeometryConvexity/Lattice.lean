import DiscreteGeometryConvexity.Duality

/-!
# Lattice triangles, Reeve's tetrahedra and convex polygons

`orient a b c` is twice the signed area of the triangle `a b c`. It is positive when the points turn
counterclockwise.
-/

namespace DiscreteGeometryConvexity

/-- A point of the plane with integer coordinates. -/
structure Pt where
  /-- first coordinate -/
  x : Int
  /-- second coordinate -/
  y : Int
  deriving DecidableEq

theorem Pt.ext_iff' {p q : Pt} : p = q ↔ p.x = q.x ∧ p.y = q.y := by
  cases p; cases q; simp

/-- Twice the signed area of the triangle `a b c`. -/
def orient (a b c : Pt) : Int := (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- The cross product of two points. -/
def cross (a b : Pt) : Int := a.x * b.y - a.y * b.x

theorem orient_eq_cross (a b c : Pt) : orient a b c = cross a b + cross b c + cross c a := by
  simp only [orient, cross]; grind

theorem orient_rotate (a b c : Pt) : orient b c a = orient a b c := by simp only [orient]; grind
theorem orient_swap (a b c : Pt) : orient a c b = -orient a b c := by simp only [orient]; grind

/-- The affine map `z ↦ (p q; r s) z + (t, u)`. -/
def affineMap (p q r s t u : Int) (z : Pt) : Pt := ⟨p * z.x + q * z.y + t, r * z.x + s * z.y + u⟩

/-- An affine map multiplies areas by its determinant. -/
theorem orient_affineMap (p q r s t u : Int) (a b c : Pt) :
    orient (affineMap p q r s t u a) (affineMap p q r s t u b) (affineMap p q r s t u c)
      = (p * s - q * r) * orient a b c := by simp only [orient, affineMap]; grind

/-- **Unimodular invariance.** Integer maps of determinant one keep the signed area. -/
theorem orient_unimodular {p q r s : Int} (h : p * s - q * r = 1) (t u : Int) (a b c : Pt) :
    orient (affineMap p q r s t u a) (affineMap p q r s t u b) (affineMap p q r s t u c) = orient a b c := by
  rw [orient_affineMap, h, Int.one_mul]

/-! ## Rational points of a triangle -/

/-- An integer point as a rational vector. -/
def Pt.toVec (p : Pt) : Vec 2 := fun k => if k = 0 then (p.x : Rat) else (p.y : Rat)

theorem Pt.toVec_zero (p : Pt) : p.toVec 0 = p.x := rfl
theorem Pt.toVec_one (p : Pt) : p.toVec 1 = p.y := rfl

/-- Twice the signed area for rational points. -/
def orientQ (a b c : Vec 2) : Rat := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem orientQ_toVec (a b c : Pt) : orientQ a.toVec b.toVec c.toVec = (orient a b c : Rat) := by
  simp only [orientQ, orient, Pt.toVec_zero, Pt.toVec_one, Rat.intCast_sub, Rat.intCast_mul]

/-- The three corners as a family. -/
def corners {α : Type} (a b c : α) (i : Fin 3) : α := if i = 0 then a else if i = 1 then b else c

/-- `p` lies in the closed triangle `a b c`. -/
def InTriangle (a b c p : Pt) : Prop := InHull (corners a.toVec b.toVec c.toVec) p.toVec

theorem sum_three (f : Fin 3 → Rat) : sum 3 f = f 0 + f 1 + f 2 := by
  show f 0 + (f 1 + (f 2 + 0)) = _
  grind

theorem fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ k, P k := by
  intro k; rcases k with ⟨_ | _ | k, h⟩
  · exact h0
  · exact h1
  · omega

theorem fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k, P k := by
  intro k; rcases k with ⟨_ | _ | _ | k, h⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- **A closed triangle is cut out by its three edges.** For a counterclockwise triangle, hull
membership and the three sign conditions agree. -/
theorem inTriangle_iff {a b c : Pt} (h : 0 < orient a b c) (p : Pt) :
    InTriangle a b c p ↔ 0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p := by
  have hD : (0 : Rat) < (orient a b c : Rat) := Rat.intCast_pos.2 h
  constructor
  · rintro ⟨l, h0, h1, hp⟩
    have hx := hp 0
    have hy := hp 1
    rw [sum_three] at h1 hx hy
    simp only [corners, Pt.toVec_zero, Pt.toVec_one] at hx hy
    simp only [show ((1 : Fin 3) = 0) = False by simp, show ((2 : Fin 3) = 0) = False by simp,
      show ((2 : Fin 3) = 1) = False by simp, ↓reduceIte, Pt.toVec_zero, Pt.toVec_one] at hx hy
    have e : l 0 = 1 - l 1 - l 2 := by grind
    have conv : ∀ {n : Int} {t : Rat}, 0 ≤ t → (n : Rat) = t * (orient a b c : Rat) → 0 ≤ n := fun ht e =>
      Rat.intCast_nonneg.1 (e ▸ Rat.mul_nonneg ht (Rat.le_of_lt hD))
    refine ⟨conv (h0 2) ?_, conv (h0 0) ?_, conv (h0 1) ?_⟩ <;>
    · simp only [orient, Rat.intCast_sub, Rat.intCast_mul]
      rw [← hx, ← hy, e]; grind
  · rintro ⟨g1, g2, g3⟩
    have hc := Rat.inv_mul_cancel (orient a b c : Rat) (by grind)
    have hn : ∀ {n : Int}, 0 ≤ n → 0 ≤ (orient a b c : Rat)⁻¹ * (n : Rat) := fun hn =>
      Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hD)) (Rat.intCast_nonneg.2 hn)
    have hs : ∀ u v w t : Rat, u + v + w = t * (orient a b c : Rat) →
        (orient a b c : Rat)⁻¹ * u + (orient a b c : Rat)⁻¹ * v + (orient a b c : Rat)⁻¹ * w = t :=
      fun u v w t e => by
        rw [← Rat.mul_add, ← Rat.mul_add, e, Rat.mul_comm t, ← Rat.mul_assoc, hc, Rat.one_mul]
    refine ⟨corners ((orient a b c : Rat)⁻¹ * (orient b c p : Rat)) ((orient a b c : Rat)⁻¹ * (orient c a p : Rat))
      ((orient a b c : Rat)⁻¹ * (orient a b p : Rat)), fin_three (hn g2) (hn g3) (hn g1), ?_, fin_two ?_ ?_⟩
    · rw [sum_three]
      refine hs _ _ _ 1 ?_
      simp only [orient, Rat.intCast_sub, Rat.intCast_mul]; grind
    · rw [sum_three]
      show _ * _ * (a.x : Rat) + _ * _ * (b.x : Rat) + _ * _ * (c.x : Rat) = (p.x : Rat)
      rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
      refine hs _ _ _ _ ?_
      simp only [orient, Rat.intCast_sub, Rat.intCast_mul]; grind
    · rw [sum_three]
      show _ * _ * (a.y : Rat) + _ * _ * (b.y : Rat) + _ * _ * (c.y : Rat) = (p.y : Rat)
      rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
      refine hs _ _ _ _ ?_
      simp only [orient, Rat.intCast_sub, Rat.intCast_mul]; grind

/-- Exchanging two corners does not change the triangle. -/
theorem inTriangle_swap {a b c p : Pt} (h : InTriangle a b c p) : InTriangle a c b p := by
  obtain ⟨l, h0, h1, hp⟩ := h
  rw [sum_three] at h1
  refine ⟨corners (l 0) (l 2) (l 1), fin_three (h0 0) (h0 2) (h0 1), ?_, fun k => ?_⟩
  · rw [sum_three, ← h1]; show l 0 + l 2 + l 1 = _; grind
  · rw [← hp k, sum_three, sum_three]
    show l 0 * a.toVec k + l 2 * c.toVec k + l 1 * b.toVec k = l 0 * a.toVec k + l 1 * b.toVec k + l 2 * c.toVec k
    grind

/-! ## Elementary triangles -/

/-- The only lattice points of the closed triangle are its corners. -/
def Elementary (a b c : Pt) : Prop := ∀ p, InTriangle a b c p → p = a ∨ p = b ∨ p = c

theorem elementary_swap {a b c : Pt} (h : Elementary a b c) : Elementary a c b := fun p hp => by
  rcases h p (inTriangle_swap hp) with e | e | e
  · exact .inl e
  · exact .inr (.inr e)
  · exact .inr (.inl e)

theorem elementary_of_one {a b c : Pt} (h : orient a b c = 1) : Elementary a b c := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := (inTriangle_iff (by omega) p).1 hp
  have hs : orient a b p + orient b c p + orient c a p = 1 := by
    rw [← h]; simp only [orient]; grind
  have hx : p.x = orient b c p * a.x + orient c a p * b.x + orient a b p * c.x := by
    have : orient a b c * p.x = orient b c p * a.x + orient c a p * b.x + orient a b p * c.x := by
      simp only [orient]; grind
    rwa [h, Int.one_mul] at this
  have hy : p.y = orient b c p * a.y + orient c a p * b.y + orient a b p * c.y := by
    have : orient a b c * p.y = orient b c p * a.y + orient c a p * b.y + orient a b p * c.y := by
      simp only [orient]; grind
    rwa [h, Int.one_mul] at this
  have hcases : (orient b c p = 1 ∧ orient c a p = 0 ∧ orient a b p = 0) ∨
      (orient b c p = 0 ∧ orient c a p = 1 ∧ orient a b p = 0) ∨
      (orient b c p = 0 ∧ orient c a p = 0 ∧ orient a b p = 1) := by omega
  simp only [Pt.ext_iff']
  rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3] at hx hy
  · left; omega
  · right; left; omega
  · right; right; omega

/-- A triangle of double area at least two contains a lattice point besides its corners. The point
comes from one of the unit vectors, reduced modulo the two edge vectors. -/
theorem exists_extra_point {a b c : Pt} (h : 2 ≤ orient a b c) :
    ∃ p, InTriangle a b c p ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := by
  -- the two coordinates `s`, `t` of the point, multiplied by the double area
  have build : ∀ z : Pt, 0 ≤ orient c a z → 0 ≤ orient a b z → orient c a z < orient a b c →
      orient a b z < orient a b c → ¬ (orient c a z = 0 ∧ orient a b z = 0) →
      ∃ p, InTriangle a b c p ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := by
    intro z hs ht hs' ht' hne
    have corner : ∀ p : Pt, orient c a p < orient a b c → orient a b p < orient a b c →
        ¬ (orient c a p = 0 ∧ orient a b p = 0) → p ≠ a ∧ p ≠ b ∧ p ≠ c := by
      intro p h1 h2 h3
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
      · exact h3 ⟨by simp only [orient]; grind, by simp only [orient]; grind⟩
      · rw [show orient c a p = orient a p c by simp only [orient]; grind] at h1; omega
      · omega
    have total : ∀ p : Pt, orient b c p = orient a b c - orient c a p - orient a b p := fun p => by
      simp only [orient]; grind
    by_cases hsum : orient c a z + orient a b z ≤ orient a b c
    · refine ⟨z, (inTriangle_iff (by omega) z).2 ⟨ht, ?_, hs⟩, corner z hs' ht' hne⟩
      rw [total]; omega
    · let q : Pt := ⟨b.x + c.x - z.x, b.y + c.y - z.y⟩
      have e1 : orient c a q = orient a b c - orient c a z := by simp only [orient, q]; grind
      have e2 : orient a b q = orient a b c - orient a b z := by simp only [orient, q]; grind
      refine ⟨q, (inTriangle_iff (by omega) q).2 ⟨by omega, ?_, by omega⟩, corner q (by omega) (by omega) (by omega)⟩
      rw [total]; omega
  let D := orient a b c
  -- reduce an arbitrary point modulo the edges
  have reduce : ∀ w : Pt, ¬ (D ∣ orient c a w ∧ D ∣ orient a b w) →
      ∃ p, InTriangle a b c p ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := by
    intro w hw
    let m := orient c a w / D
    let n := orient a b w / D
    let z : Pt := ⟨w.x - m * (b.x - a.x) - n * (c.x - a.x), w.y - m * (b.y - a.y) - n * (c.y - a.y)⟩
    have e1 : orient c a z = orient c a w % D := by
      rw [Int.emod_def]
      show _ = orient c a w - D * m
      simp only [z, D, orient]; grind
    have e2 : orient a b z = orient a b w % D := by
      rw [Int.emod_def]
      show _ = orient a b w - D * n
      simp only [z, D, orient]; grind
    have hD : 0 < D := by show 0 < orient a b c; omega
    have b1 := Int.emod_nonneg (orient c a w) (show D ≠ 0 by omega)
    have b2 := Int.emod_nonneg (orient a b w) (show D ≠ 0 by omega)
    have b3 := Int.emod_lt_of_pos (orient c a w) hD
    have b4 := Int.emod_lt_of_pos (orient a b w) hD
    refine build z (e1 ▸ b1) (e2 ▸ b2) (e1 ▸ b3) (e2 ▸ b4) fun g => hw ⟨?_, ?_⟩
    · exact Int.dvd_of_emod_eq_zero (e1 ▸ g.1)
    · exact Int.dvd_of_emod_eq_zero (e2 ▸ g.2)
  refine Classical.byContradiction fun hno => ?_
  have hx := Classical.not_not.1 fun g => hno (reduce ⟨a.x + 1, a.y⟩ g)
  have hy := Classical.not_not.1 fun g => hno (reduce ⟨a.x, a.y + 1⟩ g)
  obtain ⟨⟨k1, h1⟩, k2, h2⟩ := hx
  obtain ⟨⟨k3, h3⟩, k4, h4⟩ := hy
  have h5 : D * D * (k1 * k4 - k3 * k2) = D * 1 := by
    have : D * D * (k1 * k4 - k3 * k2) = (D * k1) * (D * k4) - (D * k3) * (D * k2) := by grind
    rw [this, ← h1, ← h2, ← h3, ← h4]
    simp only [D, orient]; grind
  rw [Int.mul_assoc] at h5
  have h6 := Int.eq_of_mul_eq_mul_left (show D ≠ 0 by show orient a b c ≠ 0; omega) h5
  have h7 : D ∣ 1 := ⟨_, h6.symm⟩
  have := Int.le_of_dvd (by decide) h7
  have : 2 ≤ D := h
  omega

/-- **Elementary triangles.** A lattice triangle with nonzero area contains no lattice points besides
its corners exactly when its double area is one. -/
theorem elementary_iff {a b c : Pt} (h : orient a b c ≠ 0) : Elementary a b c ↔ (orient a b c).natAbs = 1 := by
  constructor
  · intro he
    have key : ∀ {b c : Pt}, Elementary a b c → ¬ 2 ≤ orient a b c := fun he h2 => by
      obtain ⟨p, hp, h1, h2, h3⟩ := exists_extra_point h2
      rcases he p hp with e | e | e
      · exact h1 e
      · exact h2 e
      · exact h3 e
    have h1 := key he
    have h2 := key (elementary_swap he)
    rw [orient_swap] at h2
    omega
  · intro h1
    rcases (show orient a b c = 1 ∨ orient a c b = 1 by have := orient_swap a b c; omega) with e | e
    · exact elementary_of_one e
    · exact elementary_swap (elementary_of_one e)

/-! ## Reeve's tetrahedra -/

/-- A lattice point of space. -/
abbrev Z3 := Fin 3 → Int

/-- An integer point of space as a rational vector. -/
def toVec3 (p : Z3) : Vec 3 := fun k => (p k : Rat)

/-- The six-fold signed volume of a tetrahedron. -/
def vol6 (t : Fin 4 → Z3) : Int :=
  let u := fun k => t 1 k - t 0 k
  let v := fun k => t 2 k - t 0 k
  let w := fun k => t 3 k - t 0 k
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- `p` lies in the closed tetrahedron. -/
def InTet (t : Fin 4 → Z3) (p : Z3) : Prop := InHull (fun i => toVec3 (t i)) (toVec3 p)

/-- `p` is an interior point of the tetrahedron: it has four positive weights. -/
def InteriorTet (t : Fin 4 → Z3) (p : Z3) : Prop :=
  ∃ l, ConvComb (fun i => toVec3 (t i)) l (toVec3 p) ∧ ∀ i, 0 < l i

/-- The tetrahedron has nonzero volume, `I` interior and `B` boundary lattice points. -/
def HasCounts (t : Fin 4 → Z3) (I B : Nat) : Prop :=
  vol6 t ≠ 0 ∧
  (∃ li : List Z3, li.Nodup ∧ li.length = I ∧ ∀ p, p ∈ li ↔ InteriorTet t p) ∧
  (∃ lb : List Z3, lb.Nodup ∧ lb.length = B ∧ ∀ p, p ∈ lb ↔ InTet t p ∧ ¬ InteriorTet t p)

/-- An integer triple. -/
def z3 (x y z : Int) : Z3 := fun k => if k = 0 then x else if k = 1 then y else z

/-- Reeve's tetrahedron with corners `(0,0,0)`, `(1,0,0)`, `(0,1,0)`, `(1,1,r)`. -/
def reeve (r : Int) : Fin 4 → Z3 := fun i =>
  if i = 0 then z3 0 0 0 else if i = 1 then z3 1 0 0 else if i = 2 then z3 0 1 0 else z3 1 1 r

theorem vol6_reeve (r : Int) : vol6 (reeve r) = r := by
  show ((1 : Int) - 0) * ((1 - 0) * (r - 0) - (0 - 0) * (1 - 0)) - (0 - 0) * ((0 - 0) * (r - 0) - (0 - 0) * (1 - 0))
    + (0 - 0) * ((0 - 0) * (1 - 0) - (1 - 0) * (1 - 0)) = r
  grind

/-- The weights of a lattice point in Reeve's tetrahedron are those of a corner. -/
theorem reeve_weights {r : Int} {p : Z3} {l : Fin 4 → Rat}
    (h : ConvComb (fun i => toVec3 (reeve r i)) l (toVec3 p)) :
    ∃ i, p = reeve r i ∧ ∀ j, j ≠ i → l j = 0 := by
  obtain ⟨h0, h1, hp⟩ := h
  have hx : l 1 + l 3 = (p 0 : Rat) := by
    rw [show (p 0 : Rat) = toVec3 p 0 from rfl, ← hp 0]
    show _ = l 0 * ((0 : Int) : Rat) + (l 1 * ((1 : Int) : Rat) + (l 2 * ((0 : Int) : Rat) + (l 3 * ((1 : Int) : Rat) + 0)))
    simp only [Rat.intCast_zero, Rat.intCast_one]; grind
  have hy : l 2 + l 3 = (p 1 : Rat) := by
    rw [show (p 1 : Rat) = toVec3 p 1 from rfl, ← hp 1]
    show _ = l 0 * ((0 : Int) : Rat) + (l 1 * ((0 : Int) : Rat) + (l 2 * ((1 : Int) : Rat) + (l 3 * ((1 : Int) : Rat) + 0)))
    simp only [Rat.intCast_zero, Rat.intCast_one]; grind
  have hz : l 3 * (r : Rat) = (p 2 : Rat) := by
    rw [show (p 2 : Rat) = toVec3 p 2 from rfl, ← hp 2]
    show _ = l 0 * ((0 : Int) : Rat) + (l 1 * ((0 : Int) : Rat) + (l 2 * ((0 : Int) : Rat) + (l 3 * (r : Rat) + 0)))
    simp only [Rat.intCast_zero]; grind
  have hs : l 0 + l 1 + l 2 + l 3 = 1 := by
    rw [← h1]; show _ = l 0 + (l 1 + (l 2 + (l 3 + 0))); grind
  have g0 := h0 0; have g1 := h0 1; have g2 := h0 2; have g3 := h0 3
  have int01 : ∀ {n : Int}, 0 ≤ (n : Rat) → (n : Rat) ≤ 1 → n = 0 ∨ n = 1 := fun {n} a b => by
    have a := Rat.intCast_nonneg.1 a
    have b : n ≤ 1 := Rat.intCast_le_intCast.1 (by rw [Rat.intCast_one]; exact b)
    omega
  have hx01 := int01 (n := p 0) (by grind) (by grind)
  have hy01 := int01 (n := p 1) (by grind) (by grind)
  have all4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ j, P j := fun a b c d j => by
    rcases j with ⟨_ | _ | _ | _ | k, h⟩
    · exact a
    · exact b
    · exact c
    · exact d
    · omega
  have eqp : ∀ x y z : Int, p 0 = x → p 1 = y → p 2 = z → p = z3 x y z := fun x y z a b c =>
    funext (fin_three a b c)
  rcases hx01 with ex | ex <;> rcases hy01 with ey | ey <;>
    simp only [ex, ey, Rat.intCast_zero, Rat.intCast_one] at hx hy
  · have e : l 3 = 0 := by grind
    rw [e, Rat.zero_mul] at hz
    exact ⟨0, eqp _ _ _ ex ey (Rat.intCast_eq_zero_iff.1 hz.symm),
      all4 (fun g => absurd rfl g) (fun _ => by grind) (fun _ => by grind) (fun _ => e)⟩
  · have e : l 3 = 0 := by grind
    rw [e, Rat.zero_mul] at hz
    exact ⟨2, eqp _ _ _ ex ey (Rat.intCast_eq_zero_iff.1 hz.symm),
      all4 (fun _ => by grind) (fun _ => by grind) (fun g => absurd rfl g) (fun _ => e)⟩
  · have e : l 3 = 0 := by grind
    rw [e, Rat.zero_mul] at hz
    exact ⟨1, eqp _ _ _ ex ey (Rat.intCast_eq_zero_iff.1 hz.symm),
      all4 (fun _ => by grind) (fun g => absurd rfl g) (fun _ => by grind) (fun _ => e)⟩
  · have e : l 3 = 1 := by grind
    rw [e, Rat.one_mul] at hz
    exact ⟨3, eqp _ _ _ ex ey (Rat.intCast_inj.1 hz.symm),
      all4 (fun _ => by grind) (fun _ => by grind) (fun _ => by grind) (fun g => absurd rfl g)⟩

/-- The corners of any tetrahedron belong to it. -/
theorem corner_inTet (t : Fin 4 → Z3) (i : Fin 4) : InTet t (t i) := by
  refine ⟨fun j => delta j i, fun j => ?_, ?_, fun k => ?_⟩
  · show 0 ≤ delta j i
    unfold delta; split <;> decide
  · rw [sum_single i _ fun j hj => delta_ne hj, delta_self]
  · rw [← sum_delta i fun j => toVec3 (t j) k]; exact sum_congr fun j => Rat.mul_comm _ _

/-- **The lattice points of Reeve's tetrahedron are its four corners**, for every `r ≥ 1`. -/
theorem reeve_points (r : Int) (p : Z3) : InTet (reeve r) p ↔ ∃ i, p = reeve r i := by
  constructor
  · rintro ⟨l, h⟩; obtain ⟨i, hi, _⟩ := reeve_weights h; exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩; exact corner_inTet _ i

/-- Reeve's tetrahedra have no interior and four boundary lattice points. -/
theorem reeve_counts {r : Int} (hr : 1 ≤ r) : HasCounts (reeve r) 0 4 := by
  have hno : ∀ p, ¬ InteriorTet (reeve r) p := by
    rintro p ⟨l, h, hpos⟩
    obtain ⟨i, _, hi⟩ := reeve_weights h
    by_cases e : i = 0
    · have := hpos 1; rw [hi 1 (by rw [e]; decide)] at this; exact absurd this (by decide)
    · have := hpos 0; rw [hi 0 (fun g => e g.symm)] at this; exact absurd this (by decide)
  refine ⟨by rw [vol6_reeve]; omega, ⟨[], .nil, rfl, fun p => ⟨fun h => by simp at h, fun h => absurd h (hno p)⟩⟩,
    [reeve r 0, reeve r 1, reeve r 2, reeve r 3], ?_, rfl, fun p => ?_⟩
  · have ne : ∀ {a b : Z3} (k : Fin 3), a k ≠ b k → a ≠ b := fun k h e => h (congrFun e k)
    have n01 : reeve r 0 ≠ reeve r 1 := ne 0 (show (0 : Int) ≠ 1 by decide)
    have n02 : reeve r 0 ≠ reeve r 2 := ne 1 (show (0 : Int) ≠ 1 by decide)
    have n03 : reeve r 0 ≠ reeve r 3 := ne 0 (show (0 : Int) ≠ 1 by decide)
    have n12 : reeve r 1 ≠ reeve r 2 := ne 0 (show (1 : Int) ≠ 0 by decide)
    have n13 : reeve r 1 ≠ reeve r 3 := ne 1 (show (0 : Int) ≠ 1 by decide)
    have n23 : reeve r 2 ≠ reeve r 3 := ne 0 (show (0 : Int) ≠ 1 by decide)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨n01, n02, n03⟩, ⟨n12, n13⟩, n23, fun h => h, .nil⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, hno p, not_false_eq_true, and_true, reeve_points r]
    constructor
    · rintro (h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    · rintro ⟨⟨_ | _ | _ | _ | k, hk⟩, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · omega

/-- **No formula of Pick's kind in space.** No function of the numbers of interior and boundary
lattice points gives the volume of every lattice tetrahedron. -/
theorem no_pick_in_space : ¬ ∃ f : Nat → Nat → Rat,
    ∀ (t : Fin 4 → Z3) (I B : Nat), HasCounts t I B → ((vol6 t).natAbs : Rat) / 6 = f I B := by
  rintro ⟨f, hf⟩
  have h1 := hf _ _ _ (reeve_counts (r := 1) (by decide))
  have h2 := hf _ _ _ (reeve_counts (r := 2) (by decide))
  rw [vol6_reeve, ← h1, vol6_reeve] at h2
  exact absurd h2 (by decide +kernel)

/-! ## Convex polygons -/

/-- The next index on a cycle. -/
def nxt {k : Nat} (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩

theorem exists_prev {k : Nat} (j : Fin k) : ∃ i, nxt i = j := by
  by_cases h : j.1 = 0
  · refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩
    show (k - 1 + 1) % k = j.1
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h]
  · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
    show (j.1 - 1 + 1) % k = j.1
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.2]

/-- **A cycle of left turns contains the intersection of its half planes.** If the cycle `v` turns left
at every corner, then every rational point on the left of all edges lies in the hull of `v`. -/
theorem inHull_of_left {k : Nat} (hk : 0 < k) (v : Fin k → Vec 2)
    (hturn : ∀ i, 0 < orientQ (v i) (v (nxt i)) (v (nxt (nxt i)))) (q : Vec 2)
    (hq : ∀ i, 0 ≤ orientQ (v i) (v (nxt i)) q) : InHull v q := by
  refine Classical.not_not.1 fun hno => ?_
  obtain ⟨a, α, hv, haq⟩ := (separation v q).1 hno
  -- the corner that is farthest in the direction `a`
  obtain ⟨j, _, hj⟩ := exists_min (fun _ => True) (fun j => -dot a (v j)) ⟨⟨0, hk⟩, trivial⟩
  obtain ⟨i, rfl⟩ := exists_prev j
  have m1 := hj i trivial
  have m2 := hj (nxt (nxt i)) trivial
  have m3 := hv (nxt i)
  have t := hturn i
  have q1 := hq i
  have q2 := hq (nxt i)
  have two : ∀ w : Vec 2, dot a w = a 0 * w 0 + a 1 * w 1 := fun w => by
    show a 0 * w 0 + (a 1 * w 1 + 0) = _; grind
  rw [two] at m1 m2 m3 haq
  rw [two] at m1 m2
  revert m1 m2 m3 t q1 q2
  generalize v i = u
  generalize v (nxt i) = w
  generalize v (nxt (nxt i)) = z
  intro m1 m2 m3 t q1 q2
  have p1 := Rat.mul_nonneg q1 (show 0 ≤ (a 0 * w 0 + a 1 * w 1) - (a 0 * z 0 + a 1 * z 1) by grind)
  have p2 := Rat.mul_nonneg q2 (show 0 ≤ (a 0 * w 0 + a 1 * w 1) - (a 0 * u 0 + a 1 * u 1) by grind)
  have p3 := Rat.mul_pos t (show 0 < (a 0 * q 0 + a 1 * q 1) - (a 0 * w 0 + a 1 * w 1) by grind)
  simp only [orientQ] at p1 p2 p3
  grind

/-- Points on the left of an edge form a convex set. -/
theorem left_convex (a b : Vec 2) : Convex fun q => 0 ≤ orientQ a b q := by
  intro x y t hx hy h0 h1
  have h2 := Rat.mul_nonneg h0 hx
  have h3 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) hy
  simp only [orientQ] at *
  grind

/-- **Soundness of a convex hull certificate.** Let `v` be a cycle of input points that turns left at
every corner and has all input points on the left of every edge. Then the hull of the input, the hull of
the cycle and the intersection of the half planes of the edges are the same set. -/
theorem hull_certificate {m k : Nat} (hk : 0 < k) (p : Fin m → Vec 2) (f : Fin k → Fin m)
    (hturn : ∀ i, 0 < orientQ (p (f i)) (p (f (nxt i))) (p (f (nxt (nxt i)))))
    (hleft : ∀ i j, 0 ≤ orientQ (p (f i)) (p (f (nxt i))) (p j)) (q : Vec 2) :
    (InHull p q ↔ InHull (fun i => p (f i)) q) ∧
    (InHull p q ↔ ∀ i, 0 ≤ orientQ (p (f i)) (p (f (nxt i))) q) := by
  have h1 : InHull p q → ∀ i, 0 ≤ orientQ (p (f i)) (p (f (nxt i))) q := fun ⟨_, hl⟩ i =>
    (left_convex _ _).comb hl fun j _ => hleft i j
  have h2 : (∀ i, 0 ≤ orientQ (p (f i)) (p (f (nxt i))) q) → InHull (fun i => p (f i)) q :=
    inHull_of_left hk _ hturn q
  have h3 : InHull (fun i => p (f i)) q → InHull p q := fun ⟨_, hr⟩ => ⟨_, push_convComb f hr⟩
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, h1, fun h => h3 (h2 h)⟩

end DiscreteGeometryConvexity
