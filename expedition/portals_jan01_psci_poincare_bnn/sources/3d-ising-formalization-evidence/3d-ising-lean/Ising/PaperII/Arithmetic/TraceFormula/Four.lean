import Ising.PaperII.Arithmetic.TraceFormula.Cubic

set_option autoImplicit false

/-!
# Stage P2A: Theorem `thm:trace4` (Appendix H.1), sharp order and order independence

For a graph with bonds labelled by an axis `i = dir b ∈ {1, …, d}`, the vertex weight `t Y_d`
and the bond weights `y_i⁻¹` (Appendices G and H of Paper II; `d = 4` in `thm:trace4`):

* `Φ_G^{(d)}` written out (`p2A_PhiDir_eq`) and the normalized partition function
  `Q_G^{(d)}` of (eq:directional-Q) as the second form of (eq:Qdef) (`p2A_QG_dir`);
* Theorem `thm:trace4` for an arbitrary field with a primitive `q`-th root of unity:
  `T_q Φ^{(d)} = CT_z Φ^{(d)} = Q^{(d)}` for `q > Δ(G)` (`p2A_trace4_general`);
* the field `ℚ(ζ_q, t, y_1, …, y_4)` of the theorem (`p2A_kd 4 q`), the four-dimensional torus
  and the finite subsets of `ℤ⁴` with plus boundary conditions (`p2A_trace4_torus`,
  `p2A_trace4_box`);
* sharpness: on these graphs `T_q Φ^{(4)} = Q^{(4)}` holds if and only if `q` exceeds every
  degree; with a vertex of degree eight, if and only if `q ≥ 9`
  (`p2A_trace4_torus_sharp`, `p2A_trace4_box_sharp`).
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

section General

variable {k : Type*} [Field k] {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B] {d : ℕ}
  {q : ℕ} [NeZero q] {ζ : k}

/-- The Laurent polynomial `Φ_G^{(d)}` of Appendix H.1 written out:
`∏_v (1 + t Y_d z_v^{-d_v}) ∏_b (1 + z_v + z_w + y_{i(b)}⁻¹ z_v z_w)`. -/
theorem p2A_PhiDir_eq (src dst : B → Λ) (dir : B → Fin d) (t : k) (y : Fin d → k) :
    p2A_PhiDir src dst dir t y =
      (∏ v, (1 + algebraMap k (p2A_L k Λ) (t * ∏ i, y i) *
        (p2A_z k v ^ p2A_deg src dst v)⁻¹)) *
      ∏ b, (1 + p2A_z k (src b) + p2A_z k (dst b) +
        algebraMap k (p2A_L k Λ) (y (dir b))⁻¹ * p2A_z k (src b) * p2A_z k (dst b)) :=
  rfl

/-- (eq:directional-Q) When every vertex is the first end of at most one bond in each
direction, `e_i(S) ≤ |S|`, and the vertex and bond factors selected by `S` give
`t^{|S|} Y_d^{|S|} ∏_i y_i^{-e_i(S)} = t^{|S|} ∏_i y_i^{p_i(S)}`: the second form of (eq:Qdef)
with the directional weights is `Q_G^{(d)}`. -/
theorem p2A_QG_dir (src dst : B → Λ) (dir : B → Fin d)
    (hsrc : ∀ b b', dir b = dir b' → src b = src b' → b = b') (t : k) (y : Fin d → k)
    (hy : ∀ i, y i ≠ 0) :
    p2A_QG src dst (p2A_dirA t y) (p2A_dirW dir y) = p2A_QDir src dst dir t y := by
  classical
  unfold p2A_QG p2A_QDir
  apply Finset.sum_congr rfl
  intro S _
  have he : ∀ i, ((p2A_inner src dst S).filter fun b => dir b = i).card ≤ S.card := by
    intro i
    apply Finset.card_le_card_of_injOn src
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      have h1 := hb.1
      rw [p2A_inner, Finset.mem_filter] at h1
      exact h1.2.1
    · intro b hb b' hb' h
      rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
      exact hsrc b b' (hb.2.trans hb'.2.symm) h
  have h1 : ∏ b ∈ p2A_inner src dst S, p2A_dirW dir y b =
      ∏ i, ((y i)⁻¹) ^ ((p2A_inner src dst S).filter fun b => dir b = i).card := by
    rw [← Finset.prod_fiberwise (p2A_inner src dst S) dir (p2A_dirW dir y)]
    apply Finset.prod_congr rfl
    intro i _
    have h3 : ∀ b ∈ (p2A_inner src dst S).filter (fun b => dir b = i),
        p2A_dirW dir y b = (y i)⁻¹ := by
      intro b hb
      change (y (dir b))⁻¹ = (y i)⁻¹
      rw [(Finset.mem_filter.mp hb).2]
    rw [Finset.prod_congr rfl h3, Finset.prod_const]
  rw [h1]
  simp only [p2A_dirA, Finset.prod_const]
  rw [mul_pow, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h2 : y i ^ S.card =
      y i ^ (S.card - ((p2A_inner src dst S).filter fun b => dir b = i).card) *
        y i ^ ((p2A_inner src dst S).filter fun b => dir b = i).card := by
    rw [← pow_add, Nat.sub_add_cancel (he i)]
  rw [h2, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hy i)), mul_one]

/-- (Theorem `thm:trace4`), order independence, in general form: for every order `q` exceeding
the maximal degree `Δ(G)`, `T_q Φ_G^{(d)} = CT_z Φ_G^{(d)} = Q_G^{(d)}`. -/
theorem p2A_trace4_general (hζ : IsPrimitiveRoot ζ q) (src dst : B → Λ) (dir : B → Fin d)
    (hsrc : ∀ b b', dir b = dir b' → src b = src b' → b = b') (t : k) (y : Fin d → k)
    (hy : ∀ i, y i ≠ 0) (hq : ∀ v, p2A_deg src dst v < q) :
    p2A_Tq k Λ q (p2A_PhiDir src dst dir t y) =
        algebraMap k (p2A_Estar k Λ q)
          (p2A_CT (p2A_PhiL src dst (p2A_dirA t y) (p2A_dirW dir y))) ∧
      p2A_CT (p2A_PhiL src dst (p2A_dirA t y) (p2A_dirW dir y)) =
        p2A_QDir src dst dir t y :=
  ⟨p2A_Qct hζ src dst _ _ hq,
    (p2A_CT_PhiL src dst _ _).trans (p2A_QG_dir src dst dir hsrc t y hy)⟩

end General

/-! ### The field `ℚ(ζ_q, t, y_1, …, y_d)` -/

section Field

variable (d q : ℕ) [NeZero q]

/-- `ζ_q` is a primitive `q`-th root of unity of `ℚ(ζ_q, t, y)`. -/
theorem p2A_zetad_primitive : IsPrimitiveRoot (p2A_zetad d q) q :=
  (p2A_zetaQ_spec q).map_of_injective
    (algebraMap (CyclotomicField q ℚ) (p2A_kd d q)).injective

/-- The indeterminates `y_i` are nonzero. -/
theorem p2A_yd_ne_zero (i : Fin d) : p2A_yd d q i ≠ 0 := by
  rw [p2A_yd, Ne, map_eq_zero_iff _ (algebraMap (p2A_Fd d q) (p2A_kd d q)).injective, p2A_yF,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact MvPolynomial.X_ne_zero i

/-- `t` is transcendental over `F = ℚ(ζ_q)(y_1, …, y_d)`. -/
theorem p2A_td_transcendental : Transcendental (p2A_Fd d q) (p2A_td d q) := by
  rw [transcendental_iff]
  intro p hp
  rw [p2A_td, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply] at hp
  exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hp

end Field

/-! ### The lattices of Appendix H -/

section Lattices

variable {d : ℕ}

/-- For each axis `i` there is exactly one bond `(x, i)` of the torus with `x = g i`. -/
theorem p2A_torusd_card_fiber (N : Fin d → ℕ) [∀ i, NeZero (N i)]
    (g : Fin d → p2A_TorusSite N) :
    (Finset.univ.filter fun b : p2A_TorusSite N × Fin d => b.1 = g b.2).card = d := by
  have h : (Finset.univ.filter fun b : p2A_TorusSite N × Fin d => b.1 = g b.2).card =
      (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_nbij' (fun b => b.2) (fun i => (g i, i)) ?_ ?_ ?_ ?_
    · intro b _
      exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro i _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact Prod.ext hb.2.symm rfl
    · intro i _
      rfl
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- Every vertex of the `d`-dimensional torus has degree `2d` (eight for `d = 4`). -/
theorem p2A_torusd_deg (N : Fin d → ℕ) [∀ i, NeZero (N i)] (v : p2A_TorusSite N) :
    p2A_deg (p2A_torusdSrc N) (p2A_torusdDst N) v = 2 * d := by
  rw [p2A_deg]
  have h1 : (Finset.univ.filter fun b : p2A_TorusSite N × Fin d => p2A_torusdSrc N b = v) =
      Finset.univ.filter fun b : p2A_TorusSite N × Fin d => b.1 = (fun _ => v) b.2 := rfl
  have h2 : (Finset.univ.filter fun b : p2A_TorusSite N × Fin d =>
      p2A_torusdDst N b = v).card = d := by
    have h3 := p2A_torusd_card_fiber N (fun i => v - Pi.single i 1)
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) h3
    intro b _
    exact (eq_sub_iff_add_eq (a := b.1) (b := v) (c := Pi.single b.2 1)).symm
  rw [h1, h2, p2A_torusd_card_fiber N (fun _ => v), two_mul]

/-- The bonds of the torus with all side lengths at least two are not loops. -/
theorem p2A_torusd_loopless (N : Fin d → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i)
    (b : p2A_TorusSite N × Fin d) : p2A_torusdSrc N b ≠ p2A_torusdDst N b := by
  intro h
  have h1 : b.1 b.2 = (b.1 + Pi.single b.2 1 : p2A_TorusSite N) b.2 := congrFun h b.2
  rw [Pi.add_apply, Pi.single_eq_same, left_eq_add] at h1
  have h2 : ((1 : ℕ) : ZMod (N b.2)) = 0 := by
    rw [Nat.cast_one]
    exact h1
  have h3 := (ZMod.natCast_eq_zero_iff 1 (N b.2)).mp h2
  have h4 := Nat.le_of_dvd Nat.one_pos h3
  have h5 := hN b.2
  omega

/-- The degrees in a finite `V ⊆ ℤ^d` are at most `2d`. -/
theorem p2A_lat_deg_le (V : Finset (Fin d → ℤ)) (v : {x // x ∈ V}) :
    p2A_deg (p2A_latSrc V) (p2A_latDst V) v ≤ 2 * d := by
  have h1 : ∀ f : {b // b ∈ p2A_latBonds V} → {x // x ∈ V},
      (∀ b b', f b = f b' → b.1.2 = b'.1.2 → b = b') →
      (Finset.univ.filter fun b => f b = v).card ≤ d := by
    intro f hf
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun b => f b = v)
      (t := (Finset.univ : Finset (Fin d))) (fun b => b.1.2) (fun _ _ => Finset.mem_univ _) (by
        intro b hb b' hb' h
        rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
        exact hf b b' (hb.2.trans hb'.2.symm) h)
    simpa using h
  rw [p2A_deg]
  have h2 := h1 (p2A_latSrc V) (by
    intro b b' h hi
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val h) hi)
  have h3 := h1 (p2A_latDst V) (by
    intro b b' h hi
    apply Subtype.ext
    have h4 : b.1.1 + Pi.single b.1.2 1 = b'.1.1 + Pi.single b'.1.2 1 := congrArg Subtype.val h
    rw [hi] at h4
    exact Prod.ext (add_right_cancel h4) hi)
  omega

/-- The bonds of a finite `V ⊆ ℤ^d` are not loops. -/
theorem p2A_lat_loopless (V : Finset (Fin d → ℤ)) (b : {b // b ∈ p2A_latBonds V}) :
    p2A_latSrc V b ≠ p2A_latDst V b := by
  intro h
  have h1 : b.1.1 = b.1.1 + Pi.single b.1.2 1 := congrArg Subtype.val h
  have h2 := congrFun h1 b.1.2
  simp at h2

end Lattices

/-! ### Theorem `thm:trace4` -/

section Trace4

variable (q : ℕ) [NeZero q]

/-- On the torus a bond is determined by its first end and its axis. -/
theorem p2A_torusd_hsrc {d : ℕ} (N : Fin d → ℕ) (b b' : p2A_TorusSite N × Fin d)
    (h1 : p2A_torusdDir N b = p2A_torusdDir N b') (h2 : p2A_torusdSrc N b = p2A_torusdSrc N b') :
    b = b' :=
  Prod.ext h2 h1

/-- In a finite `V ⊆ ℤ^d` a bond is determined by its first end and its axis. -/
theorem p2A_lat_hsrc {d : ℕ} (V : Finset (Fin d → ℤ)) (b b' : {b // b ∈ p2A_latBonds V})
    (h1 : p2A_latDir V b = p2A_latDir V b') (h2 : p2A_latSrc V b = p2A_latSrc V b') :
    b = b' :=
  Subtype.ext (Prod.ext (congrArg Subtype.val h2) h1)

/-- (Theorem `thm:trace4`) with its sharpness, for a graph without loops in which a bond is
determined by its first end and its axis, over `ℚ(ζ_q, t, y_1, …, y_d)`:
`T_q Φ^{(d)} = Q^{(d)}` if and only if `q` exceeds every degree. -/
theorem p2A_trace4_iff (d : ℕ) {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B]
    (src dst : B → Λ) (dir : B → Fin d)
    (hsrc : ∀ b b', dir b = dir b' → src b = src b' → b = b') (hloop : ∀ b, src b ≠ dst b) :
    p2A_Tq (p2A_kd d q) Λ q (p2A_PhiDir src dst dir (p2A_td d q) (p2A_yd d q)) =
      algebraMap (p2A_kd d q) (p2A_Estar (p2A_kd d q) Λ q)
        (p2A_QDir src dst dir (p2A_td d q) (p2A_yd d q)) ↔ ∀ v, p2A_deg src dst v < q := by
  have ha : (fun _ : Λ => p2A_td d q *
      algebraMap (p2A_Fd d q) (p2A_kd d q) (∏ i, p2A_yF d q i)) =
      p2A_dirA (p2A_td d q) (p2A_yd d q) := by
    funext u
    rw [map_prod]
    rfl
  have hw : (fun b : B => algebraMap (p2A_Fd d q) (p2A_kd d q) ((p2A_yF d q (dir b))⁻¹)) =
      p2A_dirW dir (p2A_yd d q) := by
    funext b
    rw [map_inv₀]
    rfl
  have h := p2A_Tq_eq_CT_iff (p2A_zetad_primitive d q) src dst hloop (p2A_td d q)
    (p2A_td_transcendental d q) (fun _ => ∏ i, p2A_yF d q i)
    (fun b => (p2A_yF d q (dir b))⁻¹)
  rw [ha, hw, p2A_CT_PhiL, p2A_QG_dir src dst dir hsrc _ _ (p2A_yd_ne_zero d q)] at h
  exact h

/-- (Theorem `thm:trace4`) on the four-dimensional torus with side lengths `N_i`, over
`ℚ(ζ_q, t, y)`: `T_q Φ^{(4)} = CT_z Φ^{(4)} = Q^{(4)}` for `q > Δ(G) = 8`. -/
theorem p2A_trace4_torus (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (hq : 8 < q) :
    p2A_Tq (p2A_kd 4 q) (p2A_TorusSite N) q
        (p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 q)
          (p2A_yd 4 q)) =
      algebraMap (p2A_kd 4 q) (p2A_Estar (p2A_kd 4 q) (p2A_TorusSite N) q)
        (p2A_CT (p2A_PhiL (p2A_torusdSrc N) (p2A_torusdDst N)
          (p2A_dirA (p2A_td 4 q) (p2A_yd 4 q)) (p2A_dirW (p2A_torusdDir N) (p2A_yd 4 q)))) ∧
    p2A_CT (p2A_PhiL (p2A_torusdSrc N) (p2A_torusdDst N)
        (p2A_dirA (p2A_td 4 q) (p2A_yd 4 q)) (p2A_dirW (p2A_torusdDir N) (p2A_yd 4 q))) =
      p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 q)
        (p2A_yd 4 q) :=
  p2A_trace4_general (p2A_zetad_primitive 4 q) _ _ _ (p2A_torusd_hsrc N) _ _
    (p2A_yd_ne_zero 4 q) (fun v => by rw [p2A_torusd_deg]; omega)

/-- (Theorem `thm:trace4`), sharpness on the four-dimensional torus (side lengths at least two;
the paper has at least three): `T_q Φ^{(4)} = Q^{(4)}` holds if and only if `q ≥ 9`. "On a graph
with a vertex of degree eight the smallest admissible value of `q` is nine." -/
theorem p2A_trace4_torus_sharp (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i) :
    p2A_Tq (p2A_kd 4 q) (p2A_TorusSite N) q
        (p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 q)
          (p2A_yd 4 q)) =
      algebraMap (p2A_kd 4 q) (p2A_Estar (p2A_kd 4 q) (p2A_TorusSite N) q)
        (p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 q)
          (p2A_yd 4 q)) ↔ 9 ≤ q := by
  rw [p2A_trace4_iff q 4 _ _ _ (p2A_torusd_hsrc N) (p2A_torusd_loopless N hN)]
  constructor
  · intro h
    have h1 := h (fun _ => 0)
    rw [p2A_torusd_deg] at h1
    omega
  · intro h v
    rw [p2A_torusd_deg]
    omega

/-- (Theorem `thm:trace4`) for a finite `V ⊆ ℤ⁴` with plus boundary conditions (a box), over
`ℚ(ζ_q, t, y)`: `T_q Φ^{(4)} = CT_z Φ^{(4)} = Q^{(4)}` for `q > Δ(G)`. -/
theorem p2A_trace4_box (V : Finset (Fin 4 → ℤ))
    (hq : ∀ v, p2A_deg (p2A_latSrc V) (p2A_latDst V) v < q) :
    p2A_Tq (p2A_kd 4 q) {x // x ∈ V} q
        (p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) (p2A_td 4 q)
          (p2A_yd 4 q)) =
      algebraMap (p2A_kd 4 q) (p2A_Estar (p2A_kd 4 q) {x // x ∈ V} q)
        (p2A_CT (p2A_PhiL (p2A_latSrc V) (p2A_latDst V)
          (p2A_dirA (p2A_td 4 q) (p2A_yd 4 q)) (p2A_dirW (p2A_latDir V) (p2A_yd 4 q)))) ∧
    p2A_CT (p2A_PhiL (p2A_latSrc V) (p2A_latDst V)
        (p2A_dirA (p2A_td 4 q) (p2A_yd 4 q)) (p2A_dirW (p2A_latDir V) (p2A_yd 4 q))) =
      p2A_QDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) (p2A_td 4 q) (p2A_yd 4 q) :=
  p2A_trace4_general (p2A_zetad_primitive 4 q) _ _ _ (p2A_lat_hsrc V) _ _
    (p2A_yd_ne_zero 4 q) hq

/-- (Theorem `thm:trace4`), sharpness for a finite `V ⊆ ℤ⁴` with plus boundary conditions:
`T_q Φ^{(4)} = Q^{(4)}` holds if and only if `q` exceeds every degree. -/
theorem p2A_trace4_box_iff (V : Finset (Fin 4 → ℤ)) :
    p2A_Tq (p2A_kd 4 q) {x // x ∈ V} q
        (p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) (p2A_td 4 q)
          (p2A_yd 4 q)) =
      algebraMap (p2A_kd 4 q) (p2A_Estar (p2A_kd 4 q) {x // x ∈ V} q)
        (p2A_QDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) (p2A_td 4 q)
          (p2A_yd 4 q)) ↔ ∀ v, p2A_deg (p2A_latSrc V) (p2A_latDst V) v < q :=
  p2A_trace4_iff q 4 _ _ _ (p2A_lat_hsrc V) (p2A_lat_loopless V)

/-- (Theorem `thm:trace4`), last sentence, for a finite `V ⊆ ℤ⁴` with plus boundary conditions:
"On a graph with a vertex of degree eight the smallest admissible value of `q` is nine." -/
theorem p2A_trace4_box_sharp (V : Finset (Fin 4 → ℤ)) (v : {x // x ∈ V})
    (hv : p2A_deg (p2A_latSrc V) (p2A_latDst V) v = 8) :
    p2A_Tq (p2A_kd 4 q) {x // x ∈ V} q
        (p2A_PhiDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) (p2A_td 4 q)
          (p2A_yd 4 q)) =
      algebraMap (p2A_kd 4 q) (p2A_Estar (p2A_kd 4 q) {x // x ∈ V} q)
        (p2A_QDir (p2A_latSrc V) (p2A_latDst V) (p2A_latDir V) (p2A_td 4 q)
          (p2A_yd 4 q)) ↔ 9 ≤ q := by
  rw [p2A_trace4_box_iff]
  constructor
  · intro h
    have h1 := h v
    omega
  · intro h u
    have h1 := p2A_lat_deg_le V u
    omega

/-- (Appendix H.1, end of the proof of `thm:trace4`) "Both `T_7` and `T_8` retain nonconstant
monomials": on the four-dimensional torus the normalized traces of order seven and eight are
not the constant term. -/
theorem p2A_trace4_seven_eight (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, 2 ≤ N i) :
    p2A_Tq (p2A_kd 4 7) (p2A_TorusSite N) 7
        (p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 7)
          (p2A_yd 4 7)) ≠
      algebraMap (p2A_kd 4 7) (p2A_Estar (p2A_kd 4 7) (p2A_TorusSite N) 7)
        (p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 7)
          (p2A_yd 4 7)) ∧
    p2A_Tq (p2A_kd 4 8) (p2A_TorusSite N) 8
        (p2A_PhiDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 8)
          (p2A_yd 4 8)) ≠
      algebraMap (p2A_kd 4 8) (p2A_Estar (p2A_kd 4 8) (p2A_TorusSite N) 8)
        (p2A_QDir (p2A_torusdSrc N) (p2A_torusdDst N) (p2A_torusdDir N) (p2A_td 4 8)
          (p2A_yd 4 8)) :=
  ⟨fun h => absurd ((p2A_trace4_torus_sharp 7 N hN).mp h) (by norm_num),
    fun h => absurd ((p2A_trace4_torus_sharp 8 N hN).mp h) (by norm_num)⟩

end Trace4

end

end Ising3D
