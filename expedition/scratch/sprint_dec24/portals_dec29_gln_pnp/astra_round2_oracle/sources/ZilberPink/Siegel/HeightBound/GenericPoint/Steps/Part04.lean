import ZilberPink.Siegel.HeightBound.PunctureStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}

theorem ha2_inv {n : Type} [Fintype n] [DecidableEq n] (Y0 Y1 : Matrix n n ℝ) (h0 : Y0.PosDef) (h1 : Y1.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ Y0 *ᵥ y ≤ κ * (y ⬝ᵥ Y1 *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ Y1⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ Y0⁻¹ *ᵥ p) := by
  have e1 : Y1 *ᵥ (Y1⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : Y0 *ᵥ (Y0⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize Y1⁻¹ *ᵥ p = y at e1 ⊢
  generalize Y0⁻¹ *ᵥ p = z at e0 ⊢
  have hs : Y0ᵀ = Y0 := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ Y0 *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have e3 := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have e4 := h y
  rw [e1, dotProduct_comm y p] at e4
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at e3
  have e5 : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left e5 hκ

theorem ha2_form (τ : Pt g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : hq τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold hq qf cx
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem ha2_symm (v : SymmetricCoordinateSpace g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem ha2_sub (v : SymmetricCoordinateSpace g) (S : Pt g) (hS : S.IsSymm) : sym (v - upperTriangleCoords S) = sym v - S := by
  ext i j
  simp only [sym, upperTriangleCoords, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem ha2_act (j3 : AxSchanuelOnArc.J3) (γ : Sp g) (v : SymmetricCoordinateSpace g) (hv : v ∈ HS g) (x : SymplecticIndex g → ℝ) :
    hq (sym (actV γ v)) (spR ℝ γ *ᵥ x) = hq (sym v) x := by
  have e : cx (sym (actV γ v)) = AdR ℝ γ (cx (sym v)) := ((j3 g).2.2 γ).2 v hv
  have hm : ∀ a b : Mat g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : spR ℝ γ⁻¹ * spR ℝ γ = 1 := by
    unfold spR
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have hJ : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (spR ℝ γ)ᵀ * J (Fin g) ℝ * spR ℝ γ = J (Fin g) ℝ := by
    unfold spR
    rw [← hJ, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold hq qf
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold AdR
  calc _ = -((spR ℝ γ)ᵀ * J (Fin g) ℝ * spR ℝ γ * cx (sym v) * (spR ℝ γ⁻¹ * spR ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem ha2_zero (ha1 : HarnackDiscScalar) (a : El g) (ha : a.ok) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    hq (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * hq (sym (a.β a.c)) (Sum.elim p 0) ∧
    hq (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * hq (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have him : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := ha1 (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [him]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [him] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [ha2_form _ (ha2_symm _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨ha2_inv _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    ha2_inv _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem ha2_shift (p q : Fin g → ℝ) (hq0 : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => hq0 (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem ha2 : HarnackDiscSiegelOfParts := by
  intro _ j2 j3 ha1 g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases hq0 : q = 0
  · subst hq0
    exact ha2_zero ha1 a ha t ht p
  obtain ⟨S, hS, hSq⟩ := ha2_shift p q hq0
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have him : ∀ τ : Pt g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have hre : ∀ τ : Pt g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ HS g, v - upperTriangleCoords (S.map ofReal) ∈ HS g := fun v hv =>
    ⟨ha2_symm _, by rw [ha2_sub _ _ hSc, him]; exact hv.2⟩
  let γ : Sp g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : spR ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have hJ : spR ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [spR, γ, Matrix.J, Matrix.one_apply]
    rw [hJ, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have hv : ∀ v ∈ HS g, hq (sym v) (Sum.elim p q) = hq (sym (actV γ (v - upperTriangleCoords (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v hv
    rw [← hγ, ha2_act j3 γ _ (hmem v hv), ha2_form _ (ha2_symm _), ha2_form _ (ha2_symm _), ha2_sub _ _ hSc, him, hre,
      sub_mulVec, hSq, zero_sub, neg_sub]
  have hok : El.ok ⟨a.c, a.R, fun u => actV γ (a.β u - upperTriangleCoords (S.map ofReal))⟩ :=
    ⟨ha.1, ((j3 g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((j2 g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := ha2_zero ha1 _ hok t ht (-q)
  rw [← hv _ (ha.2.2 ht), ← hv _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end SiegelZilberPink.SiegelHeightBound
