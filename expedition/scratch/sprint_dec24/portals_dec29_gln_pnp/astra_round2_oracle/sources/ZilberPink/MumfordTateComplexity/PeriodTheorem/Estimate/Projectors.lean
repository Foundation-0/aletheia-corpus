import ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.RationalComponents

set_option autoImplicit false
noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem ent_mul_le {A B : Matrix ι ι ℝ} {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : ι) :
    |(A * B) i j| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hA i l) (hB l j) (abs_nonneg _) ((abs_nonneg _).trans (hA i l)))).trans_eq (by simp))

theorem abs_entry_le_of_posSemidef {A : Matrix ι ι ℝ} (h : A.PosSemidef) {a : ℝ} (ha : ∀ i, A i i ≤ a) (i j : ι) : |A i j| ≤ a := by
  have s : A j i = A i j := h.1.apply i j
  have p := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have q := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, one_mul] at p q
  rw [abs_le]
  constructor <;> linarith [ha i, ha j]

theorem proj_ex {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {W : Submodule ℝ (ι → ℝ)} (pol : Pol E J) (r : IsRat W)
    (st : ∀ x ∈ W, J *ᵥ x ∈ W) : ∃ P : Matrix ι ι ℚ, (∀ x, qr P *ᵥ x ∈ W) ∧ ∀ w ∈ W, ∀ x, om E w (x - qr P *ᵥ x) = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (ι → ℚ), ∀ x, x ∈ U ↔ (fun i => (x i : ℝ)) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft ι), fun _ => Iff.rfl⟩
  have o : ∀ v ∈ LinearMap.BilinForm.orthogonal (toBilin' (zq E)) U, ∀ w ∈ W, om E w (fun i => (v i : ℝ)) = 0 := by
    refine fun v hv w hw => (Submodule.span_le (p := LinearMap.ker
      ((toBilin' (E.map (Int.cast : ℤ → ℝ))).flip fun i => (v i : ℝ)))).2 ?_ (r hw) |> (toBilin'_apply' _ _ _).symm.trans
    rintro _ ⟨h, a, rfl⟩
    have : toBilin' (zq E) _ v = 0 := hv (fun i => a i) ((hU _).2 (by simp only [Rat.cast_intCast]; exact h))
    change toBilin' _ _ _ = 0
    simp only [toBilin'_apply, zq, zv, map_apply] at this ⊢
    exact_mod_cast this
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (zq E)) (W := U) fun x y h => by
      rw [toBilin'_apply'] at h ⊢
      rw [dotProduct_mulVec, ← mulVec_transpose, show (zq E)ᵀ = zq Eᵀ from rfl, pol.skew, intMatrixToRat_neg, neg_mulVec,
        dotProduct_comm, dotProduct_neg, h, neg_zero]).2 (Submodule.disjoint_def.2 fun x hx h => by
      by_contra x0
      exact (pol.pos _ fun e => x0 (funext fun i => by exact_mod_cast (show (x i : ℝ) = 0 from congrFun e i))).ne'
        (o x h _ (st _ ((hU x).1 hx))))
  choose u hu v hv e using fun j => Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := Pi.single j 1)))
  have m : ∀ (u : ι → ι → ℚ) x, qr (of u)ᵀ *ᵥ x = ∑ j, x j • fun i => (u j i : ℝ) := fun u x => by
    ext i
    simp [qr, mulVec, dotProduct, mul_comm]
  refine ⟨(of u)ᵀ, fun x => m u x ▸ W.sum_mem fun j _ => W.smul_mem _ ((hU _).1 (hu j)), fun w hw x => ?_⟩
  have : (of u)ᵀ + (of v)ᵀ = 1 := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp [one_apply, Pi.single_apply])
  rw [show x - qr (of u)ᵀ *ᵥ x = qr (of v)ᵀ *ᵥ x by
    rw [sub_eq_iff_eq_add', ← add_mulVec, ← show qr _ = qr _ + qr _ from map_add qR _ _, this,
      show qr 1 = 1 from map_one qR, one_mulVec], m, om, mulVec_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mulVec_smul, dotProduct_smul, ← om, o _ (hv j) w hw, smul_zero]

theorem e1 : E1 := by
  refine fun ι _ _ => ⟨Fintype.card ι ^ 3 + 2, fun E J W X pol hE hJ r st => ?_⟩
  obtain ⟨P, p1, p2⟩ := proj_ex pol r st
  obtain ⟨f1, f2⟩ := pol.form
  have fix : ∀ x ∈ W, qr P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (pol.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, om E x y = x ⬝ᵥ qr (zq E) *ᵥ y := fun x y => by
    rw [om]
    congr 2
  have sk : (qr (zq E))ᵀ = -qr (zq E) := (congrArg (fun x => qr (zq x)) pol.skew).trans (map_neg (qR.comp intMatrixToRatHom) E)
  have sq : qr (zq E) * qr (zq E) = -1 := by
    rw [← qr_mul, ← intMatrixToRat_mul, hE.1]
    exact (map_neg (qR.comp intMatrixToRatHom) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |qr (zq E) i j| ≤ 1 := fun i j => by
    simp only [qr, zq, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * qr P = qr P * J ∧ ∀ i j, |qr P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize qr (zq E) = e at *
  generalize qr P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have a4 : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], a4, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have a5 : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← a4, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [a5, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, a5, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := ent_mul_le (ent_mul_le hJ b) (abs_entry_le_of_posSemidef s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (ent_mul_le b hJ l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, pol.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have X0 := (abs_nonneg _).trans (hJ i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nat_le_pow (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

end MumfordTateComplexity
