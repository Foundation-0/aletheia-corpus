/- Reading edition
Studies a perturbed period map, shows a vanishing first derivative kills the linear
coefficient of a cubic, and proves the map has polynomial coordinates when its inputs do.
-/

import P.PureShimura.A.AdjointRepresentationEigenvectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.negStep
open Matrix Complex PureShimura2.Datum2
open MvPolynomial (eval X C)
open Siegel2 (HasTranscendenceDegreeAtMost partitionEntropy)

variable {D : Datum2} {x y : Vec2 D.n ℝ} {u ξ η Δ q : Vec2 D.n ℂ} {c : SquareMatrix D.n ℂ}

theorem laurent_transfer_of_shift (hx : x ∈ D.X) (h : LaurentPoly x (-I) η) (a : N.isAutomorphismMatrix D (D.e2 η)) (t : D.IsAdjointDomainShift η x y) :
    (∀ u, LaurentPoly y I u → LaurentPoly x I (D.e2 (-η) *ᵥ u)) ∧ ∀ u, D.pm x *ᵥ (D.e2 (-η) *ᵥ u) = 0 → D.pm y *ᵥ u = 0 := by
  obtain ⟨hPointCondition, hPointAux⟩ := e2_neg_mul_self hx h
  have n1 := t.2 ▸ proj_mulVec_eigen_I t.1 (permutationTags y - D.e2 η *ᵥ permutationTags x)
  have e : D.e2 η * D.complexAdjoint x = (D.complexAdjoint y - ad D.L ℂ (permutationTags y - D.e2 η *ᵥ permutationTags x)) * D.e2 η := by
    rw [ad_sub, complexAdjoint, complexAdjoint, sub_sub_cancel, a.2]
  generalize permutationTags y - D.e2 η *ᵥ permutationTags x = m at n1 e
  generalize D.e2 η = g, D.e2 (-η) = g' at hPointCondition hPointAux e ⊢
  have hAdKillsEigenspace : ∀ u, LaurentPoly y I u → ad D.L ℂ m *ᵥ u = 0 := fun u w => (n1.monoElt w).eq_zero_of_laurent_int_mul_I t.1 2 (by push_cast; ring) (by norm_num)
  refine ⟨fun u w => ?_, fun u w => ?_⟩
  · rw [LaurentPoly, mulVec_mulVec, ← one_mul (D.complexAdjoint x), ← hPointCondition, mul_assoc g', e, mul_assoc, mul_assoc, hPointAux, mul_one, ← mulVec_mulVec,
      sub_mulVec, hAdKillsEigenspace u w, sub_zero, w, mulVec_smul]
  · have hPmAdEq : D.pm y * ad D.L ℂ m = ad D.L ℂ m * D.bracket2 y := by
      have s := n1.shift
      have s2 : D.complexAdjoint y * (ad D.L ℂ m * D.complexAdjoint y) = _ := (mul_assoc _ _ _).symm.trans (congrArg (· * D.complexAdjoint y) s)
      simp only [Datum2.pm, bracket2, sq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, s, s2]
      module
    rw [show ad D.L ℂ m * D.bracket2 y = 0 from ext_iff_mulVec.2 fun u => by
      rw [← mulVec_mulVec, hAdKillsEigenspace _ (proj_mulVec_eigen_I t.1 u), zero_mulVec]] at hPmAdEq
    have hPmGEigen : D.pm y * g * D.complexAdjoint x = -I • (D.pm y * g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_sub, hPmAdEq, sub_zero, (adjoint_mul_projections t.1).2.1, smul_mul_assoc]
    have hPmGPmEq : D.pm y * g * D.pm x = D.pm y * g := by
      generalize D.pm y * g = G at hPmGEigen
      simp only [Datum2.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, hPmGEigen, smul_mul_assoc]
      match_scalars
      linear_combination -I_mul_I
    rw [← mul_one (D.pm y), ← hPointAux, ← mul_assoc, ← hPmGPmEq, ← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_zero]

def projectedShift3 (x : Vec2 D.n ℝ) (c : SquareMatrix D.n ℂ) (q η : Vec2 D.n ℂ) : Vec2 D.n ℂ := D.pm x *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (permutationTags x - q + I • η)))

theorem top (h : LaurentPoly x (-I) η) (t : D.IsAdjointDomainShift η x y) (h1 : c * D.complexAdjoint y = D.complexAdjoint y * c) (h2 : c *ᵥ (permutationTags y - q) = 0) :
    LaurentPoly y I (c *ᵥ (permutationTags x - q + I • η)) := by
  have n1 := t.2 ▸ proj_mulVec_eigen_I t.1 (permutationTags y - D.e2 η *ᵥ permutationTags x)
  rw [show permutationTags x - q + I • η = permutationTags y - q - (permutationTags y - D.e2 η *ᵥ permutationTags x) by rw [exp_mulVec_self h]; abel, mulVec_sub c (permutationTags y - q), h2,
    zero_sub]
  refine LaurentPoly.neg2 ?_
  rw [LaurentPoly, mulVec_mulVec, ← h1, ← mulVec_mulVec, n1, mulVec_smul]

theorem linear_coeff_zero_of_deriv_zero {n : ℕ} {f : ℂ → Vec2 n ℂ} (a b c d : Vec2 n ℂ) (h : ∀ e, f e = a + e • b + e ^ 2 • c + e ^ 3 • d)
    (h' : ∀ i, deriv (fun e => f e i) 0 = 0) : b = 0 := funext fun i => by
  have : HasDerivAt (fun e : ℂ => a i + e * b i + e ^ 2 * c i + e ^ 3 * d i) _ 0 :=
    ((((hasDerivAt_id' 0).mul_const _).const_add _).fun_add ((hasDerivAt_pow 2 0).mul_const _)).fun_add
      ((hasDerivAt_pow 3 0).mul_const _)
  simpa using this.deriv.symm.trans (Eq.trans (by simp only [h]; rfl) (h' i))

theorem shiftDerivation (hx : x ∈ D.X) (h : LaurentPoly x (-I) η) (a : N.isAutomorphismMatrix D (D.e2 η)) (t : D.IsAdjointDomainShift η x y) (h1 : c * D.complexAdjoint y = D.complexAdjoint y * c)
    (h2 : c *ᵥ (permutationTags y - q) = 0) (hΔ : LaurentPoly x (-I) Δ) (h3 : ∀ i, deriv (fun e : ℂ => projectedShift3 x c q (η + e • Δ) i) 0 = 0) :
    c *ᵥ (D.pm y *ᵥ Δ) = 0 := by
  obtain ⟨f1, f2⟩ := laurent_transfer_of_shift hx h a t
  have m1 := (hΔ.monoElt (f1 _ (top h t h1 h2))).pm (by ring)
  have e : ∀ e : ℂ, projectedShift3 x c q (η + e • Δ) = D.pm x *ᵥ (D.e2 ((-e) • Δ) *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (permutationTags x - q + I • η)) +
      (e * I) • D.e2 (-η) *ᵥ (c *ᵥ Δ))) := fun e => by
    rw [projectedShift3, neg_add_rev, ← neg_smul, exp_add_of_eigen hx (hΔ.smul _) h.neg2, ← mulVec_mulVec, smul_add, ← add_assoc, smul_smul,
      mulVec_add c, mulVec_add (D.e2 (-η)), mulVec_smul, mulVec_smul, mul_comm I]
  replace f2 := f2 (c *ᵥ Δ)
  generalize D.e2 (-η) *ᵥ (c *ᵥ (permutationTags x - q + I • η)) = m, D.e2 (-η) *ᵥ (c *ᵥ Δ) = k at m1 e f2
  have := linear_coeff_zero_of_deriv_zero (D.pm x *ᵥ m) (I • D.pm x *ᵥ k) ((2 : ℂ)⁻¹ • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ m)) -
    I • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ k)) ((2⁻¹ * I) • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ k))) (fun s => (e s).trans (by
      simp only [exp_mulVec_expand, ad_smul, smul_mulVec, mulVec_add, mulVec_smul, m1]
      module)) h3
  rw [mulVec_mulVec, show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec]
  exact f2 ((smul_eq_zero.1 this).resolve_left I_ne_zero)

section
variable {σ : Type} {n : ℕ} {f g : (σ → ℂ) → Vec2 n ℂ}
def HasPolynomialCoordinates (f : (σ → ℂ) → Vec2 n ℂ) : Prop := ∀ j, ∃ P, ∀ z, eval z P = f z j
theorem HasPolynomialCoordinates.const (a : Vec2 n ℂ) : HasPolynomialCoordinates fun _ : σ → ℂ => a := fun j => ⟨C (a j), fun _ => MvPolynomial.eval_C _⟩
theorem HasPolynomialCoordinates.polynomialCoords_comp (e : Fin n → σ) : HasPolynomialCoordinates fun z => z ∘ e := fun j => ⟨X (e j), fun _ => MvPolynomial.eval_X _⟩
theorem HasPolynomialCoordinates.add (h : HasPolynomialCoordinates f) (h' : HasPolynomialCoordinates g) : HasPolynomialCoordinates fun z => f z + g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P + Q, fun z => by rw [map_add, a, b]; rfl⟩
theorem HasPolynomialCoordinates.sub2 (h : HasPolynomialCoordinates f) (h' : HasPolynomialCoordinates g) : HasPolynomialCoordinates fun z => f z - g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P - Q, fun z => by rw [map_sub, a, b]; rfl⟩
theorem HasPolynomialCoordinates.smul (h : HasPolynomialCoordinates f) (c : ℂ) : HasPolynomialCoordinates fun z => c • f z := fun j =>
  (h j).elim fun P a => ⟨C c * P, fun z => by rw [map_mul, a, MvPolynomial.eval_C]; rfl⟩
theorem HasPolynomialCoordinates.mul {M : (σ → ℂ) → SquareMatrix n ℂ} (h : ∀ i, HasPolynomialCoordinates fun z => M z i) (h' : HasPolynomialCoordinates f) : HasPolynomialCoordinates fun z => M z *ᵥ f z := fun i => by
  choose P a using h i
  choose Q b using h'
  exact ⟨∑ j, P j * Q j, fun z => by simp only [map_sum, map_mul, a, b]; rfl⟩
theorem HasPolynomialCoordinates.ad (L : LieLattice2 n) (h : HasPolynomialCoordinates f) (i : Fin n) : HasPolynomialCoordinates fun z => ad L ℂ (f z) i := fun j => by
  choose Q b using h
  exact ⟨∑ k, Q k * C (L.c k i j : ℂ), fun z => by simp [PureShimura2.ad, b, Matrix.sum_apply]⟩
end

theorem perturbation_polynomial_coords {σ : Type} {M : (σ → ℂ) → SquareMatrix D.n ℂ} {f : (σ → ℂ) → Vec2 D.n ℂ} (x : Vec2 D.n ℝ) (q : Vec2 D.n ℂ)
    (h : ∀ i, HasPolynomialCoordinates fun z => M z i) (h' : HasPolynomialCoordinates f) : HasPolynomialCoordinates fun z => projectedShift3 x (M z) q (f z) := by
  have a := HasPolynomialCoordinates.mul h ((HasPolynomialCoordinates.const (permutationTags x - q)).add (h'.smul I))
  have b := ((HasPolynomialCoordinates.const 0).sub2 h').ad D.L
  simp only [zero_sub] at b
  simp only [projectedShift3, exp_mulVec_expand]
  exact HasPolynomialCoordinates.mul (fun _ => .const _) ((a.add (HasPolynomialCoordinates.mul b a)).add ((HasPolynomialCoordinates.mul b (HasPolynomialCoordinates.mul b a)).smul _))

theorem chart2 (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    LaurentPoly x (-I) (D.co x y) ∧ N.isAutomorphismMatrix D (D.e2 (D.co x y)) ∧ D.IsAdjointDomainShift (D.co x y) x y :=
  have h := ((ch D).1 x hx).2 y hy
  ⟨h.1 ▸ pm_mulVec_eigen_neg_I hx _, (idealUnit D).1 _ (((idealUnit D).2.2 x hx).2.1 _ h.1), h.2.1⟩

theorem zilber_pink_main (ta : Siegel2.TranscendenceBoundFromTangentKernel) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) : F.HeightSizeComparisons := by
  intro D U U' N v y w hy hw rk hRankCondition hv2 hU hU' h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hZeroMemBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨⟨N', d⟩, a1, -, -, -, -, -, -, a2⟩ := overflow_le_bucket_capacity D U' _ hU'
  obtain ⟨v', hv'⟩ := (a1 N').1 d
  have c := fun t ht => chart2 ch idealUnit x0 (hy.2.1 t ht)
  have c1 := fun t ht => lift_commutes_adjoint (N := N') idealUnit (hy.2.1 t ht) ((a2 N' v' hv' _ (hy.2.1 t ht)).2
    ((energyBounds D U' _ hU').1 _ (h t ht).1).1)
  have c2 : ∀ t ∈ Metric.ball (0 : ℂ) 1, liftToGenericFiber N' (v'.map Int.cast) *ᵥ (permutationTags (y t) - permutationTags (y 0)) = 0 := fun t ht =>
    (congrArg _ (funext fun i => (ofReal_sub _ _).symm)).trans (lift_mulVec_tags_eq_zero hv' hU' (h t ht).1.2)
  have hInrProperty := HasPolynomialCoordinates.polynomialCoords_comp (σ := Fin D.n × Fin D.n ⊕ Fin D.n) .inr
  choose hEPos5 e0 using (HasPolynomialCoordinates.mul (fun i => .const (D.pm D.y₀ i)) hInrProperty).sub2 hInrProperty
  choose hKPow e1 using perturbation_polynomial_coords (M := fun z => liftToGenericFiber N (of fun i j => z (Sum.inl (i, j)))) D.y₀ 0
    (fun i => (HasPolynomialCoordinates.const _).sub2 (HasPolynomialCoordinates.polynomialCoords_comp fun j => Sum.inl (i, j))) hInrProperty
  choose E2 e2 using perturbation_polynomial_coords (M := fun _ => liftToGenericFiber N' (v'.map Int.cast)) D.y₀ (permutationTags (y 0)) (fun _ => .const _) hInrProperty
  obtain ⟨W, hFinrankWEq, hWSpec⟩ : ∃ W : Submodule ℂ (Vec2 D.n ℂ), Module.finrank ℂ W = Module.finrank ℂ ↥(D.slice U' (y 0) ⊓
      D.slice U (y 0)) ∧ ∀ Δ, D.pm D.y₀ *ᵥ Δ = Δ → D.pm (y 0) *ᵥ Δ ∈ D.slice U' (y 0) ⊓ D.slice U (y 0) → Δ ∈ W := by
    have i := invertibleOfIsUnitDet _ (((ch D).1 _ x0).2 _ hU.1).2.2.1.isUnit
    refine ⟨_, (toLinearEquiv' _ i).symm.finrank_map_eq _, fun Δ a b => ⟨_, b, (toLinearEquiv' _ i).symm_apply_eq.2 ?_⟩⟩
    change _ = (_ + _) *ᵥ Δ
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, sub_mulVec 1 (D.pm D.y₀), one_mulVec, a, sub_self, mulVec_zero,
      add_zero]
  rw [← hFinrankWEq]
  refine ta _ _ _ 1 (partitionEntropy w) _ (Sum.elim hEPos5 (Sum.elim hKPow E2)) W hw hy.1 rk ?_ fun Δ k => ?_
  · rintro (i | i | i) t ht
    · exact (e0 i _).trans (congrFun (sub_eq_zero.2 (((ch D).1 _ x0).2 _ (hy.2.1 t ht)).1) i)
    · obtain ⟨k1_2, k2, hLower8⟩ := c t ht
      have hMulVecAtBase := congrArg (· *ᵥ permutationTags D.y₀) (((((idealUnit D).2.2 _ x0).2.2.2 _ _ k2 hLower8).2.2 (w t)).1 (h t ht).2).1
      have hPmBase := (eigen_zero_self D.y₀).pm (by ring)
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, hPmBase, sub_zero, zero_mulVec,
        inv_eq_left_inv (e2_neg_mul_self x0 k1_2).1] at hMulVecAtBase
      refine (e1 i _).trans (congrFun (show projectedShift3 D.y₀ (liftToGenericFiber N (w t)) 0 (D.co D.y₀ (y t)) = 0 from ?_) i)
      rw [projectedShift3, sub_zero, ← exp_mulVec_self k1_2, liftToGenericFiber, sub_mulVec, mulVec_sub, mulVec_sub, hMulVecAtBase, sub_zero, smul_mulVec, one_mulVec,
        mulVec_smul, mulVec_mulVec (permutationTags D.y₀), (e2_neg_mul_self x0 k1_2).1, one_mulVec, mulVec_smul, hPmBase, smul_zero]
    · obtain ⟨k1_2, k2, hLower8⟩ := c t ht
      exact (e2 i _).trans (congrFun (((laurent_transfer_of_shift x0 k1_2 k2 hLower8).1 _ (top k1_2 hLower8 (c1 t ht) (c2 t ht))).pm rfl) i)
  obtain ⟨k1_2, k2, hLower8⟩ := c 0 hZeroMemBall
  have d0 := sub_eq_zero.1 (linear_coeff_zero_of_deriv_zero (f := fun e => D.pm D.y₀ *ᵥ (D.co D.y₀ (y 0) + e • Δ) - (D.co D.y₀ (y 0) + e • Δ))
    (D.pm D.y₀ *ᵥ D.co D.y₀ (y 0) - D.co D.y₀ (y 0)) (D.pm D.y₀ *ᵥ Δ - Δ) 0 0
    (fun e => by rw [mulVec_add, mulVec_smul]; module) fun i => by
      have := k (.inl i)
      simp only [Sum.elim_inl, e0] at this
      exact this)
  have d1 : LaurentPoly D.y₀ (-I) Δ := d0 ▸ pm_mulVec_eigen_neg_I x0 Δ
  refine hWSpec Δ d0 ⟨⟨mem_degreeBlock_of_kernel hv' (shiftDerivation x0 k1_2 k2 hLower8 (c1 0 hZeroMemBall) (c2 0 hZeroMemBall) d1 fun i => ?_), _, rfl⟩, mem_degreeBlock_of_kernel hv2 (shiftDerivation (q := 0) x0 k1_2 k2 hLower8
    (lift_commutes_adjoint idealUnit hU.1 (hRankCondition ▸ (h 0 hZeroMemBall).2)) (by rw [sub_zero]; exact lift_mulVec_tags_eq_zero hv2 (torsionCompat_of_admissible hU) hU.2.2) d1 fun i => ?_), _, rfl⟩
  · have := k (.inr (.inr i))
    simp only [Sum.elim_inr, e2] at this
    exact this
  · have := k (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, e1] at this
    rw [← hRankCondition]
    exact this

end PureShimura2.negStep
