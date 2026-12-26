/- Reading edition
Relates coordinate ratios of theta values under Galois translates, defines the quadratic
exponent factor from a symmetric matrix, and bounds the number of conjugate theta ratio
tuples over number fields.
-/

import P.MixedShimura.P.ParabolicNormalizerHulls
import P.MixedShimura.G.GaloisOrbitDegreesAndDyadicSelection

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField
variable {g r : ℕ}

lemma ratios_eq_of_proportional {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : coordinateRatio y = coordinateRatio x := by
  obtain ⟨s, s0, rfl⟩ := h
  ext k; simp [coordinateRatio, mul_div_mul_left _ _ s0]
lemma proportional_of_coordinate_ratios_eq {κ : Type} {x y : κ → ℂ} (hx : x ≠ 0) (h : coordinateRatio y = coordinateRatio x) : NonzeroScalarProportional x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  have hj : x j ≠ 0 := hj
  have yj : y j ≠ 0 := fun c => by simpa [coordinateRatio, c, hj] using congrFun h (j, j)
  refine ⟨y j / x j, div_ne_zero yj hj, funext fun i => ?_⟩
  have : y i / y j = x i / x j := congrFun h (i, j)
  rw [div_eq_iff yj] at this
  rw [Pi.smul_apply, smul_eq_mul, this]; ring
lemma ratios_eq_of_galois_translate {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.GaloisRelated X θ σ p p') :
    coordinateRatio (θ p') = fun i => σ (coordinateRatio (θ p) i) := by
  rw [ratios_eq_of_proportional h.2.2]; ext i; simp [coordinateRatio]
lemma gradedTranslate_theta_of_co {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)}
    (h : F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T') : F.GaloisRelated (siegelBlockMatrices g r) D.θ σ T T' := by
  obtain ⟨h1, h2, s, s0, e⟩ := h
  obtain ⟨j, -⟩ := Function.ne_iff.1 (D.discriminant_ne_zero_of_adjoint h1)
  refine ⟨h1, h2, s ^ (D.α j).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  rw [(D.hom j i).1]
  simp only [AsympMonotone.θ, monomialMap, e, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, Finsupp.degree_apply]
lemma ex_eq_thetaRoot_pow_four {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) = Special2.seq2 M ^ (4 : ℤ) := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [Special2.seq2, ← Siegel2.ValuationGaloisDescent.ex_intCast]; congr 1; push_cast; field_simp; norm_num

def indexedQuadraticForm2 (S : CoordinateFamily r) (o : UpperIndex r) : ℂ := (fun j => (pairIndicator o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (pairIndicator o j : ℂ)
lemma quadraticFactor_some_eq (S : ReducedFourVertexData r ℚ) (m : weights5 r) : indexedQuadraticForm2 (S.map (Rat.cast : ℚ → ℂ)) (some m) = pairIndicatorQuadraticValue S m := by
  simp only [indexedQuadraticForm2, pairIndicatorQuadraticValue, pairIndicator, Option.elim, dotProduct, mulVec, map_apply]; push_cast; rfl
lemma quadraticFactor_add (S S' : CoordinateFamily r) (o : UpperIndex r) : indexedQuadraticForm2 (S + S') o = indexedQuadraticForm2 S o + indexedQuadraticForm2 S' o := by simp [indexedQuadraticForm2, add_mulVec]
lemma indexed_quadratic_form_smul (c : ℂ) (S : CoordinateFamily r) (o : UpperIndex r) : indexedQuadraticForm2 (c • S) o = c * indexedQuadraticForm2 S o := by simp [indexedQuadraticForm2, smul_mulVec]
lemma indexed_quadratic_form_none (S : CoordinateFamily r) : indexedQuadraticForm2 S none = 0 := by simp [indexedQuadraticForm2, pairIndicator, dotProduct]
lemma co_add_grid_corner (l : auxiliaryForms) (b1 : hBOne) (M : ℕ) {𝔲 : Sub r} (hu : depth4 𝔲) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r}
    (hS : S ∈ baseChangeSubmodule ℂ 𝔲) (k : PreservesUpper g r M) : MixedShimura2.co M (T + idempotent_combination_mul g S) k = MixedShimura2.co M T k * ex (indexedQuadraticForm2 S k.1 / 2) := by
  have hSSymm : S.IsSymm := by
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (hu A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.hSymmetricInput g r).1 T hT
  obtain ⟨m, e1, e2, hMRelation, -⟩ := (l.hSymmetricInput g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ (s.add hSSymm)
  rw [e S, (((b1 g r).1 _ m).2.2.2 M k).1, (((b1 g r).1 _ hT).2.2.2 M k).1, e1, e2, hMRelation, mul_assoc, ← Siegel2.ValuationGaloisDescent.ex_add]
  congr 2
  rw [← add_div]; exact congrArg (· / 2) (quadraticFactor_add _ _ _)
lemma eq_zero_of_symmetric_quadratic_values_zero {S : ReducedFourVertexData r ℚ} (h : S.IsSymm) (z : ∀ m, pairIndicatorQuadraticValue S m = 0) : S = 0 := by
  have d : ∀ i, S i i = 0 := fun i => by
    have := z ⟨(i, i), le_rfl⟩
    simpa [pairIndicatorQuadraticValue, dotProduct, mulVec] using this
  have o : ∀ i j, i < j → S i j = 0 := fun i j hILtJ => by
    have := z ⟨(i, j), hILtJ.le⟩
    have e : (fun k => if k = i ∨ k = j then (1 : ℚ) else 0) = Pi.single i 1 + Pi.single j 1 := by
      ext k
      by_cases a : k = i
      · subst a; simp [Pi.single_apply, hILtJ.ne]
      · by_cases b : k = j
        · subst b; simp [Pi.single_apply, a]
        · simp [Pi.single_apply, a, b]
    simp only [pairIndicatorQuadraticValue, e, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, col_apply, d,
      Pi.add_apply, h.apply i j] at this
    linarith
  ext i j
  rcases lt_trichotomy i j with c | rfl | c
  exacts [o i j c, d i, (h.apply j i).trans (o j i c)]
lemma exists_bijective_quadratic_eval {𝔲 : Sub r} (hu : depth4 𝔲) : ∃ s : Finset (weights5 r), Function.Bijective fun (S : 𝔲) (m : s) => pairIndicatorQuadraticValue S.1 m.1 := by
  classical
  let f : weights5 r → Module.Dual ℚ 𝔲 := fun m =>
    { toFun := fun S => pairIndicatorQuadraticValue S.1 m
      map_add' := fun a b => by simp [pairIndicatorQuadraticValue, add_mulVec]
      map_smul' := fun c a => by simp [pairIndicatorQuadraticValue, smul_mulVec] }
  obtain ⟨κ, a, hFamilyCond, sp, li⟩ := exists_linearIndependent' ℚ f
  have : Fintype κ := Fintype.ofInjective a hFamilyCond
  let s := Finset.univ.image a
  let Φ : 𝔲 →ₗ[ℚ] s → ℚ := LinearMap.pi fun m => f m.1
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun S h => Subtype.ext (eq_zero_of_symmetric_quadratic_values_zero (hu _ S.2) fun m => by
    have : Submodule.span ℚ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℚ 𝔲 S) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact congrFun h ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [sp] at this
    exact this (Submodule.subset_span (Set.mem_range_self m)))
  refine ⟨s, inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_)).1 inj⟩
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_image_of_injective _ hFamilyCond, ← Subspace.dual_finrank_eq]
  exact li.fintype_card_le_finrank

theorem exists_bounded_conjugate_count (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c 𝒯)
    {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) : ∃ n : ℕ, ∀ p ∈ siegelBlockMatrices g r, ∃ T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p, IsPlaneNorm M 𝔲 T ∧
      ∀ (k : ComplexSubfield) [NumberField k], Special2.seq2 M ∈ k → (∀ i, coordinateRatio (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (coordinateRatio (MixedShimura2.co M T) i)) ∧ (HasBoundedDuplicationModel k (coordinateRatio (MixedShimura2.co M T))).ncard ≤ n := by
  classical
  have hu : depth4 𝔲 := D.symm
  have hFamilyResult := b.hMLeB2 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := exists_bijective_quadratic_eval hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ baseChangeSubmodule ℂ 𝔲, ∀ m', indexedQuadraticForm2 S (some m') = ∑ m : s, indexedQuadraticForm2 S (some m.1) * pairIndicatorQuadraticValue (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', pairIndicatorQuadraticValue (∑ m : s, pairIndicatorQuadraticValue A m.1 • e m).1 m' = ∑ m : s, pairIndicatorQuadraticValue A m.1 * pairIndicatorQuadraticValue (e m).1 m' := fun m' => by
        simp [pairIndicatorQuadraticValue, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, pairIndicatorQuadraticValue A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, pairIndicatorQuadraticValue (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [quadraticFactor_some_eq]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [indexedQuadraticForm2]
    | add x y _ _ a b => simp only [quadraticFactor_add, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [indexed_quadratic_form_smul, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × weights5 r, (pairIndicatorQuadraticValue (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : UpperIndex r => Polynomial.nthRootsFinset q (1 : ℂ)
  refine ⟨Ω.card, fun p hp => ?_⟩
  choose cc hc using (hFamilyResult.off p hp).2
  let t : s → ℂ := fun m => Complex.log (MixedShimura2.co M p (none, cc none) / MixedShimura2.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : CoordinateFamily r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ baseChangeSubmodule ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T = _ := fun T h => (((l.hMatrixInput g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have hTranslateMem : p + idempotent_combination_mul g S ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have hPiINeZero : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : MixedShimura2.co M (p + idempotent_combination_mul g S) (none, cc none) ≠ 0 := by
    rw [co_add_grid_corner l b.hB1 M hu hp hS, indexed_quadratic_form_none, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, MixedShimura2.co M (p + idempotent_combination_mul g S) (some m, cc (some m)) = MixedShimura2.co M (p + idempotent_combination_mul g S) (none, cc none) := fun m hm => by
    have : indexedQuadraticForm2 S (some m) = t ⟨m, hm⟩ := by
      have : indexedQuadraticForm2 S (some m) = ∑ a : s, t a * indexedQuadraticForm2 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, indexedQuadraticForm2, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, quadraticFactor_some_eq, show ∀ a : s, pairIndicatorQuadraticValue (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [co_add_grid_corner l b.hB1 M hu hp hS, co_add_grid_corner l b.hB1 M hu hp hS, indexed_quadratic_form_none, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ hPiINeZero,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, hTranslateMem, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := hTranslateMem.1
  generalize p + idempotent_combination_mul g S = T at n0 n1 hk hT ⊢
  have sub : HasBoundedDuplicationModel k (coordinateRatio (MixedShimura2.co M T)) ⊆ (fun ω : UpperIndex r → ℂ => coordinateRatio fun i : PreservesUpper g r M => MixedShimura2.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, hTTransform⟩ := b.hThetaSum g r M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed σ (hσ _ (by rw [Siegel2.seq2, ex_eq_thetaRoot_pow_four hg.grading_rep.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' hTTransform.2.1).1 (proportional_of_coordinate_ratios_eq (D.discriminant_ne_zero_of_adjoint hT)
      ((ratios_eq_of_galois_translate (gradedTranslate_theta_of_co D hTTransform)).trans (funext fun i => hσ _ (hk i))))
    have e2 := ratios_eq_of_galois_translate hTTransform
    rw [e1, ratios_eq_of_proportional (((hFamilyResult.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (co_add_grid_corner l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (indexedQuadraticForm2 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [indexed_quadratic_form_none, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (indexedQuadraticForm2 S' (some m.1) * pairIndicatorQuadraticValue (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [coordinateRatio, n1 _ m.2, indexed_quadratic_form_none, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (pairIndicatorQuadraticValue (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × weights5 r => (pairIndicatorQuadraticValue (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : indexedQuadraticForm2 S' (some m.1) = 2 * n := mul_left_cancel₀ hPiINeZero (by linear_combination hn)
      have d : ((pairIndicatorQuadraticValue (e m).1 m' : ℚ) : ℂ) * (pairIndicatorQuadraticValue (e m).1 m').den = (pairIndicatorQuadraticValue (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (pairIndicatorQuadraticValue (e m).1 m')
      exact ⟨n * w * (pairIndicatorQuadraticValue (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * indexedQuadraticForm2 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (coordinateRatio (MixedShimura2.co M T) i) := (G.f.hFieldTower k.toSubfield (Siegel2.ValuationGaloisDescent.countable_of_algebraic2 _ fun a h => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
end MixedShimura2.Special2
