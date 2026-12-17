/- Reading edition
Shows that conjugating a split gadget by a product of truncated exponentials yields a new
gadget, and finds field elements solving Pell-type sign conditions to reflect one weight.
-/

import P.PureShimura.S.SlTwoDomainMovesAndWeightShifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
variable {n r : ℕ} {L : LieLattice2 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : Vec2 n ℝ}

theorem full_frame_of_eigen_generation {e f : Fin r → Vec2 n ℂ} {c : Fin r → ℂ} (t : IsSplitGadget L E A e f c) (cm : IsSpecialPoint E) (isActiveSlot : eligible A ∧ 0 < r) (F : GaloisCompatibility L E e f) {J : Vec2 n ℝ} {μ : IsIntegralAutomorph → Fin r → ℤ}
    (h : ∀ σ i, B L (permutationTags J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ generatedLieSubmodule L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : RationalSlTwoFrame L J E A ⊤, P.IsGaloisCompatible2 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have hMemTop : ∀ x, x ∈ degreeBlock (⊤ : RationalSubspace n) := fun x => mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, isActiveSlot, fun i => ⟨t.e0 i, fun k => ⟨t.hMemSmul i k, t.hMem54 i k⟩, t.isFormula_set_eq i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.hEq6 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => hMemTop _, fun _ _ => hMemTop _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => galoisMap_mem_of_generators w.1 (fun i => ⟨w.2 σ i, by
      rw [t.IsBoundedIntegral]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W hWidthBound hDistLe σ i j => (F σ).elim
    (fun p => standard_le hWidthBound hDistLe (bracket_mem_generated (t.galoisMap_mem_generated cm p (e_mem_generated i)) (e_mem_generated j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : Place2 E σ (.refl ℂ)
  · rcases Place2.eq_zero_of_zsmul_eq_zero cm p.symm with k | k
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).congr k]; exact t.logHeight2 i j
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).conj k, show S powAct (S (.refl ℂ) (B L (e i) (f i))) = _ from t.shift2 i, map_neg, LinearMap.neg_apply, t.logHeight2, neg_zero]
  · exact t.stabilizer_proj_eq_of_cond_indep F p (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)) (bracket_mem_generated (e_mem_generated j) (f_mem_generated j))
theorem exp_ad_conjugated_gadget {e f : Fin r → Vec2 n ℂ} {c : Fin r → ℂ} (t : IsSplitGadget L E A e f c) (cm : IsSpecialPoint E) {i : Fin r} (Ne : eventuallyDivisible L (e i))
    (Nf : eventuallyDivisible L (f i)) {x l : ℂ} (x1 : x ∈ E) (scaled_C_zero_add_beta_le_C_zero_aux : star x = x) (l1 : l ∈ E) (hLReal : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ) (c' : Fin r → ℂ), (∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v)) ∧
      IsSplitGadget L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ generatedLieSubmodule L e f, g v ∈ generatedLieSubmodule L e f) ∧ generatedLieSubmodule L e f ≤ generatedLieSubmodule L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : IsIntegralAutomorph) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.basisThreePointLimit, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have hBracket5 : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, exp_ad_bracket (Ne.smul _), exp_ad_bracket (Nf.smul _)]
  have hPreserve : ∀ v, Support2 E v → Support2 E (g v) := fun v a =>
    by rw [hg]; exact supported_exp_ad ((t.hMem54 i).smul (mul_mem (t.hCompat7 i cm) x1)) (supported_exp_ad ((t.hMemSmul i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, eventuallyDivisible L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := exp_ad_neg_inverse (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S powAct (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (hRatioLe5 rfl hf hl (t.bracket_h_e_self i)).1⟩, hGDivSub rfl hf hl Nf (t.hEq6 i j d) (t.basisThreePointLimit j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), galois_exp_ad, galois_exp_ad, galoisMap_smul, galoisMap_smul, t.isFormula_set_eq, t.isFormula_set_eq, t.sf, sq_sub_mem_ideal, sq_sub_mem_ideal, star_mul', star_mul', scaled_C_zero_add_beta_le_C_zero_aux, hLReal, t.realPeriodCoords, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.coe_coeff_ne_zero i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have hMemSmul := fun a : ℂ => (generatedLieSubmodule L e f).smul_mem a (e_mem_generated i)
  have hMem54 := fun a : ℂ => (generatedLieSubmodule L e f).smul_mem a (f_mem_generated i)
  refine ⟨g, c', hg, ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => hPreserve _ (t.hMemSmul j),
    fun j => hPreserve _ (t.hMem54 j), hc, fun a b => ?_, fun a b d => ?_⟩, hBracket5, fun v a => Set.mem_of_eq_of_mem (hg v) (bracket_mem generated_isSubalgebra (hMem54 _) (bracket_mem generated_isSubalgebra (hMemSmul _) a)),
    fun v a => ?_, (hg _).trans (hRatioLe5 rfl hf hl (t.bracket_h_e_self i)).2, fun σ z v a hTraceBound hTopGram hRatioBound => ?_⟩
  · simp only [Function.comp, ← hBracket5, t.he, map_smul]
  · simp only [Function.comp, ← hBracket5, t.hEq6 a b d, map_zero]
  · have : g _ ∈ generatedLieSubmodule L (g ∘ e) (g ∘ f) := standard_le (comap_hom_subalgebra hBracket5 generated_isSubalgebra) (fun j => ⟨e_mem_generated j, f_mem_generated j⟩)
      (bracket_mem generated_isSubalgebra (neg_mem (hMemSmul (x * l))) (bracket_mem generated_isSubalgebra (neg_mem (hMem54 (c i * x))) a))
    rwa [hg, exp_ad_neg_inverse (Ne.smul _), exp_ad_neg_inverse (Nf.smul _)] at this
  · rw [hg, galois_exp_ad, galois_exp_ad, bracket_exp_ad_of_commute (by rw [galoisMap_smul, map_smul, hTopGram, smul_zero]), bracket_exp_ad_of_commute (by rw [galoisMap_smul, map_smul, hTraceBound, smul_zero]), hRatioBound,
      map_smul (X L _), map_smul (X L _)]
open Classical in
theorem exists_pell_scalar_with_signs (cm : IsSpecialPoint E) (σ : IsIntegralAutomorph) {c x : ℂ} (hCompat7 : c ∈ E) (cr : star c = c) (x1 : x ∈ E) (scaled_C_zero_add_beta_le_C_zero_aux : star x = x) (hOneLt5 : 1 < (σ c).re * (σ x).re ^ 2)
    (hSmallConjugates : ∀ ρ, ¬ Place2 E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1) (T : Finset IsIntegralAutomorph) : ∃ l ∈ E, star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if Place2 E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  have rc := fun σ => re_cast_galois_of_star_fixed cm σ hCompat7 cr
  have hXBound20 := fun σ => re_cast_galois_of_star_fixed cm σ x1 scaled_C_zero_add_beta_le_C_zero_aux
  obtain ⟨l, l1, hLReal, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem hCompat7 (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, scaled_C_zero_add_beta_le_C_zero_aux, cr], inv_mul_cancel₀ fun z =>
      hOneLt5.ne (ofReal_injective (by push_cast; rw [rc, hXBound20, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨l, l1, hLReal, hl, fun ρ _ ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, hXBound20, re_cast_galois_of_star_fixed cm ρ l1 hLReal]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ hCompat7 cr, ← p _ x1 scaled_C_zero_add_beta_le_C_zero_aux] at hOneLt5
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (hSmallConjugates ρ p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
theorem exists_reflected_package_real (cm : IsSpecialPoint E) (hIndexJ : J ∈ periodPoints2 L) (P : RationalSlTwoFrame L J E A ⊤) (F : P.IsGaloisCompatible2) (σ₀ : IsIntegralAutomorph) (i : Fin r) {x : ℂ} (x1 : x ∈ E)
    (scaled_C_zero_add_beta_le_C_zero_aux : star x = x) (hOneLt5 : 0 < (σ₀ (P.c i)).re → 1 < (σ₀ (P.c i)).re * (σ₀ x).re ^ 2)
    (hSmallConjugates : ∀ ρ, ¬ Place2 E ρ σ₀ → |(ρ (P.c i)).re * (ρ x).re ^ 2| < 1) {Q Q' : Vec2 n ℂ → Prop} (q0 : ∀ j, Q (P.e j) ∧ Q (P.f j))
    (hPreserves2 : ∀ v, Q v → Q' v ∧ Q' (X L ((P.c i * x) • P.f i) (X L ((x * (1 - P.c i * x ^ 2)⁻¹) • P.e i) v))) :
    ∃ J' ∈ hermitianDomain2 L J, ∃ P' : RationalSlTwoFrame L J' E A ⊤, P'.IsGaloisCompatible2 ∧ (∀ j, Q' (P'.e j) ∧ Q' (P'.f j)) ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ Place2 E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn hIndexJ, P, F, fun j => ⟨(hPreserves2 _ (q0 j).1).1, (hPreserves2 _ (q0 j).2).1⟩, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, hThetaProp, -, hSelfAdj, hBoundOne, T, T1, hSizeBounds⟩ := sum_product_of_injective_placement cm
  have t := degree_blockSum_ge P
  replace F : GaloisCompatibility L E P.e P.f := F
  have rc := fun σ => re_cast_galois_of_star_fixed cm σ (t.hCompat7 i cm) (t.realPeriodCoords i)
  obtain ⟨m1, c1, -⟩ := hEstimate21 cm P σ₀ i hIndexJ (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := eventuallyDivisible_of_sq_eq_one cm P σ₀ i hIndexJ m1
  obtain ⟨l, l1, hLReal, hl, xl⟩ := exists_pell_scalar_with_signs cm σ₀ (t.hCompat7 i cm) (t.realPeriodCoords i) x1 scaled_C_zero_add_beta_le_C_zero_aux (hOneLt5 c1) hSmallConjugates T
  rw [← eq_inv_of_mul_eq_one_left hl] at hPreserves2
  have hXBound20 := fun σ => re_cast_galois_of_star_fixed cm σ x1 scaled_C_zero_add_beta_le_C_zero_aux
  have hSigmaBound := fun σ => re_cast_galois_of_star_fixed cm σ l1 hLReal
  obtain ⟨g, c', hg, t', hBracket5, gamma, gBound, normalizedCubic, mappedLift⟩ := exp_ad_conjugated_gadget t cm Ne Nf x1 scaled_C_zero_add_beta_le_C_zero_aux l1 hLReal hl
  obtain ⟨ε, hε⟩ : ∃ ε : IsIntegralAutomorph → ℝ, ∀ σ, ε σ = if Place2 E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : IsIntegralAutomorph → Vec2 n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := bracket_mem_generated (L := L) (e_mem_generated (e := P.e) (f := P.f) i) (f_mem_generated i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ generatedLieSubmodule L P.e P.f, B L (permutationTags J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (permutationTags J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ Place2 E ρ σ := fun p => d (hSizeBounds ρ (s k) σ m (p θ hThetaProp hSelfAdj) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.stabilizer_proj_eq_of_cond_indep F p hW w, t.stabilizer_proj_eq_of_cond_indep F p (gamma _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ hermitianDomain2 L J, permutationTags y = permutationTags J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn hIndexJ, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, theta_mem_projective_cone, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, theta_mem_projective_cone, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (hEstimate21 cm P σ i (connectedComponentIn_subset _ _ theta_mem_projective_cone) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', hermitianDomain_trans theta_mem_projective_cone a, b.trans ?_⟩
      push_cast
      simp only [normalizedCubic, map_sub, galoisMap_smul, map_mul, map_one, map_ofNat, rc, hXBound20, hSigmaBound]
      module
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (permutationTags y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if Place2 E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := mappedLift σ (permutationTags J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [hBracket5, galoisMap_bracket, map_smul, galoisMap_smul, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (gamma _ (e_mem_generated j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hEraseSumLe, hMapLe2, third_joint_of_generation_and_bounds, hDf2 P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ Place2 E σ (.refl ℂ) → ∀ u ∈ generatedLieSubmodule L P.e P.f, ∀ v ∈ generatedLieSubmodule L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.stabilizer_proj_eq_of_cond_indep F p (gamma u a) (gamma v b) :)
  have k := full_frame_of_eigen_generation t' cm P.isActiveSlot (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (e_mem_generated a) _ (e_mem_generated b),
    F' σ p _ (e_mem_generated a) _ (f_mem_generated b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if Place2 E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (gBound (e_mem_generated j))) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
  · obtain ⟨P', a, b, e1, e2⟩ := k
    exact ⟨y, theta_mem_projective_cone, P', a, fun j => by rw [e1, e2, Function.comp, Function.comp, hg, hg]; exact ⟨(hPreserves2 _ (q0 j).1).2, (hPreserves2 _ (q0 j).2).2⟩, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := hBoundOne _ _ p
  have q : Place2 E ρ σ₀ ↔ Place2 E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.eq_zero_of_zsmul_eq_zero cm with k | k
  · rw [(t'.hMemSmul j).congr k, weights_eq_of_agree P k]; exact hd σ m j
  · rw [(t'.hMemSmul j).conj k, weights_neg_of_conj P k]
    refine (conj_eigenvector_neg_weight (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring
end PureShimura2.LT.A
