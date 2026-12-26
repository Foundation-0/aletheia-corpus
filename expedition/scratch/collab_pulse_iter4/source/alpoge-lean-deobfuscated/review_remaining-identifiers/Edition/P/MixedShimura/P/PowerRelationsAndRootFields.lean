/- Reading edition
Proves size bounds for joins with the unipotent block, bounded multiplicative power
relations from integer linear systems, exponent vector existence, root field degree
bounds, and subadditivity of grading heights over products.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.MixedShimura.E.ExplicitReductionBoundsAssembly
import P.MixedShimura.I.InertConjugatePlaceBounds
import P.MixedShimura.T.TorsionExclusionViaSymmetricTranslates
import P.MixedShimura.D.DenominatorsAndAlternatingFormIdentities
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem sizeAtMost_sup_of_bound (l : auxiliaryForms) {𝔲 : Sub r} {c : ℕ} (s : SizeAtMost2 (modular_uniform_below_budget g 𝔲) c) : ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → SizeAtMost2 𝔩 N → SizeAtMost2 (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : SubFamily (g + r), FixesLowVectors γ → ∀ A ∈ modular_uniform_below_budget g 𝔲, intToRat γ.1 * A * intToRat γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.hML2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.hOptimalInput g r).1 ℚ).1 _).1 ((l.hOptimalInput g r).2.2.1 γ hγ).1
    have := (((l.hOptimalInput g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [IsInfinitesimallySymplectic])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← rat_matrix_mul, mul_inv_cancel, show intToRat (1 : SubFamily (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [scaledBoxBudget]
  obtain ⟨γ₀, h0, hc⟩ := s
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have hLieProp := le_normalizer_of_parabolic l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (modular_uniform_below_budget g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((modular_uniform_below_budget g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (hLieProp hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (hLieProp hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : modular_uniform_below_budget g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := modular_uniform_below_budget g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end MixedShimura2.Special2
end
namespace ZilberPink3.L
open Matrix Complex Siegel2 MixedShimura2 MixedShimura2.PointedDifferentialAlgebra
open MixedShimura2.Special2 (ComplexSubfield ht coordinateRatio specializationData4 IsPlaneNorm GlobalSections2 beta2 pairIndicatorQuadraticValue weights5)
variable {g r : ℕ}

theorem exists_bounded_power_relation2 {κ : Type} [Fintype κ] [DecidableEq κ] {n N B q₀ e : ℕ} (exists_uniform_linear_system_bound : ∀ (ι : Type) (A : ι → Fin n → ℤ) (b : ι → ℤ),
    (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) → (∃ x : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : Fin n → ℤ),
      0 < q ∧ q ≤ B ∧ (∀ k, |z k| ≤ B) ∧ ∀ i, ∑ k, A i k * z k = q * b i) (hNPos4 : 1 ≤ N) {a : Fin n → κ → ℕ}
    (ha : ∀ i k, a i k ≤ N) {u : κ → ℂ} {k : κ} (u0 : u k ≠ 0) {denom10 : ℂ} (t0 : denom10 ≠ 0) (q0 : 0 < q₀) {γ : κ → ℕ}
    (hγ : ∀ k', u k' = 0 → γ k' = 0) {j j' : Fin e → Fin n} (hj : ∀ k', u k' ≠ 1 →
      ∑ l, a (j l) k' = (if k' = k then q₀ else 0) + γ k' ∧ ∑ l, a (j' l) k' = γ k') :
    ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧ q ≤ B ∧ (∀ i, (z i).natAbs ≤ B) ∧
      u k ^ (q : ℤ) = ∏ i, ((∏ k', u k' ^ a i k') / denom10) ^ z i := by
  classical
  have hQNe : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have hOneLeN8 : (1 : ℤ) ≤ N := by exact_mod_cast hNPos4
  have ne : ∀ j : Fin e → Fin n, (∀ k', u k' = 0 → ∑ l, a (j l) k' = 0) → ∀ l, ∏ k', u k' ^ a (j l) k' ≠ 0 := fun j h l =>
    Finset.prod_ne_zero_iff.2 fun k' _ z => (pow_eq_zero_iff'.1 z).2
      (Finset.sum_eq_zero_iff.1 (h k' (pow_eq_zero_iff'.1 z).1) l (Finset.mem_univ l))
  have n1 := ne j fun k' z => by
    rw [(hj k' (z ▸ zero_ne_one)).1, hγ k' z, if_neg fun x : k' = k => u0 (x ▸ z)]
  have hNe := ne j' fun k' z => by rw [(hj k' (z ▸ zero_ne_one)).2, hγ k' z]
  have hSumEq : ∀ f : Fin n → ℝ, ∑ i, f i * ((∑ l, ((if j l = i then (1 : ℝ) else 0) - if j' l = i then 1 else 0)) / q₀) =
      (∑ l, f (j l) - ∑ l, f (j' l)) / q₀ := fun f => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_sub]
  obtain ⟨q, z, a1, a2, a3, hMulLeftLe⟩ := exists_uniform_linear_system_bound (Fin n ⊕ Option κ)
    (Sum.elim (fun i i' => if i' = i ∧ ∏ k', u k' ^ a i k' = 0 then 1 else 0)
      fun o i => o.elim 1 fun k' => if u k' = 1 then 0 else a i k')
    (Sum.elim 0 fun o => o.elim 0 fun k' => if u k' ≠ 1 ∧ k' = k then 1 else 0) (by
      rintro (i | _ | k')
      · exact ⟨by simp, fun i' => by simp only [Sum.elim_inl]; split_ifs <;> simp [hNPos4]⟩
      · exact ⟨by simp, fun i' => by simp [hNPos4]⟩
      · exact ⟨by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [hNPos4],
          fun i' => by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [ha]⟩) ⟨_, fun x => (hSumEq _).trans (by
      rcases x with i | _ | k'
      · have m1 : ∀ l, ¬ (j l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n1 l (y.1 ▸ y.2)
        have hNotZero : ∀ l, ¬ (j' l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => hNe l (y.1 ▸ y.2)
        simp [m1, hNotZero]
      · simp
      · by_cases y : u k' = 1
        · simp [y]
        · simp only [Sum.elim_inr, Option.elim, if_neg y, Int.cast_natCast, ← Nat.cast_sum, (hj k' y).1, (hj k' y).2]
          by_cases w : k' = k
          · simp [w, hQNe, w ▸ y]
          · simp [w])⟩
  clear exists_uniform_linear_system_bound hSumEq ne n1 hNe hj hγ
  refine ⟨q, z, a1, a2, fun i => by have := abs_le.1 (a3 i); omega, ?_⟩
  have z0 : ∀ i, ∏ k', u k' ^ a i k' = 0 → z i = 0 := fun i y => by simpa [y] using hMulLeftLe (.inl i)
  have hSumZero : ∑ i, z i = 0 := by simpa using hMulLeftLe (.inr none)
  simp only [div_zpow, Finset.prod_div_distrib, prod_zpow_eq_zpow_sum2 t0, hSumZero, zpow_zero, div_one, ← Finset.prod_zpow, ← zpow_natCast,
    ← _root_.zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_ite_eq_of_mem' Finset.univ k (fun _ => u k ^ (q : ℤ)) (Finset.mem_univ k)]
  refine Finset.prod_congr rfl fun k' _ => ?_
  by_cases y : u k' = 1
  · split_ifs with w
    · rw [← w, y]; simp
    · simp [y]
  by_cases hyPos : u k' = 0
  · rw [if_neg fun x : k' = k => u0 (x ▸ hyPos)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rcases Nat.eq_zero_or_pos (a i k') with v | v
    · simp [v]
    · rw [z0 i (Finset.prod_eq_zero (Finset.mem_univ k') (by rw [hyPos, zero_pow v.ne'])), mul_zero, zpow_zero]
  have := hMulLeftLe (.inr (some k'))
  simp only [Sum.elim_inr, Option.elim, ne_eq, y, if_false, not_false_eq_true, true_and] at this
  rw [prod_zpow_eq_zpow_sum2 hyPos, this]
  split_ifs with w
  · rw [w, mul_one]
  · simp

theorem exists_exponent_vectors {M : ℕ} {𝔲 : MixedShimura2.Sub r} {s : Finset (weights5 r)} (hs : Function.Bijective fun (S : 𝔲) (m : s) => pairIndicatorQuadraticValue S.1 m.1)
    (c : UpperIndex r → LayeredIndex g M) (k : PreservesUpper g r M) : ∃ (q₀ : ℕ) (β β' : PreservesUpper g r M →₀ ℕ), 0 < q₀ ∧ IsWeightCompatible 𝔲 β β' ∧ ∀ k', k' ≠ (none, c none) →
      (∀ m ∈ s, k' ≠ (some m, c (some m))) → β k' = (if k' = k then q₀ else 0) ∧ β' k' = 0 := by
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  obtain ⟨q, q0, n, hn⟩ := exists_denominator (of fun (m : s) (_ : Unit) => pairIndicator k.1 ⬝ᵥ (e m).1 *ᵥ pairIndicator k.1)
  have sp : ∀ m, ((n m ()).toNat : ℚ) = (-n m ()).toNat + q * (pairIndicator k.1 ⬝ᵥ (e m).1 *ᵥ pairIndicator k.1) := fun m => by
    have a : ((n m () : ℤ) : ℚ) = q * (pairIndicator k.1 ⬝ᵥ (e m).1 *ᵥ pairIndicator k.1) := congrFun (congrFun hn m) ()
    rw [← a]
    exact_mod_cast (by omega : ((n m ()).toNat : ℤ) = (-n m ()).toNat + n m ())
  refine ⟨q, .single k q + ∑ m : s, .single (some m.1, c (some m.1)) (-n m ()).toNat +
    .single (none, c none) (∑ m : s, (n m ()).toNat), ∑ m : s, .single (some m.1, c (some m.1)) (n m ()).toNat +
    .single (none, c none) (q + ∑ m : s, (-n m ()).toNat), q0, ⟨?_, fun S hS => ?_⟩, fun k' x y => ?_⟩
  · simp only [map_add, map_sum, Finsupp.degree_single]; ring
  · let φ : (PreservesUpper g r M →₀ ℕ) →+ ℚ := Finsupp.liftAddHom fun k =>
      (AddMonoidHom.mulRight (pairIndicator k.1 ⬝ᵥ S *ᵥ pairIndicator k.1)).comp (Nat.castAddMonoidHom ℚ)
    have p : ∀ k a, φ (.single k a) = a * (pairIndicator k.1 ⬝ᵥ S *ᵥ pairIndicator k.1) := fun k a => Finsupp.liftAddHom_apply_single ..
    have lin : ∀ v : Fin r → ℚ, v ⬝ᵥ (∑ m : s, pairIndicatorQuadraticValue S m.1 • e m).1 *ᵥ v = ∑ m : s, pairIndicatorQuadraticValue S m.1 * (v ⬝ᵥ (e m).1 *ᵥ v) :=
      fun v => by simp [sum_mulVec, dotProduct_sum, smul_mulVec]
    have hSumExpansion : (⟨S, hS⟩ : 𝔲) = ∑ m : s, pairIndicatorQuadraticValue S m.1 • e m := hs.1 (funext fun m => ((lin _).trans
      ((Finset.sum_congr rfl fun a _ => congrArg (pairIndicatorQuadraticValue S a.1 * ·) (congrFun (he a) m)).trans (by simp [Pi.single_apply]))).symm)
    rw [← hSumExpansion] at lin
    change φ _ = φ _
    simp only [map_add, map_sum, p, sp, add_mul, Finset.sum_add_distrib, show (pairIndicator none : Fin r → ℚ) = 0 from rfl,
      zero_dotProduct, mul_zero, add_zero]
    rw [lin (pairIndicator k.1), add_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
  · have y' : ∀ m : s, k' ≠ (some m.1, c (some m.1)) := fun m => y m.1 m.2
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_eq_of_ne x, Finsupp.single_eq_of_ne (y' _),
      Finset.sum_const_zero, add_zero, and_true]
    simp [Finsupp.single_apply, eq_comm]

theorem exists_field_containing_roots2 (k : ComplexSubfield) [FiniteDimensional ℚ k] {ι : Type} [Fintype ι] {x : ι → ℂ} {B : ℕ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ x i ^ (q : ℤ) ∈ k) : ∃ K : ComplexSubfield, FiniteDimensional ℚ K ∧ k ≤ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * B ^ Fintype.card ι ∧ ∀ i, x i ∈ K := by
  classical
  choose q q0 hPowMem24 m using h
  choose S c hRootMem9 using fun i => exists_finset_zpow_roots_card_le (Int.natCast_ne_zero.2 (q0 i).ne') (x i ^ (q i : ℤ))
  obtain ⟨K, a, b, d, e⟩ := paired_row_product_of_base_input k ι x (Fintype.piFinset S) fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => hRootMem9 i _ (by rw [← map_zpow₀, hσ _ (m i)])
  refine ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ ?_), e⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (c i).trans (hPowMem24 i)
theorem grading_prod_le_sum (h0 : GlobalSections2) (k : ComplexSubfield) [NumberField k] {ι : Type} (s : Finset ι) {x : ι → ℂ} (h : ∀ i, x i ∈ k) :
    gradingPoly (∏ i ∈ s, x i) ≤ ∑ i ∈ s, gradingPoly (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (height_zpow2 h0 k (one_mem k) 0).le
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (height_mul_le6 h0 k (h a) (prod_mem fun i _ => h i)).trans (add_le_add_right ih _)

theorem level_from_height_bound (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (X : MixedArithmeticBounds.Ext) (h0 : GlobalSections2) (hgZero2 : UniformThetaBoundsAndRelations)
    (lc : ∀ g M, logT 7 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
      ∃ N : ℕ, SizeAtMost2 (beta2 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ GrowthBounds.E 40 R) : levelFromHeightBound := by
  classical
  intro g M lv r 𝔲 D R ⟨hBounds, hn, hα, sp⟩
  have hM : M ≤ R := (GrowthBounds.le_E 95 M).trans hBounds.1
  have hR : GrowthBounds.ScaleAtLeast65536 R := le_trans (Nat.le_add_left _ g) ((GrowthBounds.le_E 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans hBounds.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans hBounds.2
  have hOneLeR : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, hSpecial⟩ := Special2.exists_bounded_conjugate_count G l b
    (hgZero2 g M ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, exists_uniform_linear_system_bound⟩ := ParabolicLieAlgebraBounds.integer_solution_bound_explicit (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R hBounds
  have hRLe := le_refl R
  have hELe := le_refl (GrowthBounds.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, hCDef⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (PreservesUpper g r M)) +
    Fintype.card (PreservesUpper g r M × PreservesUpper g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, hcRank, hc⟩ := ((((IsPowerBounded.const C).mul IsPowerBounded.id2).pow (GrowthBounds.E 40 R)).add (IsPowerBounded.const R)).outputMatrix (c' := GrowthBounds.E 45 R) (by
    rw [← hCDef, ← eB]; exact (GrowthBounds.le_E_succ_of_Le (k := 44) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))))
  have M0 := lv.1
  generalize GrowthBounds.E 40 R = c₁ at lc hc
  generalize GrowthBounds.E 45 R = c₂ at hcRank
  clear hELe be hR hBounds lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, hTMem, ⟨s, cc, hs, x0, x1⟩, -⟩ := hSpecial p pm
  clear hSpecial
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T hTMem.1)
  have t0 := (ht_nonneg y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : PreservesUpper g r M → ℂ, ∀ k, MixedShimura2.co M T k = MixedShimura2.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, MixedShimura2.co M T k = MixedShimura2.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have hCoordEval : ∀ i, MixedShimura2.monomialMap D.α (MixedShimura2.co M T) i = MixedShimura2.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [MixedShimura2.monomialMap, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, AsympMonotone.θ, ← PointedDifferentialAlgebra.ratios_eq_of_proportional ((D.sep p pm T hTMem.1).2 ⟨1, one_mem _, T, hTMem, (MixedShimura2.arithmeticAction_one_apply T).symm⟩), coordinateRatio, hCoordEval, hCoordEval,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ gradingPoly (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := height_eq_logHeight_div_degree h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, hBetaMem, hβ⟩ := exists_exponent_vectors hs cc j
    obtain ⟨γ, f, hfGen, hf⟩ := D.gen T hTMem.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, hBetaMem⟩, ⟨hBetaMem.1.symm, fun S x => (hBetaMem.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, hMulLeftLe⟩ := exists_bounded_power_relation2 (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (exists_uniform_linear_system_bound ι R A a x).2) hOneLeR
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (hCoordEval i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => hfGen k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at hMulLeftLe
    refine ⟨q, a1, a2, hMulLeftLe ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [hMulLeftLe]
    refine (grading_prod_le_sum h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [height_zpow2 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((height_le_total h0 y _).trans hh) (height_nonneg28 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, hKBound, hKSpec⟩ := exists_field_containing_roots2 k (x := fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (uniformHeightOrSubspace.AnalyticRigidity.root_of_unity_pow M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := binaryEquiv K
  have hU : ∀ j, gradingPoly (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (height_le_height_zpow h0 K (hKSpec (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (hKSpec (some _)) (zpow_mem (hKSpec (some _)) _)⟩)
    ⟨hTMem.1, hKSpec none, fun i => by rw [coordinateRatio, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, Special2.framework_assembly l D pm hTMem (Special2.sizeAtMost_sup_of_bound l (assemble_auxiliary_height_bound ((nilpotent_family_of_symmetric X D.symm).2 R sp)) _ N
    (Special2.normalizer_admissible_and_hull_le l Special2.isSymmSub_bot hTMem.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (ht_nonneg _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) hcRank))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast hKBound.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (PreservesUpper g r M × PreservesUpper g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have hMulLeftLe := Finset.sum_le_card_nsmul Finset.univ (fun i : PreservesUpper g r M × PreservesUpper g r M => gradingPoly (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (height_mul_le6 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (hKSpec (some _))
      (zpow_mem (hKSpec (some _)) _)).trans (by
      have := height_zpow2 h0 K (x := u i.2) (hKSpec (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at hMulLeftLe
  rw [ht_eq h0]
  have hLeMul := hMulLeftLe.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 hLeMul
  change _ + ∑ i : PreservesUpper g r M × PreservesUpper g r M, gradingPoly (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end ZilberPink3.L
