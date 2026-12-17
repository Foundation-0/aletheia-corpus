/- Reading edition
Defines when a complex function is a bounded integer polynomial in curve coordinates,
proves closure under arithmetic, derivative and tangency facts, and uses these for tangent
extension and symmetric shift statements.
-/

import P.SpecialSubvarieties.D.DerivationDescentStatements

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Matrix Complex Siegel2 MixedShimura2 Filter Topology
open MvPolynomial (aeval pderiv)
open GrowthBounds (ScaleAtLeast65536 slotDegree)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
open MixedShimura2.Special2 (ComplexSubfield weights5 thetaCharAtLevel thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv)
open MixedShimura2.Special2.ResidueBox
open ZilberPink3.H (BoundedDyadicPoly permutationTags)

def HasBoundedPolynomialRepresentation {ι : Type} (y : ℂ → ι → ℂ) (Y : ℕ) (h : ℂ → ℂ) : Prop := ∃ f, Condition Y f ∧ ∀ s, aeval (y s) f = h s
namespace HasBoundedPolynomialRepresentation
variable {ι τ : Type} {y : ℂ → ι → ℂ} {w : ℂ → τ → ℂ} {Y Y' : ℕ} {h h' : ℂ → ℂ}
theorem mono (a : HasBoundedPolynomialRepresentation y Y h) (l : Y ≤ Y') : HasBoundedPolynomialRepresentation y Y' h := let ⟨f, p, e⟩ := a; ⟨f, Condition.mono p l, e⟩
theorem congr (a : HasBoundedPolynomialRepresentation y Y h) (l : ∀ s, h s = h' s) : HasBoundedPolynomialRepresentation y Y h' := funext l ▸ a
theorem aeval_of_coordinate_inclusion (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℤ} (p : Condition Y f) : HasBoundedPolynomialRepresentation y Y fun s => aeval (w s) f := by
  choose e he using hw
  exact ⟨_, rename6 p e, fun s => by
    rw [MvPolynomial.aeval_rename]; exact congrArg (aeval · f) (funext fun i => he i s)⟩
theorem coord3 (hw : ∃ j, ∀ s, y s j = h s) : HasBoundedPolynomialRepresentation y 1 h :=
  let ⟨j, e⟩ := hw; ⟨_, HasPermutationExpansion.mono (HasPermutationExpansion.X j) le_rfl (by norm_num), fun s => (MvPolynomial.aeval_X _ _).trans (e s)⟩
theorem int {n : ℤ} (l : n.natAbs ≤ 2 ^ Y) : HasBoundedPolynomialRepresentation y Y fun _ => n :=
  ⟨_, HasPermutationExpansion.mono (HasPermutationExpansion.C n) (Nat.zero_le _) (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast l), fun s => by simp⟩
theorem int_of_nat_abs_le {n : ℤ} (l : n.natAbs ≤ Y) : HasBoundedPolynomialRepresentation y Y fun _ => n := int (l.trans Nat.lt_two_pow_self.le)
theorem eq_zero_of_zsmul_eq_zero : HasBoundedPolynomialRepresentation y Y fun _ => 2 ^ Y := (int (n := 2 ^ Y) (by simp)).congr fun _ => by simp
theorem mul (a : HasBoundedPolynomialRepresentation y Y h) (b : HasBoundedPolynomialRepresentation y Y' h') : HasBoundedPolynomialRepresentation y (Y + Y') fun s => h s * h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, HasPermutationExpansion.mono (HasPermutationExpansion.mul p q) le_rfl (pow_add _ _ _).ge, fun s => by rw [map_mul, e, e']⟩
theorem sub2 (a : HasBoundedPolynomialRepresentation y Y h) (b : HasBoundedPolynomialRepresentation y Y h') : HasBoundedPolynomialRepresentation y (Y + 1) fun s => h s - h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, HasPermutationExpansion.mono (HasPermutationExpansion.sub2 p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_sub, e, e']⟩
theorem sum2 (t : Finset τ) {F : τ → ℂ → ℂ} (a : ∀ i, HasBoundedPolynomialRepresentation y Y (F i)) : HasBoundedPolynomialRepresentation y (t.card + Y) fun s => ∑ i ∈ t, F i s := by
  choose f p e using a
  refine ⟨_, HasPermutationExpansion.mono (HasPermutationExpansion.sum2 t fun i _ => p i) (Nat.le_add_left _ _) ?_, fun s => by simp only [map_sum, e]⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
theorem scaled_aeval_rat (hw : ∀ i, ∃ j, ∀ s, y s j = w s i) {f : MvPolynomial τ ℚ} (p : BoundedDyadicPoly Y f) :
    HasBoundedPolynomialRepresentation y (2 * Y) fun s => 2 ^ Y * aeval (w s) f := by
  obtain ⟨P, e, p⟩ := p
  refine (aeval_of_coordinate_inclusion hw (f := P) (HasPermutationExpansion.mono p (by omega) (by rw [pow_mul]; norm_num))).congr fun s => ?_
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, e, map_mul, map_pow, map_ofNat]

variable [Fintype ι]
theorem hasDerivAt_aeval_curve {v : ι → ℂ} (hy : ∀ j, HasDerivAt (y · j) (v j) 0) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (coordWeight (y 0) v f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, coordWeight_C]; exact hasDerivAt_const _ _
  | add p q a b => simp only [map_add, directional_deriv_add2]; exact a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, directional_deriv_mul2, coeff_deriv_X, MvPolynomial.aeval_X]
    exact (a.fun_mul (hy j)).congr_deriv (by ring)
theorem change_support_weight_bound {k : ComplexSubfield} {z v : ι → k} (a : HasBoundedPolynomialRepresentation y Y h) (hWitness : v ∈ tangentSpace3 Y z) (h0 : ∀ j, y 0 j = z j ∧ HasDerivAt (y · j) (v j) 0)
    {d : ℂ} (e : h =ᶠ[𝓝 0] h') (e0 : h' 0 = 0) (e1 : HasDerivAt h' d 0) : d = 0 := by
  obtain ⟨f, p, q⟩ := a
  have m := ring_hom_aeval_derivative (z := z) (v := v) (algebraMap k ℂ) f
  have hAlgMapEq : algebraMap k ℂ ∘ z = y 0 := funext fun j => (h0 j).1.symm
  rw [hAlgMapEq, q, e.eq_of_nhds, e0, map_eq_zero] at m
  have c := hasDerivAt_aeval_curve (fun j => (h0 j).2) f
  rw [funext q] at c
  exact ((e1.congr_of_eventuallyEq e).unique c).trans (m.2.symm.trans (by rw [hWitness f p m.1, map_zero]))
end HasBoundedPolynomialRepresentation

theorem affine_line_at_zero_and_deriv (a b : ℂ) : a + 0 * b = a ∧ HasDerivAt (fun s : ℂ => a + s * b) b 0 :=
  ⟨by rw [zero_mul, add_zero], (hasDerivAt_mul_const b).const_add a⟩
theorem le_slotDegree_nine_of_le {a Y : ℕ} (h : ScaleAtLeast65536 Y) (l : a ≤ 99 * Y) : a ≤ slotDegree 9 Y :=
  (l.trans (Nat.mul_le_mul_right _ (le_trans (by norm_num) h))).trans
    ((GrowthBounds.square_le_bound h).trans (GrowthBounds.tower_mono_height (a := 1) (by norm_num) Y))

namespace KernelTestBounds
variable {g r M N : ℕ} {k : ComplexSubfield} {X α ι : Type} [Fintype X] [Fintype α] {D : KernelTestBounds g r M k X α} {δ : D.tailIndices → k} {Δ : CoordinateFamily (g + r)}
namespace withinBounds
theorem card_le_of_withinBounds (ok : D.withinBounds N) : Fintype.card D.tailIndices ≤ N ∧ Fintype.card (LayeredIndex g M) ≤ N ∧ Fintype.card (UpperIndex r) ≤ N :=
  have a : Fintype.card D.tailIndices ≤ N := by have := ok.card; omega
  ⟨a, (Fintype.card_le_of_injective (fun b => ((D.c₀, .inl (none, b)) : D.tailIndices)) fun _ _ h => by simpa using h).trans a,
    (Fintype.card_le_of_injective (fun o => ((D.c₀, .inl (o, D.c₀.1 none)) : D.tailIndices)) fun _ _ h => by simpa using h).trans a⟩
theorem thetaValue_ne_zero (ok : D.withinBounds N) (c : NonvanishingCoordinateChoice M D.T) (o : UpperIndex r) : thetaCharAtLevel M (tau2 D.T) (c.1 o) (localLift D.T o) ≠ 0 :=
  left_ne_zero_of_mul (co_eq_theta_mul_exp ok.mem.1 o (c.1 o) ▸ c.2 o)
theorem hCoordOrOne (ok : D.withinBounds N) (c : NonvanishingCoordinateChoice M D.T) (o : UpperIndex r) (b : LayeredIndex g M) :
    (D.x (c, .inl (o, b)) : ℂ) = thetaCharAtLevel M (tau2 D.T) b (localLift D.T o) / thetaCharAtLevel M (tau2 D.T) (c.1 o) (localLift D.T o) := by
  rw [ok.x, hNormSmul, Sum.elim_inl, co_eq_theta_mul_exp ok.mem.1, co_eq_theta_mul_exp ok.mem.1, mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)]
theorem coe_x_inr_ne_zero (ok : D.withinBounds N) (c : NonvanishingCoordinateChoice M D.T) (χ : X) : (D.x (c, .inr χ) : ℂ) ≠ 0 :=
  (ok.x c _).trans_ne (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o))
theorem coe_linearForm_eq_thetaDeriv (ok : D.withinBounds N) (t : D.IsCompatibleTangentLift δ Δ) (o : UpperIndex r) (b : LayeredIndex g M) :
    (D.SampleDomain δ (o, b) : ℂ) = thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 none) 0 (localLift Δ o) b :=
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    congrArg ((D.A o b c : ℂ) * ·) ((t.2.2 D.c₀).1 (o, c)))).trans (ok.A o _ b).symm
theorem coe_coordVector_eq (ok : D.withinBounds N) (p q : LayeredIndex g M → k) : (fun i => ((thetaPolynomialInputs D.ζ D.u p q i : k) : ℂ)) =
    thetaPolynomialInputs (Special2.seq2 M) (valueRatio M (D.c₀.1 none) (tau2 D.T)) (fun c => p c) fun c => q c := by
  rw [← ok.ζ, ← funext ok.u]
  exact map_embedding_eq (fun a : k => (a : ℂ)) (fun _ => rfl) _ _ _ _
theorem exists_bounded_scaled_theta_derivative (ok : D.withinBounds N) (t : D.IsCompatibleTangentLift δ Δ) {y : ℂ → ι → ℂ} (h1 : ∀ i, ∃ j, ∀ s, y s j = D.extendedParameters2 i) (h2 : ∀ p, ∃ j, ∀ s, y s j = D.SampleDomain δ p)
    (o : UpperIndex r) (c b : LayeredIndex g M) {z : ℂ → Fin g → ℂ} (h3 : ∀ e, ∃ j, ∀ s, y s j = thetaCharAtLevel M (tau2 D.T) e (z s) / thetaCharAtLevel M (tau2 D.T) c (z s)) :
    ∃ h, HasBoundedPolynomialRepresentation y (3 * N + 1) h ∧ ∀ s, thetaCharAtLevel M (tau2 D.T) c (z s) ≠ 0 → h s = 2 ^ N * thetaRatioDirectionalDeriv M (tau2 D.T) c (z s) (localLift Δ o) b := by
  have a : ∀ i, ∃ j, ∀ s, y s j = thetaPolynomialInputs (Special2.seq2 M) (valueRatio M (D.c₀.1 none) (tau2 D.T)) 0 0 i := fun i =>
    (h1 (.inr i)).imp fun _ h s => (h s).trans (congrFun (ok.coe_coordVector_eq 0 0) i)
  have a' : ∀ i, ∃ j, ∀ s, y s j = thetaPolynomialInputs (Special2.seq2 M) (valueRatio M (D.c₀.1 none) (tau2 D.T)) 0
      (fun e => thetaCharAtLevel M (tau2 D.T) e (z s) / thetaCharAtLevel M (tau2 D.T) c (z s)) i := by
    rintro (_ | ⟨i, e⟩)
    · exact a none
    · fin_cases i
      exacts [a (some (0, e)), a (some (1, e)), a (some (2, e)), h3 e]
  refine ⟨_, (HasBoundedPolynomialRepresentation.sum2 Finset.univ fun e => (HasBoundedPolynomialRepresentation.scaled_aeval_rat a' ((ok.sq c).2 b e)).mul (HasBoundedPolynomialRepresentation.coord3 (h2 (o, e)))).mono
    (by have := ok.card_le_of_withinBounds.2.1; rw [Finset.card_univ]; omega), fun s hs => ?_⟩
  simp only [(ok.aevalTower_aeval_scaled c _ (localLift Δ o) hs).1 b, ok.coe_linearForm_eq_thetaDeriv t, Finset.mul_sum, mul_assoc]
end withinBounds
end KernelTestBounds

theorem tangent_extension_proof : derivationLiftStatement := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ γ' _ κ' Y δ Δ φ hN _ hδ t hκ' hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.tailIndices → k, ψ = fun j => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2 := ⟨_, rfl⟩
  rw [← hψ]
  refine mem_relative_tangent_iff.2 fun f sf hfMem => ?_
  let y : ℂ → γ' ⊕ D.tailIndices ⊕ D.Φ → ℂ := fun s => Sum.elim (permutationTags κ') (Sum.elim (permutationTags D.x) fun j => D.logarithmicCoordinate δ j + s * φ j)
  have constantLift : ∀ a ∈ Set.range κ ∪ Set.range (D.SampleDomain δ), ∃ j, ∀ s, y s j = a := fun a ha =>
    let ⟨i, e⟩ := hκ' ha
    ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have G : ∀ j, HasBoundedPolynomialRepresentation y (3 * N + 2) fun s => 2 ^ N * (δ j + s * ψ j) := by
    rintro ⟨c, ⟨o, b⟩ | χ⟩
    · obtain ⟨h, a1, a2⟩ := ok.exists_bounded_scaled_theta_derivative t (fun i => constantLift _ (.inl (hκ ⟨i, rfl⟩))) (fun p => constantLift _ (.inr ⟨p, rfl⟩)) o (c.1 o) b
        (z := fun _ => localLift D.T o) fun e => ⟨.inr (.inl (c, .inl (o, e))), fun _ => ok.hCoordOrOne c o e⟩
      refine (a1.mono (Nat.le_succ _)).congr fun s => ?_
      rw [a2 s (ok.thetaValue_ne_zero c o), (t.2.2 c).1, show (ψ (c, .inl (o, b)) : ℂ) = 0 by rw [hψ]; rfl, mul_zero, add_zero]
    · refine (((HasBoundedPolynomialRepresentation.eq_zero_of_zsmul_eq_zero (Y := N)).mul ((HasBoundedPolynomialRepresentation.coord3 (y := y) ⟨.inr (.inl (c, .inr χ)), fun _ => rfl⟩).mul
        (HasBoundedPolynomialRepresentation.coord3 ⟨.inr (.inr (c, χ)), fun _ => rfl⟩))).mono (by omega)).congr fun s => ?_
      rw [hψ]
      change 2 ^ N * ((D.x (c, .inr χ) : ℂ) * ((D.x (c, .inr χ) : ℂ)⁻¹ * δ (c, .inr χ) + s * φ (c, χ))) =
        2 ^ N * (_ + s * ((D.x (c, .inr χ) : ℂ) * φ (c, χ)))
      rw [mul_add (D.x (c, .inr χ) : ℂ), mul_inv_cancel_left₀ (ok.coe_x_inr_ne_zero c χ), mul_left_comm _ s]
  have P : ∀ j, HasBoundedPolynomialRepresentation y (Y + Y) fun _ => aeval (permutationTags (Sum.elim κ D.x)) (pderiv (.inr j) f) := fun j =>
    HasBoundedPolynomialRepresentation.aeval_of_coordinate_inclusion (w := fun _ => permutationTags (Sum.elim κ D.x)) (Sum.rec (fun i => constantLift _ (.inl ⟨i, rfl⟩)) fun j => ⟨.inr (.inl j), fun _ => rfl⟩)
      (HasPermutationExpansion.mono ((FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16 _ _ _ _ _).1 sf) (Nat.le_add_right _ _) (pow_add _ _ _).ge)
  have e : ∀ v : D.tailIndices → k, ∑ j, (v j : ℂ) * aeval (permutationTags (Sum.elim κ D.x)) (pderiv (.inr j) f) =
      algebraMap k ℂ (coordWeight (Sum.elim κ D.x) (Sum.elim 0 v) f) := fun v => by
    rw [(ring_hom_aeval_derivative _ f).2, coordWeight, Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset γ)) fun _ _ => zero_mul _,
      zero_add]
    rfl
  have e0 := e δ
  rw [mem_relative_tangent_iff.1 hδ f sf hfMem, map_zero] at e0
  have K := ((HasBoundedPolynomialRepresentation.sum2 Finset.univ fun j => (G j).mul (P j)).mono (le_slotDegree_nine_of_le (ok.hundred_le_lam.mono hN)
    ((Nat.add_le_add_right ok.card_le_of_withinBounds.1 _).trans (by have : 65536 ≤ N := ok.hundred_le_lam; omega)))).change_support_weight_bound (mem_relative_tangent_iff.1 hφ) (by
      rintro (i | j | j)
      exacts [⟨rfl, hasDerivAt_const _ _⟩, ⟨rfl, hasDerivAt_const _ _⟩, affine_line_at_zero_and_deriv _ _])
    (h' := fun s => 2 ^ N * 0 + s * (2 ^ N * algebraMap k ℂ (coordWeight (Sum.elim κ D.x) (Sum.elim 0 ψ) f))) (.of_forall fun s => by
      beta_reduce
      rw [← e ψ, ← e0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) ((affine_line_at_zero_and_deriv _ _).1.trans (mul_zero _)) (affine_line_at_zero_and_deriv _ _).2
  exact (map_eq_zero _).1 ((mul_eq_zero.1 K).resolve_left (pow_ne_zero _ two_ne_zero))

theorem symmetric_shift_proof : periodSymmetricDescent := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ δ Δ φ t hκ' hφ
  classical
  have τ : tau2 D.T ∈ siegelProof g := ok.mem.2
  have hNGe : 65536 ≤ N := ok.hundred_le_lam
  have hOkSpec := ok.card_le_of_withinBounds.2.2
  have z0 : ∀ o, localLift D.T o + (0 : ℂ) • localLift Δ o = localLift D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ (c : NonvanishingCoordinateChoice M D.T) o, thetaCharAtLevel M (tau2 D.T) (c.1 o) (localLift D.T o + (0 : ℂ) • localLift Δ o) ≠ 0 := fun c o => (z0 o).symm ▸ ok.thetaValue_ne_zero c o
  let y : ℂ → γ ⊕ D.tailIndices ⊕ D.Φ → ℂ := fun s => Sum.elim (permutationTags κ) (Sum.elim (fun j => j.2.elim (fun p =>
    thetaCharAtLevel M (tau2 D.T) p.2 (localLift D.T p.1 + s • localLift Δ p.1) / thetaCharAtLevel M (tau2 D.T) (j.1.1 p.1) (localLift D.T p.1 + s • localLift Δ p.1))
      fun _ => D.x j + s * δ j) fun j => D.logarithmicCoordinate δ j + s * φ j)
  have constantLift : ∀ a ∈ Set.range κ, ∃ j, ∀ s, y s j = a := fun a ⟨i, e⟩ => ⟨.inl i, fun _ => congrArg Subtype.val e⟩
  have K : ∀ {Y h h' d}, HasBoundedPolynomialRepresentation y Y h → Y ≤ 99 * N → h =ᶠ[𝓝 0] h' → h' 0 = 0 → HasDerivAt h' d 0 → d = 0 := fun a l =>
    (a.mono (le_slotDegree_nine_of_le ok.hundred_le_lam l)).change_support_weight_bound (mem_relative_tangent_iff.1 hφ) (by
      rintro (i | ⟨c, ⟨o, b⟩ | χ⟩ | j)
      · exact ⟨rfl, hasDerivAt_const _ _⟩
      · refine ⟨Eq.trans ?_ (ok.hCoordOrOne c o b).symm, (hasDerivAt_theta_ratio τ _ _ (n0 c o) b).congr_deriv ?_⟩
        · simp only [y, Sum.elim_inr, Sum.elim_inl, z0]
        · rw [z0]; exact ((t.2.2 c).1 (o, b)).symm
      · exact affine_line_at_zero_and_deriv _ _
      · exact affine_line_at_zero_and_deriv _ _)
  have V : ∀ j, HasBoundedPolynomialRepresentation y 1 fun s => D.logarithmicCoordinate δ j + s * φ j := fun j => HasBoundedPolynomialRepresentation.coord3 ⟨.inr (.inr j), fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : NonvanishingCoordinateChoice M D.T → X → ℂ, ∀ c χ,
    ψ c χ = φ (c, χ) - ∑ o, D.e χ o * thetaDirectionalDerivLogDeriv M (tau2 D.T) (c.1 o) (localLift D.T o) (localLift Δ o) := ⟨_, fun _ _ => rfl⟩
  have a : ∀ c χ, ψ c χ = ψ D.c₀ χ := fun c χ => by
    choose h a1 a2 using fun o => ok.exists_bounded_scaled_theta_derivative t (fun i => constantLift _ (hκ ⟨i, rfl⟩)) (fun p => constantLift _ (hκ' ⟨p, rfl⟩)) o (D.c₀.1 o) (c.1 o)
      (z := fun s => localLift D.T o + s • localLift Δ o) fun e => ⟨.inr (.inl (D.c₀, .inl (o, e))), fun _ => rfl⟩
    have k1_2 := K ((((HasBoundedPolynomialRepresentation.eq_zero_of_zsmul_eq_zero (Y := N)).mul ((V (c, χ)).sub2 (V (D.c₀, χ)))).mono (show _ ≤ 9 * N by omega)).sub2
      ((HasBoundedPolynomialRepresentation.sum2 Finset.univ fun o => (HasBoundedPolynomialRepresentation.int_of_nat_abs_le ((ok.e χ).2 o)).mul
        ((HasBoundedPolynomialRepresentation.coord3 (y := y) ⟨.inr (.inl (c, .inl (o, D.c₀.1 o))), fun _ => rfl⟩).mul (a1 o))).mono
        (by rw [Finset.card_univ]; omega))) (by omega)
      (h' := fun s => 2 ^ N * (D.logarithmicCoordinate δ (c, χ) + s * φ (c, χ) - (D.logarithmicCoordinate δ (D.c₀, χ) + s * φ (D.c₀, χ)) - ∑ o, D.e χ o *
        (thetaLineLogDeriv M (tau2 D.T) (c.1 o) (localLift D.T o) (localLift Δ o) s - thetaLineLogDeriv M (tau2 D.T) (D.c₀.1 o) (localLift D.T o) (localLift Δ o) s)))
      ((eventually_all.2 fun o => (eventually_ne_zero_along_line τ _ (localLift Δ o) (ok.thetaValue_ne_zero D.c₀ o)).and (eventually_ne_zero_along_line τ _ (localLift Δ o) (ok.thetaValue_ne_zero c o))).mono
        fun s hs => by
          beta_reduce
          rw [mul_sub _ _ (Finset.sum _ _), Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
          rw [a2 o s (hs o).1, ← ratio_inv_mul_deriv_eq_sub τ _ _ (hs o).1 (hs o).2, inv_div]
          simp only [y, Sum.elim_inr, Sum.elim_inl]
          ring)
      (by simp only [(t.2.2 _).2, correctedThetaLogDeriv, zero_mul, add_zero, ← Finset.sum_sub_distrib, ← mul_sub, add_sub_add_right_eq_sub,
        sub_self, mul_zero, Finset.sum_const_zero])
      ((((affine_line_at_zero_and_deriv _ _).2.fun_sub (affine_line_at_zero_and_deriv _ _).2).fun_sub (HasDerivAt.fun_sum fun o _ =>
        ((hasDerivAt_logDeriv_theta τ _ _ (n0 c o)).fun_sub (hasDerivAt_logDeriv_theta τ _ _ (n0 D.c₀ o))).const_mul _)).const_mul _)
    have hFactorZero := (mul_eq_zero.1 k1_2).resolve_left (pow_ne_zero _ two_ne_zero)
    simp only [z0, mul_sub, Finset.sum_sub_distrib] at hFactorZero
    rw [hψ, hψ]
    linear_combination hFactorZero
  obtain ⟨n, m, b, n1, hConsFirst, hConsSpec⟩ := ok.cons
  have hCardLeN : m.card ≤ N := m.card_le_univ.trans ((Fintype.card_le_of_injective _ (Option.some_injective _)).trans hOkSpec)
  have lin : ∀ χ (u : UpperIndex r → ℂ), n * ∑ o, D.e χ o * u o = ∑ μ ∈ m, D.e χ (some μ) * ∑ o, D.e (b μ) o * u o := fun χ u => by
    simp only [Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, hConsSpec, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have c : ∀ χ, n * ψ D.c₀ χ = ∑ μ ∈ m, D.e χ (some μ) * ψ D.c₀ (b μ) := fun χ => by
    have k1_2 := K ((((HasBoundedPolynomialRepresentation.int_of_nat_abs_le hConsFirst).mul (V (D.c₀, χ))).mono (show _ ≤ 9 * N by omega)).sub2
      ((HasBoundedPolynomialRepresentation.sum2 m fun μ => (HasBoundedPolynomialRepresentation.int_of_nat_abs_le ((ok.e χ).2 (some μ))).mul (V (D.c₀, b μ))).mono (by omega))) (by omega) .rfl
      (by simp only [(t.2.2 _).2, zero_mul, add_zero, lin, sub_self])
      (((affine_line_at_zero_and_deriv _ _).2.const_mul _).fun_sub (HasDerivAt.fun_sum fun μ _ => (affine_line_at_zero_and_deriv _ _).2.const_mul _))
    simp only [hψ, mul_sub, Finset.sum_sub_distrib, lin, sub_eq_zero.1 k1_2]
  have nn : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n1
  obtain ⟨S, s1, s2⟩ := exists_symm_with_halfQuad (fun o : UpperIndex r => o.elim 0 fun μ =>
    if μ ∈ m then ψ D.c₀ (b μ) / n / (2 * Real.pi * I) / 2 else 0) rfl
  refine ⟨S, s1, fun c' χ => ?_⟩
  have e1 : ∑ o, D.e χ o * (2 * Real.pi * I * (2 * halfQuadraticForm S o)) = ψ c' χ := by
    rw [a, Fintype.sum_option, ← mul_div_cancel_left₀ (ψ D.c₀ χ) nn, c, Finset.sum_div]
    simp only [s2, Option.elim, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_div_cancel₀ _ two_pi_I_ne_zero, mul_div_assoc]
  have e2 : (D.correctedLogDerivative δ φ c' χ : ℂ) = φ (c', χ) - ∑ o, D.e χ o *
      (thetaDirectionalDerivLogDeriv M (tau2 D.T) (c'.1 o) (localLift D.T o) (localLift Δ o) - thetaDirectionalDerivLogDeriv M (tau2 D.T) (D.c₀.1 none) 0 (localLift Δ o)) := by
    refine congrArg ((φ (c', χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
    rw [map_mul, map_intCast, (ok.aevalTower_aeval_scaled _ _ (localLift Δ o) (ok.thetaValue_ne_zero c' o)).2, ← funext (ok.coe_linearForm_eq_thetaDeriv t o), ← funext (ok.hCoordOrOne c' o),
      ← ok.coe_coordVector_eq, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp only [e2, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, hψ]
  ring

end ZilberPink3.matrixTracedHeight
