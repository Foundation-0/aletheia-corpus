/- Reading edition
Relates specialized parametrizations to induced maps of the projective line, transferring
pullbacks, residue maps and Jacobians to coordinates and proving iterates are defined over
a finitely generated field.
-/

import P.AdditionalResults.B.BinaryFormFactorizationAndFibers
import P.AdditionalResults.B.BaseChangeOfFormsAndSupport
import P.AdditionalResults.G.GermRepresentativesAndFieldEmbedding
import P.AdditionalResults.L.LimitFieldSpecializationLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
variable {δ : ℕ} (S : DescentSequence δ) {f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2}
def specializedSelfMapDegree (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.e (S.level2 n j)
def specializedSelfMap (n : ℕ) (j : ℤ) : SupplementaryConditions.HomogeneousSelfMap Qbar 1 (specializedSelfMapDegree S n j) := ((S.d n).C.φ (S.level2 n j)).map (S.d n).σ
theorem eventually_specializedSelfMap_step (hf : S.isLimitMap f) (j : ℤ) : ∀ᶠ n in hyperfilterNat, 0 < specializedSelfMapDegree S n j ∧ specializedSelfMapDegree S n j ≤ δ ^ 2 ∧ specializedSelfMapDegree S n j * S.m n (j + 1) = δ * S.m n j ∧
    ∃ c : Qbar, c ≠ 0 ∧ ∀ i, bind₁ (specializedSelfMap S n j).F (S.ι n (j + 1) i) = C c * bind₁ (S.ι n j) (S.specializePoly n (f.F i)) := by
  filter_upwards [S.eventually_index_shift j 1, hf.2] with n ⟨_, l1, routing_lower_bound⟩ b
  rw [Nat.cast_one] at l1
  obtain ⟨s1, s2, -, c, hSumEstimate3⟩ := (S.d n).C.step (S.level2 n j) (by omega)
  rw [← l1] at s1 hSumEstimate3
  have e0 : 0 < specializedSelfMapDegree S n j := Nat.pos_of_ne_zero fun z => (Nat.mul_pos (two_pos.trans_le S.two) (S.prob n j).scaled_adjoint_product_nonneg).ne'
    (s1.symm.trans (mul_eq_zero_of_left z _))
  have k : ∀ i, bind₁ (specializedSelfMap S n j).F (S.ι n (j + 1) i) = C ((S.d n).σ c) * bind₁ (S.ι n j) (S.specializePoly n (f.F i)) := fun i => by
    have := congrArg (map (S.d n).σ) (hSumEstimate3 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C, ← b] at this
    exact this
  refine ⟨e0, s2, s1, _, fun z => one_ne_zero ((S.prob n (j + 1)).nz 1 fun i => ?_), k⟩
  rw [not_not.1 (mt ((specializedSelfMap S n j).bind_ne_zero_of_pos_degree e0) (not_not.2 ((k i).trans (by rw [z, map_zero, zero_mul])))), map_zero]
theorem eventually_pull_bind_eq_C_mul (hf : S.isLimitMap f) (j : ℤ) {A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2} {d : ℕ} (h : A.IsHomogeneous d) : ∀ᶠ n in hyperfilterNat, ∃ c : Qbar, c ≠ 0 ∧
    bind₁ (specializedSelfMap S n j).F (bind₁ (S.ι n (j + 1)) (S.specializePoly n A)) = C c * bind₁ (S.ι n j) (S.specializePoly n (f.pull A)) := by
  filter_upwards [eventually_specializedSelfMap_step S hf j, S.specialize_bind f.F A] with n ⟨_, _, _, c, c0, e⟩ b
  refine ⟨c ^ d, pow_ne_zero _ c0, ?_⟩
  rw [show S.specializePoly n (f.pull A) = _ from b, bind₁_bind₁, bind₁_bind₁, funext e, map_pow]
  exact ArithmeticBackground.aeval_smul_of_is_homogeneous (S.specialize_isHomogeneous h n) (C c) _
theorem hundred_le_lam (hf : S.isLimitMap f) (u : S.TendsToInfinity) (j : ℤ) : ∀ K, ∀ᶠ n in hyperfilterNat, K ≤ S.m n j := by
  have := S.two
  induction j using Int.induction_on with
  | zero => exact u.eventually_ge_atTop
  | succ i ih => exact fun K => ((ih (δ * K)).and (eventually_specializedSelfMap_step S hf i)).mono fun n ⟨a, _, b, c, _⟩ =>
      Nat.le_of_mul_le_mul_left (c := δ ^ 2) (by nlinarith [Nat.mul_le_mul_right (S.m n (i + 1)) b]) (by positivity)
  | pred i ih =>
    intro K
    filter_upwards [ih (δ * K), eventually_specializedSelfMap_step S hf (-i - 1)] with n a ⟨b, _, c, _⟩
    rw [sub_add_cancel] at c
    exact Nat.le_of_mul_le_mul_left (c := δ) (a.trans ((Nat.le_mul_of_pos_left _ b).trans_eq c)) (by omega)
theorem eventually_cmFixed_eq_pointToModel (j : ℤ) (a : Place2) : ∀ᶠ n in hyperfilterNat, germFamilyRep n (S.p j a) = point2 (S.ι n j) (a.at n).rep :=
  (eventually_all.2 fun i => eventually_out_coe fun n => point2 (S.ι n j) (a.at n).rep i).mono fun _ => funext
theorem aeval_eq_zero_iff_eventually_eval_bind {j : ℤ} {a : Place2} {A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2} :
    aeval (S.p j a) A = 0 ↔ ∀ᶠ n in hyperfilterNat, eval (a.at n).rep (bind₁ (S.ι n j) (S.specializePoly n A)) = 0 :=
  S.aeval_eq_zero_iff_eventually_specialize.trans (eventually_congr ((eventually_cmFixed_eq_pointToModel S j a).mono fun n h => by rw [h, eval_compose]; rfl))
theorem eventually_residue_map_at (j : ℤ) (a : Place2) : ∀ᶠ n in hyperfilterNat, (S.φ j a).at n = applyMap (specializedSelfMap S n j) (a.at n) := eventually_out_coe _
theorem action_eq_iff_eventually {j : ℤ} {a b : Place2} : S.φ j a = b ↔ ∀ᶠ n in hyperfilterNat, applyMap (specializedSelfMap S n j) (a.at n) = b.at n :=
  germ_eq_iff_eventually.trans (eventually_congr ((eventually_residue_map_at S j a).mono fun _ h => Eq.congr_left h))
theorem eventually_specialize_jacobian (f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2) : ∀ᶠ n in hyperfilterNat, S.specializePoly n f.base_scale_input = (of fun i j => pderiv j (S.specializePoly n (f.F i))).det := by
  choose P hP using fun i => exists_lift_poly (map (algebraMap S.LimitAlgebraicClosure Q) (f.F i))
  filter_upwards [slice_map_coe (of fun i j => pderiv j (P i)).det, eventually_all.2 fun i => slice_map_coe (P i)] with n a b
  rw [map_jacobian_det, map_jacobian_det] at a
  simp only [hP] at a b
  simp only [← b] at a
  exact (congrArg (composeLeft n) (map_jacobian_det _ f.F)).trans a
theorem exists_finite_field_of_definition (f : ArithmeticBackground.HomogeneousSelfMap S.LimitAlgebraicClosure 2) (A B : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2) : ∃ s : Finset Q, ∀ u,
    Support2 (Subfield.closure s) (map (algebraMap S.LimitAlgebraicClosure Q) (f.pull^[u] A)) ∧
      Support2 (Subfield.closure s) (map (algebraMap S.LimitAlgebraicClosure Q) (f.pull^[u] B)) := by
  have e : ∀ (s : Finset Q) (P : ArithmeticCompatibleForms Q 2), P.coeffs ⊆ s → Support2 (Subfield.closure s) P := fun s P h α => by
    by_cases z : P.coeff α = 0
    exacts [z ▸ zero_mem _, Subfield.subset_closure (h (coeff_mem_coeffs α z))]
  refine ⟨(Finset.univ.biUnion fun i => (map (algebraMap S.LimitAlgebraicClosure Q) (f.F i)).coeffs) ∪
    ((map (algebraMap S.LimitAlgebraicClosure Q) A).coeffs ∪ (map (algebraMap S.LimitAlgebraicClosure Q) B).coeffs), fun u => ?_⟩
  induction u with
  | zero => exact ⟨e _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      e _ _ (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  | succ u ih =>
    simp only [Function.iterate_succ_apply', show ∀ P, f.pull P = bind₁ f.F P from fun _ => rfl, map_bind₁]
    refine ih.imp (supportedOn_bind fun i => ?_) (supportedOn_bind fun i => ?_) <;> exact e _ _ ((Finset.subset_biUnion_of_mem
      (fun i => (map (algebraMap S.LimitAlgebraicClosure Q) (f.F i)).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_left)
theorem card_preimage_bound (hf : S.isLimitMap f) (u : S.TendsToInfinity) {baseSet6 : ℤ → ℕ → Finset hMulBound6} {fiberSet : ℤ → ℕ → hMulBound6 → Finset hMulBound6}
    (ln : ∀ j, ∀ᶠ n in hyperfilterNat, FiberStructure (applyMap (specializedSelfMap S n j)) (specializedSelfMapDegree S n j) (baseSet6 j n) (fiberSet j n))
    (P : ℕ → ℤ → ℕ → hMulBound6 → Prop) (c₀ : ℕ)
    (h0 : ∀ v j, ∀ᶠ n in hyperfilterNat, ∃ T : Finset hMulBound6, T.card ≤ c₀ * S.m n j ∧ ∀ a, P v j n a → a ∈ T)
    (h1 : ∀ v j, ∀ᶠ n in hyperfilterNat, ∀ a, P v (j + 1) n (applyMap (specializedSelfMap S n j) a) → P (v + 1) j n a) (j : ℤ) :
    S.N j {a | ∀ᶠ n in hyperfilterNat, P 0 j n (a.at n)} := by
  have key : ∀ w v j, ∃ K, ∀ᶠ n in hyperfilterNat, ∃ T : Finset hMulBound6, T.card * δ ^ w ≤ c₀ * S.m n j + K ∧ ∀ a, P v j n a → a ∈ T := by
    intro w
    induction w with
    | zero => exact fun v j => ⟨0, by simpa using h0 v j⟩
    | succ w ih =>
      intro v j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      obtain ⟨K, h⟩ := ih (v + 1) i
      refine ⟨K * δ + 2 * δ ^ 2 * δ ^ (w + 1), ?_⟩
      filter_upwards [h, ln i, h1 v i, eventually_specializedSelfMap_step S hf i] with n ⟨T, t1, t2⟩ l p ⟨e0, e1, e2, _⟩
      obtain ⟨T', s1, s2⟩ := l.card_preimage_bound T
      refine ⟨T', Nat.le_of_mul_le_mul_left ?_ e0, fun b x => s2 b fun a y => t2 a (p a (y ▸ x))⟩
      generalize specializedSelfMapDegree S n i = e at e0 e1 e2 s1
      calc _ = e * T'.card * δ ^ (w + 1) := by ring
        _ ≤ (T.card + e * (2 * δ ^ 2)) * δ ^ (w + 1) := by gcongr; exact s1.trans (by gcongr)
        _ = T.card * δ ^ w * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ ≤ (c₀ * S.m n i + e * K) * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by
          gcongr; exact t1.trans (by gcongr; exact Nat.le_mul_of_pos_left _ e0)
        _ = c₀ * (δ * S.m n i) + e * (K * δ + 2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ = _ := by rw [← e2]; ring
  intro c
  obtain ⟨K, h⟩ := key (c * (c₀ + 1)) 0 j
  obtain ⟨T, h⟩ := h.choice
  refine ⟨T, (h.and (hundred_le_lam S hf u j K)).mono fun n ⟨a, b⟩ => Nat.le_of_mul_le_mul_left (c := c₀ + 1) ?_ c₀.succ_pos,
    fun a x => (h.and x).mono fun n y => y.1.2 _ y.2⟩
  nlinarith [a.1, Nat.mul_le_mul_left (T n).card (Nat.lt_pow_self (n := c * (c₀ + 1)) S.two).le]

end SupplementaryConditions.TraceForms.U
