/- Reading edition
Gives explicitly bounded versions of the homogenized elimination theorem and the
polynomial bound for centralizer heights, with Ackermann-type constants, and assembles
related statements for schemes.
-/

import P.SpecialPoints.K.KillingMatrixAndReductionCoverBounds
import P.PureShimura.H.HomogenizedPolynomialHeightBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Matrix PureShimura2.L Filter Topology
open MvPolynomial hiding funext
open Transfer4 (Lower2)
open W (reindexRat IsBoundedAlgebraic HasBoundedRepresentative)
open scaleFactor5.SpecialPointStructure (basisChange_iff_entrywise)
theorem exists_vanishing_polynomial {bound24 : ℕ} (hHundredLe11 : PureShimuraBounds2.ScaleAtLeast65536 bound24) (hz : W.siegelKernelSpanBound) (e r w w' : ℕ) (hTLeL : PureShimuraBounds2.EffectiveStabilizerBounds.factorialStabilizerWitness e (e.factorial + 3 * e + 4)) (_ : r ≤ PureShimuraBounds2.A 1 bound24)
    (_ : w ≤ PureShimuraBounds2.A 1 bound24) (_ : w' ≤ bound24) : ∃ c : ℕ, (e ≤ bound24 → c ≤ PureShimuraBounds2.A 30 bound24) ∧ ∀ (A κ : Type) [Fintype κ] (𝓕 : ℕ → Set (A → ℂ)) (Z Ξ : Set A)
    (π : A → Fin (e + 1) → ℂ) (s : A → ℂ) (z u : A → κ → ℂ) (q : Fin (e + 1) → MvPolynomial κ ℤ) (T b : ℕ), Fintype.card κ = r → IsGradedFunctionAlgebra 𝓕 →
    IsIntegralZeroSet 𝓕 Z → extendedDegree 𝓕 Z e T → 0 < w' → (∀ i, (π · i) ∈ 𝓕 w') → s ∈ 𝓕 w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ y, s y ≠ 0 → ∀ i, z y i = s y * u y i) →
    (∀ i, (q i).totalDegree ≤ T ∧ ∀ m, |(q i).coeff m| ≤ T) → IsHomogeneouslyDense Z π → Ξ ⊆ Z → (∀ j ≤ (T + 2) ^ c, ∀ Φ : MvPolynomial _ ℂ,
      Φ.IsHomogeneous j → (∀ y ∈ Ξ, eval (π y) Φ = 0) → Φ = 0) →
    (∀ y ∈ Ξ, s y ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ IsBoundedAlgebraic b t ∧ ∀ i, IsBoundedAlgebraic b (t * u y i)) → ∃ P : MvPolynomial (Fin (e + 1)) ℂ, P ≠ 0 ∧
      P.totalDegree ≤ (T + 2) ^ c ∧ (∀ m, IsBoundedAlgebraic ((T + b + 2) ^ c : ℕ) (P.coeff m)) ∧ ∀ y ∈ Z, s y ≠ 0 → eval (fun i => aeval (u y) (q i)) P = 0 := by
  obtain ⟨c1, l1, hTLeL⟩ : ∃ c, (e ≤ bound24 → c ≤ PureShimuraBounds2.A 3 bound24) ∧ PureShimuraBounds2.EffectiveStabilizerBounds.factorialStabilizerWitness e c := ⟨_, fun _ => by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11, hTLeL⟩
  obtain ⟨K, hK, hKSpec⟩ : ∃ K : ℕ → ℕ, (∀ T, K T = T * (w + (e + 1) * (w * T) + 1) ^ e) ∧ PolynomiallyBounded K := ⟨_, fun _ => rfl, by
    repeat' first | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow⟩
  obtain ⟨c, cl, hc⟩ := PureShimuraBounds2.Setup6.exists_shifted_power_bound_of_poly (f := fun T => (w' + (w + (e + 1) * (w * T * K T)) + T + 2) ^ c1 + (e + 1) * K T +
    (K T + 1) ^ (e + 1) * ((e + 1) * (K T * ((T + 1) ^ r * T + T * T)) + (K T + 1) ^ (e + 1)))
    (by repeat' first | exact hKSpec | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow)
  replace hc := fun T : ℕ => Nat.cast_le.1 ((hc T T T.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans_eq
    (by norm_cast : _ = (((T + 2) ^ c : ℕ) : ℝ)))
  refine ⟨c, fun l => cl.trans (by
    have := l1 l
    have : K 2 ≤ PureShimuraBounds2.A 9 bound24 := by rw [hK]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11
    beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11), fun A κ _ 𝓕 Z Ξ π s z u q T b cr G ir dg hTLarge p1 p2 hStep16 transpose_mul_killingForm_comm hParam ind sub hSubAux scaleChain => ?_⟩
  clear cl l1
  subst cr
  have hk := hK T
  have km : K T ≤ K (T + b) := by rw [hK, hK]; have := Nat.le_add_right T b; gcongr
  have h1 := hc T
  have h2 := le_add_self.trans (hc (T + b))
  generalize K T = k at hk km h1
  let R := fun (μ : Fin (e + 1) → Fin (k + 1)) (s : ℂ) (z : κ → ℂ) => ∏ i, homogenizedEval T (q i) s z ^ (μ i : ℕ) * (s ^ T) ^ (k - μ i)
  have r1 : ∀ (v : _ → ℂ) s (z u : κ → ℂ), s ≠ 0 → (∀ i, z i = s * u i) →
      (∑ μ, v μ * R μ s z = 0 ↔ ∑ μ, v μ * ∏ i, aeval u (q i) ^ (μ i : ℕ) = 0) := fun v s z u s0 a => by
    have : ∀ μ, R μ s z = (∏ _ : Fin (e + 1), (s ^ T) ^ k) * ∏ i, aeval u (q i) ^ (μ i : ℕ) := fun μ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [homogenized_eval_eq_pow_mul_aeval (hParam i).1 s a, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (μ i).is_le]
    simp only [this, mul_left_comm (v _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (pow_ne_zero _ s0))
  have r2 : ∀ μ, (fun y => s y * R μ (s y) (z y)) ∈ 𝓕 (w + (e + 1) * (w * T * k)) := fun μ =>
    OrbitClosuresAndStabilizers.mul G p2 (OrbitClosuresAndStabilizers.abelianProd G Finset.univ (w := fun _ => w * T * k) fun i _ => OrbitClosuresAndStabilizers.mul G (OrbitClosuresAndStabilizers.scale2 G (homogenized_mem_weight (hParam i).1 G p2 hStep16) _)
      (OrbitClosuresAndStabilizers.scale2 G (OrbitClosuresAndStabilizers.scale2 G p2 T) _) (by rw [← mul_add, Nat.add_sub_cancel' (μ i).is_le])) (by simp)
  have hSumZeroIff : ∀ (v : _ → ℂ) y, ∑ μ, v μ * (s y * R μ (s y) (z y)) = 0 ↔ (s y ≠ 0 → ∑ μ, v μ * ∏ i, aeval (u y) (q i) ^ (μ i : ℕ) = 0) :=
    fun v y => by
      simp only [mul_left_comm (v _), ← Finset.mul_sum, mul_eq_zero, or_iff_not_imp_left]
      exact forall_congr' fun n => r1 v _ _ _ n (transpose_mul_killingForm_comm y n)
  obtain ⟨a, a0, a1⟩ := OrbitClosuresAndStabilizers.exists_common_relation_of_card_gt (dg _) (fun (_ : Unit) μ => _) (fun _ => r2) (by
    rw [Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ']
    refine ((Nat.mul_le_mul_left T (Nat.pow_le_pow_left (m := (w + (e + 1) * (w * T) + 1) * (k + 1)) (by
      nlinarith [Nat.zero_le (w * k), Nat.zero_le ((e + 1) * (w * T))]) e)).trans_eq (by rw [mul_pow, ← mul_assoc, ← hk])).trans_lt
        (Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  choose t t0 t1 t2 using fun y : {y ∈ Ξ | s y ≠ 0} => scaleChain y y.2.1 y.2.2
  obtain ⟨μ, n⟩ := Function.ne_iff.1 a0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := W.CramerKernelSpan.representativeOrZero (hz _ _ (fun y μ => R μ (t y) fun i => t y * u y i) ((e + 1) * (k * ((T + 1) ^ Fintype.card κ *
    T + T * b)) : ℕ) ((k + 1) ^ (e + 1)) (Nat.cast_nonneg _) (fun y μ => W.CramerKernelSpan.mono (W.CramerKernelSpan.abelianProd _ _ _ fun i _ => W.CramerKernelSpan.mul
      (W.CramerKernelSpan.pow (homogenized_bounded_algebraic (hParam i).1 (hParam i).2 (t1 y) (t2 y)) _) (W.CramerKernelSpan.pow (W.CramerKernelSpan.mono (W.CramerKernelSpan.pow (t1 y) T) (le_add_of_nonneg_left
        (Nat.cast_nonneg ((T + 1) ^ Fintype.card κ * T)))) _)) (by
      simp only [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (μ _).is_le]
      simp)) ((Submodule.finrank_le _).trans_eq (by simp)) a fun y => (dotProduct_comm _ _).trans
        ((r1 a _ _ _ (t0 y) fun _ => rfl).2 ((hSumZeroIff a y).1 (a1 () y (sub y.2.1)) y.2.2))) n
  obtain ⟨P, b1, b2, hPBound, hPSpec⟩ := mk (Function.ne_iff.2 ⟨μ, v0⟩)
  refine ⟨P, b1, b2.trans (le_trans (by omega) h1), fun m => (hPBound m).elim (fun e => e ▸ W.CramerKernelSpan.topPath) fun ⟨ν, e⟩ => e ▸ W.CramerKernelSpan.mono (v2 ν)
    (by
      refine le_trans ?_ (Nat.cast_le.2 h2)
      have := Nat.le_add_right T b
      have := Nat.le_add_left b T
      norm_cast
      gcongr), fun y m => (hPSpec _).symm ▸ (hSumZeroIff v y).1 (by_contra fun n => ?_)⟩
  obtain ⟨j, Φ, c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := hTLeL A 𝓕 Z π _ w' _ T G ir dg hTLarge p1 ind (OrbitClosuresAndStabilizers.trivial_of_quartic_vanish G Finset.univ v fun μ _ => r2 μ) ⟨y, m, n⟩
  exact c2 (hSubAux j (c1.trans (le_trans (by omega) h1)) Φ finiteness_branch_of_auxiliary_results fun x o => slotLabels x (sub o) ((hSumZeroIff v x).2 fun n =>
    (r1 v _ _ _ (t0 ⟨x, o, n⟩) fun _ => rfl).1 ((dotProduct_comm _ _).trans (v1 ⟨x, o, n⟩))))
theorem explicit_elimination_assembly (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (hz : W.siegelKernelSpanBound) (coordForm : ModularFormSpaceAxioms) (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.DoubleCoverWithSmallBoundary S := by
  rintro fr D bound24 hHundredLe11 hAux ⟨_, w, wl, wt⟩ ⟨c2, _, unipotentCriterion_holds⟩ ⟨finiteness_branch_of_auxiliary_results, _, hk⟩
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨G, -, hGSpec⟩ := coordForm D
  have hWPos : 0 < w := wt.1
  have hThetaMem : ∀ i, ((S.C D).θ 3 · i) ∈ modularFormSet D (D.level2 3) w := fun i => by
    have := (wt.2 1 ((S.C D).θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
    rwa [mul_one] at this
  choose cc cl hc using fun e => exists_vanishing_polynomial hHundredLe11 hz e (Fintype.card (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3))) (w + w) w (fr e).1
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11) wl
  obtain ⟨C, _, hC⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.sup2 fun e l => cl e (le_trans l hAux)
  obtain ⟨c, relativeMass, he⟩ := PureShimuraBounds2.Setup6.exists_shifted_power_bound_of_poly (f := fun T => (T + 2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ finiteness_branch_of_auxiliary_results + 2) ^ C)
    (by repeat' first | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow)
  refine ⟨c, relativeMass.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11), fun y k η V δ B B' N d i₀ i₁ q hSmall26 ho o de hm hDegreeAux dl le hq => ?_⟩
  obtain ⟨I, unipotentCriterion_holds⟩ := unipotentCriterion_holds y k η V B' hSmall26 ho o de
  replace hk := fun α N => hk y o.1 η α N ho.1 ⟨b.model.ne y o.1, ho.2.imp fun s a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have hBaseCase7 := ho.1
  obtain ⟨T, t1, t2, hEstimate13⟩ := exists_aux_bound_of_ack_estimates (Module.finrank ℚ k) B hBaseCase7
  replace he := he T _ (by positivity) t2
  replace hC := hC _ (finrank_div_le_dim (U := V) (x := y))
  have iso := equivariantBasisChanges_of_hom_det hm hDegreeAux
  have hIsoCompat := basisChange_iff_entrywise.1 iso
  have g1 : ∀ i, ((S.C D).θ 3 · i) ∈ modularFormSet D (D.level2 (3 * N ^ 2)) w := fun i =>
    ⟨(hThetaMem i).1, fun γ a => (hThetaMem i).2 γ (lo (dvd_mul_right _ _) a)⟩
  have g2 := fun i => hGSpec δ _ _ w _ iso (lo (one_dvd _)) (lo (one_dvd _)) (fun γ => exists_integral_conjugate cn lv iso hDegreeAux) (hThetaMem i)
  generalize (S.C D).θ 3 = θ at unipotentCriterion_holds hk g1 g2 ⊢
  obtain ⟨P, p1, p2, hStep16, transpose_mul_killingForm_comm⟩ := hc _ _ _ (modularFormSet D (D.level2 (3 * N ^ 2))) (D.subspaceSlice V y) {x ∈ D.subspaceSlice V y | ∃ α N', D.Hom D α ∧ Lower2 N' α ∧
      Real.log N' ≤ ((T + (T + 2) ^ C + 2) ^ c2 : ℕ) ∧ x = reindexRat α y} (fun x => θ x ∘ I) _
    (fun x => Sum.elim (fun i => θ x i * (θ (reindexRat δ x) i₁ / D.idx5 (SubdataAndModularForms.hMem8 δ) x ^ w)) fun i => θ x i₀ * (θ (reindexRat δ x) i / D.idx5 (SubdataAndModularForms.hMem8 δ) x ^ w))
    (fun x => Sum.elim (Siegel2.F.embed2 θ i₀ x) (Siegel2.F.embed2 θ i₁ (reindexRat δ x))) q T (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ finiteness_branch_of_auxiliary_results) rfl (G _)
    ⟨⟨y, o.1, (sub_self y).symm ▸ zero_mem _⟩, fun _ _ f a g a' => (overflow_le_bucket_capacity D V y o).2.2.2.2.2.2.2.1 f g a.1.1 a'.1.1⟩
    (mono17 dl dvd_rfl (by omega)) hWPos (fun i => g1 _) (OrbitClosuresAndStabilizers.mul (G _) (g1 i₀) (g2 i₁) rfl)
    (Sum.forall.2 ⟨fun i => OrbitClosuresAndStabilizers.mul (G _) (g1 i) (g2 i₁) rfl, fun i => OrbitClosuresAndStabilizers.mul (G _) (g1 i₀) (g2 i) rfl⟩) (fun x n => by
      have n1 := left_ne_zero_of_mul n
      have neg_one_zpow_mul_self3 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Siegel2.F.embed2] <;> field_simp)
    (fun i => ⟨(hq i).1.trans (by omega), fun m => ((hq i).2 m).trans (by omega)⟩)
    (fun j Φ a z => unipotentCriterion_holds j Φ a fun α _ _ _ _ m => z _ m) (Set.sep_subset _ _) (fun j l Φ a z => unipotentCriterion_holds j Φ a fun α N' u v s m =>
      z _ ⟨m, α, N', u, v, s.trans (by
        have : (B' : ℝ) ≤ B := Nat.cast_le.2 (by omega)
        have : (j : ℝ) ≤ _ := Nat.cast_le.2 (l.trans (hC T))
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _), rfl⟩) (by
      rintro _ ⟨m, α, N', u, v, s, rfl⟩ n
      have n1 := left_ne_zero_of_mul n
      have neg_one_zpow_mul_self3 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      obtain ⟨-, s1, a0, a1⟩ := hk α N' u v
      obtain ⟨-, s2, hProductBound, b1⟩ := hk (δ * α) (N * N') (basisChange_iff_entrywise.2 (ratMatrixToReal_mul δ α ▸ EntrywiseAnalyticAt.G.hasFamilySizeWithAdvice.mul hIsoCompat (basisChange_iff_entrywise.1 (equivariantBasisChanges_of_hom_det u v)))).2.2 (by
        obtain ⟨x0, x1, A, B, a, b⟩ := hDegreeAux
        obtain ⟨leftFactor, rightFactor, A', B', a', b'⟩ := v
        have z : ∀ A B : SquareMatrix D.n ℤ, Transfer4.queryKey (A * B) = Transfer4.queryKey A * Transfer4.queryKey B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
        exact ⟨Nat.mul_pos x0 leftFactor, det_mul δ α ▸ mul_ne_zero x1 rightFactor, A * A', B' * B,
          by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul],
          by rw [z, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩)
      rw [show reindexRat (δ * α) y = reindexRat δ (reindexRat α y) from (congrArg (· *ᵥ y) (ratMatrixToReal_mul δ α)).trans (mulVec_mulVec _ _ _).symm, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 hDegreeAux.1.ne') (Nat.cast_ne_zero.2 v.1.ne')] at b1
      have k := fun i j => W.CramerKernelSpan.mono (B' := (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ finiteness_branch_of_auxiliary_results : ℕ)) (W.CramerKernelSpan.mul (a1 i) (b1 j)) (by
        have := Real.log_natCast_nonneg N
        have := Real.log_natCast_nonneg N'
        have := (Real.log_le_self N.cast_nonneg).trans (Nat.cast_le.2 (by omega : N ≤ T))
        have : η ≤ T := le_trans (by linarith [(Module.finrank ℚ k).cast_nonneg (α := ℝ), B.cast_nonneg (α := ℝ)]) t1
        generalize (T + (T + 2) ^ C + 2) ^ c2 = Λ at s
        push_cast
        rw [two_mul]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _))
      refine ⟨_, mul_ne_zero (mul_ne_zero a0 n1) (mul_ne_zero hProductBound neg_one_zpow_mul_self3), k i₀ i₁, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
      · convert k i i₁ using 1
        simp only [Sum.elim_inl, Siegel2.F.embed2]; field_simp
      · convert k i₀ i using 1
        simp only [Sum.elim_inr, Siegel2.F.embed2]; field_simp)
  exact ⟨P, p1, (Nat.cast_le.2 (p2.trans ((hC T).trans (Nat.pow_le_pow_left (by omega) C)))).trans he,
    fun m => W.CramerKernelSpan.mono (hStep16 m) ((Nat.cast_le.2 (hC _)).trans he), fun x m n n' => transpose_mul_killingForm_comm x m (mul_ne_zero n (div_ne_zero n'
      (pow_ne_zero _ (complex_map_eq_real_map_ofReal δ ▸ (scaleFactor5.K.spliceComm cn hIsoCompat m.1).1))))⟩
theorem explicit_lie_center_height_bound {bound24 : ℕ} (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) {D : Datum2} (hDist7 : PureShimuraBounds2.EffectiveStabilizerBounds.hzPrimeBound D bound24) : ∃ f, PolynomiallyBounded f ∧ f 2 ≤ PureShimuraBounds2.A 9 bound24 ∧
    ∀ U y (B T : ℕ), D.TorsionMatrixCompatibility U y → D.PrimePowerOrbitLocalSpec U B → B ≤ T → ∃ N ≤ f T, D.PrimePowerOrbitLocalSpec (D.lieCenter U) N := by
  have hHundredLe11 := hDist7.hundred_le_lam
  have : bound24 ≤ bound24 := le_rfl
  obtain ⟨c, PP, re, -, hReductionSpec, -⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.reduce2 hDist7.red
  obtain ⟨a, _, ha⟩ := hDist7.scaleChain
  refine ⟨fun T => ((bound24 * T ^ 2 + 2) ^ a + 2) ^ a, by
    repeat' first | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow, by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11, fun U y B T o de le => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ
  have o' := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1
  refine ((ha (D.lieCenter _) _ ((ha _ _ (LinearGroup.HeightBoundedSubspaces.mono (hReductionSpec P hP _ _ B hr o' (PrimeFiltrationFamily.projection_level_map_aut g de)).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left le 2)))).2 ⊥ (show (⊥ : RationalSubspace D.n) ≤ _ from bot_le)).2).1 _ (overflow_le_bucket_capacity D _ _ o').2.2.2.1).imp fun N h => ⟨h.1, ?_⟩
  have := PrimeFiltrationFamily.projection_level_map_aut (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem hγ)) h.2
  rwa [← lie_center_map_aut g, ← Submodule.map_comp, ← mulVecLin_mul, show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products γ).2, mulVecLin_one,
    Submodule.map_id] at this
theorem explicit_local_expansion_assembly (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (intervalProjection2 : LevelSubgroupEtaleReduction) (S : Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.combinedStabilizerBound S := by
  classical
  rintro fr D bound24 hDist7 ⟨_, -⟩ ⟨c1, _, dg⟩ ⟨slotLabels, _, sl⟩ ⟨degreeConst, _, hDegreeBound⟩
  have hHundredLe11 := hDist7.hundred_le_lam
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨f, pf, _, hFSpec⟩ := explicit_lie_center_height_bound lv overflow_le_bucket_capacity map_arithmeticAction2 hDist7
  obtain ⟨c2, _, el⟩ := hDist7.uniform_point_stabilizer_bound
  obtain ⟨cc, cl, lo⟩ : ∃ cc : ℕ → ℕ, (∀ e ≤ bound24, cc e ≤ PureShimuraBounds2.A 1 bound24) ∧ ∀ e, PureShimuraBounds2.EffectiveStabilizerBounds.shiftedStabilizerWitness e (cc e) :=
    ⟨fun e => e + 4, fun e _ => by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11, fun e => (fr e).2.2.1⟩
  obtain ⟨boundConst, _, hC⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.sup2 fun e l => cl e (le_trans l hDist7.sz.1)
  obtain ⟨scaleConst, _, hs⟩ : ∃ c ≤ PureShimuraBounds2.A 1 bound24, PureShimuraBounds2.EffectiveStabilizerBounds.dimensionShiftWitness ((S.C D).r 3) c := ⟨_, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11, (fr _).2.2.2.1⟩
  obtain ⟨β, hβ, pβ⟩ : ∃ β : ℕ → ℕ, (∀ T, β T = f T + (T + 2) ^ c2 + (T + 3 * ((T + 2) ^ c2) ^ 2 + 2) ^ c1 + 2) ∧ PolynomiallyBounded β :=
    ⟨_, fun _ => rfl, by repeat' first | exact pf | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow⟩
  have : β 2 ≤ PureShimuraBounds2.A 15 bound24 := by rw [hβ]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11
  obtain ⟨c, relativeMass, he⟩ := PureShimuraBounds2.Setup6.exists_shifted_power_bound_of_poly (f := fun T => (T + 2) ^ degreeConst + 2 * ((T + 2) ^ degreeConst + ((T + β T + 2) ^ slotLabels + ((T + β T + 2) ^ slotLabels + 2) ^ boundConst) + 2) ^ scaleConst)
    (by repeat' first | exact pβ | exact .id2 | exact .constantLift _ | apply PolynomiallyBounded.add | apply PolynomiallyBounded.mul | apply PolynomiallyBounded.pow)
  refine ⟨c, relativeMass.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hHundredLe11 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hHundredLe11 | apply PureShimuraBounds2.Setup6.segmentProfile hHundredLe11 | apply PureShimuraBounds2.Setup6.scale2 hHundredLe11 | apply PureShimuraBounds2.Setup6.toPoint2 hHundredLe11), fun y k η U t x B hSmall26 hh hU de hMatrix m p hB => ?_⟩
  have hBaseCase7 := hh.1
  obtain ⟨T, t1, t2, hEstimate13⟩ := exists_aux_bound_of_ack_estimates (Module.finrank ℚ k) B hBaseCase7
  replace he := he T _ (by positivity) t2
  have hBLeT : B ≤ T := by omega
  obtain ⟨k', hKPrimeSpec, hKAddTwo, hLower, hFirstTerm⟩ := hDegreeBound y k U t x B hSmall26 hU de m p hB
  replace hKAddTwo := hKAddTwo.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hEstimate13 2) degreeConst)
  obtain ⟨B', b1, b2⟩ := hFSpec U y B T hU.1 de hBLeT
  obtain ⟨δ, N, n1, neg_one_zpow_mul_self3, hNSpec, hDeltaBound, hDeltaSpec⟩ := (el x m.1 t B (LinearGroup.EffectiveHeightBounds4.ad_mulVec_centralizer_eq_zero p)).2 hB
  replace n1 := n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hBLeT 2) c2)
  have hYSpec := (overflow_le_bucket_capacity D U y hU.1).2.2.2.1
  obtain ⟨hXSpec, e⟩ := (energyBounds D _ y hYSpec).1 x m
  have iso := equivariantBasisChanges_of_hom_det neg_one_zpow_mul_self3 hNSpec
  have fx := reindex_fixed_of_kernel_fixed (fun b => (hDeltaSpec b).2) (LinearGroup.EffectiveHeightBounds4.ad_mulVec_centralizer_eq_zero p)
  obtain ⟨i₀, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne x m.1)
  have := intervalProjection2 D 3 _ _ _ three_pos dvd_rfl b _ x δ i₀ hXSpec iso fx (Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 (by
      refine Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ D.lieCenter U, a *ᵥ v ∈ D.lieCenter U) (by rintro _ rfl; exact hYSpec.2.1 _ p.1)
        (fun r v a => ?_) (fun _ _ _ _ a a' v s => by rw [add_mulVec]; exact add_mem (a v s) (a' v s))
        (fun _ _ _ _ a a' v s => by rw [← mulVec_mulVec]; exact a _ (a' v s)) hDeltaBound
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ a)) (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2
        ((isUnit_iff_isUnit_det _).2 hNSpec.2.1.isUnit)) _).finrank_eq.le)
    (fun a s z => p.2 a s (by rw [ad_mul_vec_antisymm, (hDeltaSpec a).1 z, neg_zero])) n
  rw [e, lie_domain_eq_of_admissible m] at this
  obtain ⟨I, hI⟩ := this
  have hThetaTendsto : ∀ i, Tendsto ((S.C D).θ 3 · i) (𝓝[D.X] x) _ := fun i => ((ho D).2.1 _ (b.holomorphic i).1).1 x m.1
  have le : 𝓝[D.subspaceSlice (D.lieCenter U) y] x ≤ 𝓝[D.X] x := nhdsWithin_mono _ (Set.sep_subset _ _)
  have hReindexTendsto : Tendsto (reindexRat δ) (𝓝[D.X] x) (𝓝[D.X] (reindexRat δ x)) :=
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin neg_one_zpow_mul_self3.2
  rw [fx] at hReindexTendsto
  have x1 : ∀ i μ, |(X i : MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ).coeff μ| ≤ 1 := fun i μ => by
    rw [X, coeff_monomial]; split_ifs <;> simp
  have hTwoLeBeta : 2 ≤ β T := hβ T ▸ le_add_self
  obtain ⟨s, s0, s1, s2⟩ := hs k' (Siegel2.F.embed2 ((S.C D).θ 3) i₀ x) ((T + β T + 2) ^ slotLabels + ((T + β T + 2) ^ slotLabels + 2) ^ boundConst : ℕ) hLower.2.1
    (Nat.cast_nonneg _) fun j => ⟨hLower.2.2.2 j i₀, by
      obtain ⟨P, p1, p2, hStep16, transpose_mul_killingForm_comm⟩ := sl y k η _ δ (β T) B' N _ i₀ i₀ (fun i => (_root_.finSuccEquiv _ i).elim (X (.inl j)) fun l =>
        X (.inl (I l)) - X (.inr (I l))) hSmall26 hh hYSpec b2 neg_one_zpow_mul_self3 hNSpec (dg y U B _ hU.1 de hMatrix (by have := hNSpec.1; positivity) (dvd_mul_right _ _))
        (by rw [hβ]; refine le_add_right ?_; gcongr) fun i => by
          cases _root_.finSuccEquiv _ i with
          | none => exact ⟨(totalDegree_X _).trans_le (by omega), fun μ => (x1 _ μ).trans (by omega)⟩
          | some l => exact ⟨(totalDegree_sub _ _).trans (by simp only [totalDegree_X]; omega), fun μ => by
              rw [Option.elim, coeff_sub]; exact (abs_sub _ _).trans ((add_le_add (x1 _ μ) (x1 _ μ)).trans (by omega))⟩
      have ξ : (Module.finrank ℚ k + η + β T + 2) ^ slotLabels ≤ ((T + β T + 2) ^ slotLabels : ℕ) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [B.cast_nonneg (α := ℝ)]) _
      refine (lo _ _ _ (fun z => Siegel2.F.embed2 ((S.C D).θ 3) i₀ z j) _ _ _ _ (rename (_root_.finSuccEquiv _) P) (((hThetaTendsto j).div (hThetaTendsto i₀) n).mono_left le)
        hI ((map_ne_zero_iff _ (rename_injective _ (_root_.finSuccEquiv _).injective)).2 p1) ((totalDegree_rename_le _ _).trans
          (Nat.cast_le.1 (p2.trans ξ))) (Nat.cast_nonneg _) (fun μ => ?_) ?_).imp fun d a => ⟨a.1, fun v u => W.CramerKernelSpan.mono (a.2 v u) (by
            exact_mod_cast Nat.add_le_add_left (hC _ finrank_div_le_dim _) _)⟩
      · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (_root_.finSuccEquiv _).surjective μ
        exact (coeff_rename_mapDomain _ (_root_.finSuccEquiv _).injective P μ).symm ▸ W.CramerKernelSpan.mono (hStep16 μ) ξ
      · filter_upwards [self_mem_nhdsWithin, le ((hThetaTendsto i₀).eventually_ne n), le (((hThetaTendsto i₀).comp hReindexTendsto).eventually_ne n)] with z u v w
        rw [eval_rename, ← transpose_mul_killingForm_comm z u v w]
        exact congrArg (eval · P) (funext fun i => by rw [Function.comp_apply]; cases _root_.finSuccEquiv _ i <;> simp)⟩
  refine ⟨k', hKPrimeSpec, (Nat.cast_le.2 (hKAddTwo.trans le_self_add)).trans he, hLower, ⟨by positivity, s / (S.C D).θ 3 x i₀,
    div_ne_zero (Nat.cast_ne_zero.2 s0.ne') n, fun i => ?_⟩, hFirstTerm⟩
  rw [div_mul_comm, mul_comm]
  refine ⟨mul_mem (natCast_mem _ s) (hLower.2.2.2 i i₀), (s2 i).1, fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.2 s0)).1 s1) ((s2 i).2 σ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul]
  refine Real.exp_le_exp.2 (le_trans ?_ ((Nat.cast_le.2 le_add_self).trans he))
  norm_cast
  gcongr
end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
