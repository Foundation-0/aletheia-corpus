/- Reading edition
Builds weighted kernel test polynomials from sampled evaluations, proves their
homogeneity, absence of common zeros and block size bounds, and assembles a computable
bound.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.B.BlockPolynomialSizeAndMacaulay
import P.Varieties.S.SpecializationAndBaseChangeLemmas
import P.Hypersurfaces.A.AlgebraicSizeArithmeticAndRoots
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta
open Fintype (card)
namespace ProjectiveVarieties2.E
namespace KernelTestPolynomials
open SpecializedFormCriteria (specializeForm2 withJacobianMinors2 infinitesimalAction3)
attribute [local irreducible] multiDegreeSupport
variable {s N d e : ℕ} (c : ℕ) (ζ : Fin e → CoordIndex s N → Fin (d + 1))
def variableDegreeWeight (d : ℕ) : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N) → ℕ := Sum.elim (fun _ => d) fun _ => c * (d - 1)
section
variable {A B : Type} [CommRing A] [CommRing B] (F : MultiForm s N A)
def evaluationMatrix4 : Matrix (Fin N × Fin N) (Fin e) A := .of fun r t => eval (fun q => ((ζ t q : ℕ) : A)) (infinitesimalAction3 F r)
def certificateSignMatrix := withJacobianMinors2 c fun t => specializeForm2 F fun q => ((ζ t q : ℕ) : A)
theorem map_macaulay_data (ψ : A →+* B) : evaluationMatrix4 ζ (map ψ F) = (evaluationMatrix4 ζ F).map ψ ∧ ∀ n, macaulayMatrix (certificateSignMatrix c ζ (map ψ F)) n e = (macaulayMatrix (certificateSignMatrix c ζ F) n e).map ψ := by
  have z : ∀ t, (ψ ∘ fun q => ((ζ t q : ℕ) : A)) = fun q => ((ζ t q : ℕ) : B) := fun t => funext fun q => map_natCast ψ _
  refine ⟨Matrix.ext fun r t => ?_, fun n => Matrix.ext fun α p => ?_⟩
  · rw [Matrix.map_apply, evaluationMatrix4, evaluationMatrix4, Matrix.of_apply, Matrix.of_apply, ← SpecializedFormCriteria.eval_map_derivation_form, z]
  · simp only [Matrix.map_apply, macaulayMatrix, Matrix.of_apply, certificateSignMatrix, ← coeff_map, map_mul, map_monomial, map_one, SpecializedFormCriteria.map_augmented_family, SpecializedFormCriteria.map_specialize2, z]
variable {F}
theorem hom (o : DirectionsIncluded) (h : IsMultihomogeneous d F) (j) : (certificateSignMatrix c ζ F j).IsHomogeneous (variableDegreeWeight c d j) := by
  have a : ∀ z, (specializeForm2 F z).IsHomogeneous d := fun z => (mem_homogeneousSubmodule d _).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
    (mem_homogeneousSubmodule d _).2 (((o.components3 s N d).2 A F h).1 β)) (SpecializedFormCriteria.specialize_mem_span h z))
  obtain j | j := j
  · rw [certificateSignMatrix, withJacobianMinors2, variableDegreeWeight, Sum.elim_inl, Sum.elim_inl]
    exact a _
  · rw [certificateSignMatrix, withJacobianMinors2, variableDegreeWeight, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c (fun _ => a _) _ _
end
section
variable {k : Type} [Field k] {F : MultiForm s N k} (hGenData : ExtendedGridPoint) (hSurj26 : ζ.Surjective) (hfNe2 : (d.factorial : k) ≠ 0) (h : IsMultihomogeneous d F)
include hGenData hSurj26 hfNe2 h
theorem eq_zero_of_evaluation_kernel {I : _} (n : (jacobianCoeffMatrix I F).det ≠ 0) (y : Fin N × Fin N → k) (z : ∀ t, ∑ r, evaluationMatrix4 ζ F r t * y r = 0) : y = 0 := by
  have e : matrixAction2 (.of fun i j => y (i, j)) F = ∑ r : Fin N × Fin N, C (y r) * infinitesimalAction3 F r := by
    simp only [matrixAction2, infinitesimalAction3, Finset.mul_sum, ← Fintype.sum_prod_type', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have q := (hGenData s N d k _ hfNe2 (isMultihomogeneous_action h (.of fun i j => y (i, j)))).1 (hSurj26.forall.2 fun t => by
    simp only [e, map_sum, map_mul, eval_C, mul_comm (y _)]
    exact z t)
  exact Matrix.eq_zero_of_mulVec_eq_zero n (funext fun r => (ActionLemmas2.co (.of fun i j => y (i, j)) F I r).symm.trans (by rw [q]; rfl))
theorem no_common_zero_of_rank (r : MinorsNonvanishing c (components3 d F)) (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K) : ¬ On2 (gen (certificateSignMatrix c ζ F)) φ x := fun o => by
  have a : ∀ β, components3 d F β ∈ Submodule.span k (Set.range fun t => specializeForm2 F fun q => ((ζ t q : ℕ) : k)) := fun β =>
    Submodule.span_mono (Set.range_subset_iff.2 (hSurj26.forall.2 fun t => Set.mem_range.2 ⟨t, by rw [specializeForm, specializeForm2]⟩)) ((hGenData s N d k F hfNe2 h).2 β)
  choose w hw using fun β => (Submodule.mem_span_range_iff_exists_fun k).1 (a β)
  have m : ∀ j, certificateSignMatrix c ζ F j ∈ gen (certificateSignMatrix c ζ F) := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ι, κ, n⟩ := r K φ x ⟨o.1, fun f hf => o.2 f ((Ideal.span_le.2 (Set.range_subset_iff.2 fun β => hw β ▸
    sum_mem fun t _ => Submodule.smul_of_tower_mem _ _ (m (.inl t))) : _ ≤ gen (certificateSignMatrix c ζ F)) hf)⟩
  have := SpecializedFormCriteria.det_mul_mem_of_minors_mem (gen (certificateSignMatrix c ζ F)) (fun a t => C (w (ι a) t)) (fun t b => pderiv (κ b) (specializeForm2 F fun q => ((ζ t q : ℕ) : k))) fun ι => m (.inr (ι, κ))
  simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
  exact n (o.2 _ this)
end
theorem entries_bounded_by_certificate {K : Type} [Field K] {F : MultiForm s N K} {b u : ℕ} {T : ℝ} (t : 2 ≤ T) (h : BoundedPoly b T u F) (u1 : 1 ≤ u) (a1 : card (CoordIndex s N) ≤ u) (a2 : c ≤ u) (a3 : c.factorial ≤ u)
    (hDLe25 : d ≤ u) (hSLe17 : s + 1 ≤ u) (hELe18 : e ≤ u) : (∀ r j, BoundedAlgebraicNumber b T (24 * u ^ 4) (evaluationMatrix4 ζ F r j)) ∧ ∀ α p, BoundedAlgebraicNumber b T (24 * u ^ 4) (macaulayMatrix (certificateSignMatrix c ζ F) (fun j => e - variableDegreeWeight c d j) e α p) := by
  obtain ⟨p1, p2, hPOne, hPTwo⟩ := polynomial_bound_arith u1 a1 a2 a3
  have z : ∀ j q, BoundedAlgebraicNumber b T u ((ζ j q : ℕ) : K) := fun j q => BoundedAlgebraicNumber.natCast_bounded t ((ζ j q).is_le.trans hDLe25)
  have l := fun j => h.sub2 t (m := u) (G := fun q => if q.1 = 0 then X q.2 else C ((ζ j q : ℕ) : K)) fun q => by
    split_ifs
    exacts [BoundedPoly.X t _ u1, BoundedPoly.boundedPoly_monomial (α := 0) (fun _ => Nat.zero_le _) (z j q)]
  have l' : ∀ j, BoundedPoly b T (11 * u ^ 4) (certificateSignMatrix c ζ F j) := Sum.forall.2 ⟨fun j => (l j).up t p2, fun j => (BoundedPoly.det t fun i m => (l (j.1 i)).shiftDerivation t (j.2 m)).up t hPOne⟩
  exact ⟨fun r j => ((BoundedPoly.sum2 t (m := u) (((Fintype.card_fin _).trans_le hSLe17).trans Nat.lt_two_pow_self.le) fun i => (BoundedPoly.X t _ u1).mul (h.shiftDerivation t _)).ev t (z j)).up t hPTwo,
    fun α p => (((BoundedPoly.boundedPoly_monomial (k := u) (fun v => (antidiag_coeff_le_degree p.2 v).trans ((Nat.sub_le _ _).trans hELe18)) (BoundedAlgebraicNumber.one2 t)).mul (l' p.1)).coeff_eq4 t _).up t (by omega)⟩
theorem exists_computable_size_bound (k : ArithmeticComputability2) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : ∃ c, Computable c ∧ ∀ σ, ∃ e u p m, e = f (σ * σ + σ) + (σ + 1) ^ (σ * σ + σ) + (σ * σ + σ) ∧
    u = e + σ.factorial ∧ p = (e + 1) ^ σ ∧ m = e + e + p + (e + p * p) * p ∧ c σ = g m * (1 + 1) + (0 + (u * (24 * u ^ 4) + 1)) + 1 + (e + e + 1 + m * m + m * m) := by
  have add := fun {f g} a b => ((k f g).2 a b).1
  have mul := fun {f g} a b => ((k f g).2 a b).2.1
  have pow := fun {f g} a b => ((k f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have n := @Computable.const ℕ ℕ _ _
  have a := add (mul i i) i
  have e := add (add (hf.comp a) (pow (add i (n 1)) a)) a
  have u := add e ((k _ _).2 i i).2.2.2
  have p := pow (add e (n 1)) i
  have m := add (add (add e e) p) (mul (add e (mul p p)) p)
  exact ⟨_, add (add (add (mul (hg.comp m) (n (1 + 1))) (add (n 0) (add (mul u (mul (n 24) (pow u (n 4)))) (n 1)))) (n 1))
    (add (add (add (add e e) (n 1)) (mul m m)) (mul m m)), fun σ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
end KernelTestPolynomials
open KernelTestPolynomials in
theorem computable_kernel_bound : DirectionsIncluded → ArithmeticToolkit → EffectiveProjectiveNullstellensatz → BoundedRightInverse → ExtendedGridPoint → IntegralJacobianEncoding := by
  rintro o hOptionElim ⟨f, hf, hfSpec⟩ ⟨g, hg, hSubspaceBounds⟩ hGenData
  obtain ⟨C₀, hC, k⟩ := exists_computable_size_bound hOptionElim.addClosure hf hg
  refine ⟨C₀, hC, fun σ s N n d a b K _ _ F sz _ hSz M H M0 H1 sF go => ?_⟩
  obtain ⟨e, u, p, m, he, hu, hp, hm, hc⟩ := k σ
  have cN : N - (n + 1) ≤ σ := by omega
  generalize N - (n + 1) = c at go cN ⊢
  generalize C₀ σ = C' at hc ⊢
  have v1 : card (CoordIndex s N) ≤ σ * σ + σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← add_one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v2 : (d + 1) ^ card (CoordIndex s N) ≤ (σ + 1) ^ (σ * σ + σ) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) v1)
  have v3 : 0 < (σ + 1) ^ (σ * σ + σ) := by positivity
  have hFactLe : c.factorial ≤ σ.factorial := Nat.factorial_le cN
  have hDegBound : ∀ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), variableDegreeWeight c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul cN (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have hCardLe2 : ∀ x ≤ e, card (DegreeMonomial N x) ≤ p := fun x a => (card_le_of_bounded_exponents _ fun α h => antidiag_coeff_le_degree ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have hSuppLe : ∀ α ∈ F.support, ∀ v, α v ≤ d := fun α h v =>
    (Finset.single_le_sum (f := fun i => α (v.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)).trans_eq (ActionLemmas2.mem_multiDegreeSupport_iff.1 (hSz.isMultihomogeneous_action h) v.1)
  have hTrans := (card_le_of_bounded_exponents _ hSuppLe).trans v2
  have hCardLe : card (Fin N × Fin N) + card (Fin e) ≤ m := by
    have : N * N ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hCardSigmaLe : card (DegreeMonomial N e) + card (Σ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), DegreeMonomial N (e - variableDegreeWeight c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((hCardLe2 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hCardLe2 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add le_rfl (Nat.mul_le_mul (v6 _ (by omega) _ cN) (v6 _ (by omega) _ cN))
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := CoordIndex s N → Fin (d + 1)) (β := Fin e) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨ζ, hSurj26⟩ : ∃ ζ : Fin e → CoordIndex s N → Fin (d + 1), ζ.Surjective := ⟨_, Function.invFun_surjective ε.injective⟩
  obtain ⟨t, β, hTSize, hBetaSize, ex⟩ := base_proof (u := u) H1 (by omega) (by omega) (fun α h v => (hSuppLe α h v).trans (by omega)) sF
  obtain ⟨s1, s2⟩ := entries_bounded_by_certificate c ζ t ex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have un : ∀ O : ValuationSubring K, O.valuation ((M * d.factorial : ℕ) : K) = 1 → O.valuation (M : K) = 1 ∧ (d.factorial : IsLocalRing.ResidueField O) ≠ 0 := fun O h => by
    have q : IsUnit ((M : O) * (d.factorial : O)) := (O.valuation_eq_one_iff _).2 (by simpa using h)
    exact ⟨by simpa using (O.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left q), by simpa using ((isUnit_of_mul_isUnit_right q).map (IsLocalRing.residue O)).ne_zero⟩
  have mu : ∀ (O : ValuationSubring K) (F₀ : MultiForm s N O), map O.subtype F₀ = F → IsMultihomogeneous d (map (IsLocalRing.residue O) F₀) := fun O F₀ q =>
    (support_map_subset _ _).trans ((support_map_of_injective F₀ O.subtype_injective).ge.trans (q ▸ hSz.isMultihomogeneous_action :))
  have T1 : 1 ≤ ((2 * H) ^ u) ^ (24 * u ^ 4) := one_le_pow₀ (by linarith)
  have hMPos := Nat.mul_pos M0 d.factorial_pos
  obtain ⟨B₁, e1, r1⟩ := hSubspaceBounds m _ _ K (evaluationMatrix4 ζ F) _ _ hCardLe hMPos T1 (fun i j => (s1 i j).size hTSize hBetaSize) fun O h => by
    obtain ⟨F₀, q, -, I, n⟩ := go O (un O h).1
    rw [← q, (map_macaulay_data c ζ F₀ _).1]
    refine exists_unit_minor_of_residue_injective O _ ?_
    rw [← (map_macaulay_data c ζ F₀ _).1]
    refine eq_zero_of_evaluation_kernel ζ hGenData hSurj26 (un O h).2 (mu O F₀ q) (I := I) ?_
    rw [((o.linearSubst4 s N O F₀).2.2.2.2.2.1 _ _).2.2.1]
    exact (RingHom.map_det _ _).symm.trans_ne (n.map (IsLocalRing.residue O)).ne_zero
  obtain ⟨B₂, e2, r2⟩ := hSubspaceBounds m _ _ K (macaulayMatrix (certificateSignMatrix c ζ F) (fun j => e - variableDegreeWeight c d j) e) _ _ hCardSigmaLe hMPos T1 (fun i j => (s2 i j).size hTSize hBetaSize) fun O h => by
    obtain ⟨F₀, q, rk, -⟩ := go O (un O h).1
    rw [← q, (map_macaulay_data c ζ F₀ _).2]
    refine exists_unit_minor_of_residue_injective O _ ?_
    rw [← (map_macaulay_data c ζ F₀ _).2]
    have hm := hom c ζ o (mu O F₀ q)
    obtain ⟨⟨τ, -, hτ⟩, -⟩ := o.components3 s N d
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    rw [show quarterMin (IsLocalRing.residue O) (components3 d F₀) = components3 d (map (IsLocalRing.residue O) F₀) from funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [quarterMin, hτ, coeff_map, coeff_map, hτ]] at rk
    exact eq_zero_of_monomials_generated _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (hfSpec _ N (by omega) _ _ _ _ (fun j => ⟨hm j, hDegBound j⟩) (no_common_zero_of_rank c ζ hGenData hSurj26 (un O h).2 (mu O F₀ q) rk) e (by omega) _
      (isHomogeneous_monomial _ (mem_finsuppAntidiag_iff_degree3.1 α.2))) e (isHomogeneous_monomial _ (mem_finsuppAntidiag_iff_degree3.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, hY, y2⟩ := exists_fin_enumeration (c := C') (Sum.elim (Sum.elim (fun α : F.support => F.coeff α) fun i : Fin (d + 1) => ((i : ℕ) : K))
    (Sum.elim (Function.uncurry B₁) (Function.uncurry B₂))) (by
      have x1 := Nat.mul_le_mul (le_add_self.trans hCardLe) (le_self_add.trans hCardLe)
      have hMulLe := Nat.mul_le_mul (le_add_self.trans hCardSigmaLe) (le_self_add.trans hCardSigmaLe)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin (d + 1)]
      omega)
  refine ⟨e, by omega, y, ⟨fun α => or_iff_not_imp_left.2 fun q => hY (.inl (.inl ⟨α, mem_support_iff.2 q⟩)), fun t q => ((ζ t q : ℕ) : K), fun r t => B₁ t r,
    fun t => ⟨fun q => .inr (hY (.inl (.inr (ζ t q)))), fun r => .inr (hY (.inr (.inl (t, r))))⟩, SpecializedFormCriteria.reconstruction_iff_dual_basis.2 fun r r' => ?_, fun l => ⟨_, fun j => ⟨(isHomogeneous_sum_monomial _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (coeff_sum_monomial_mem _ γ).imp_right fun ⟨β, q⟩ => q ▸ hY (.inr (.inr (⟨j, β⟩, _)))⟩, X_pow_eq_monomial.trans (monomial_eq_sum_of_right_inverse _ _ (fun j => ⟨hom c ζ o hSz.isMultihomogeneous_action j,
        Nat.sub_add_cancel ((hDegBound j).trans (by omega))⟩) e2 ⟨.single l e, mem_finsuppAntidiag_iff_degree3.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun i => ?_⟩
  · simpa only [Matrix.mul_apply, Matrix.one_apply, evaluationMatrix4, Matrix.of_apply, mul_comm, eq_comm] using congrFun (congrFun e1 r') r
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  generalize |(discr K : ℝ)| = D at r1 r2 D1 ⊢
  have hOneLeHD := one_le_mul_of_one_le_of_one_le H1 D1
  have G2 := one_le_mul_of_one_le_of_one_le T1 D1
  have hHLe := le_mul_of_one_le_right (zero_le_one.trans H1) D1
  have hDLe := le_mul_of_one_le_left (zero_le_one.trans D1) H1
  have R : 1 ≤ finrank ℚ K := finrank_pos
  have l1 : ((2 * H) ^ u) ^ (24 * u ^ 4) * D ≤ rowSchedule (0 + (u * (24 * u ^ 4) + 1)) (finrank ℚ K) (H * D) := by
    refine le_trans ?_ (hOptionElim.heightBound19 0 0 _ 0 _ _ 0 R hOneLeHD).2.2.2.2.1
    rw [rowSchedule, pow_zero, pow_one, ← pow_mul, pow_succ (2 * (H * D))]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith) (by positivity)
  have hChain := (((hOptionElim.heightBound19 (g m) _ _ _ 0 _ _ R G2).2.2.1 le_rfl le_rfl l1).trans ((hOptionElim.heightBound19 (g m) _ _ _ 1 _ 0 R hOneLeHD).2.2.2.2.2.2.1 (one_mul _).ge).1).trans
    ((hOptionElim.heightBound19 _ C' _ _ 0 _ _ R hOneLeHD).2.2.1 (by omega) le_rfl le_rfl)
  have hChainT := ((le_mul_of_one_le_right (zero_le_one.trans T1) D1).trans (hOptionElim.heightBound19 (g m) 0 _ 0 0 _ 0 R G2).1).trans hChain
  have hPair := (polynomial_bound_arith (u := u) (by omega) le_rfl le_rfl le_rfl).1
  have hIntBound : ∀ j ≤ d, Size2 (rowSchedule C' (finrank ℚ K) (H * D)) (j : K) ∧ IsAdapted (M * d.factorial) fun O : ValuationSubring K => (j : K) ∈ O := fun j h =>
    ⟨AlgebraicSize.mono ((BoundedAlgebraicNumber.natCast_bounded t (by omega)).size hTSize hBetaSize) hChainT, fun O _ => natCast_mem O j⟩
  obtain q | ⟨(α | j) | x | x, q⟩ := y2 i
  · rw [q, ← Nat.cast_zero]
    exact hIntBound 0 d.zero_le
  all_goals rw [← q]
  · exact ⟨AlgebraicSize.mono (sF α) (hHLe.trans (hOptionElim.heightBound19 C' 0 _ 0 0 _ 0 R hOneLeHD).1), fun O h => (go O (un O h).1).elim fun F₀ x =>
      Set.mem_of_eq_of_mem ((congrArg (·.coeff α.1) x.1).symm.trans (coeff_map _ _ _)) (F₀.coeff α.1).2⟩
  · exact hIntBound j j.is_le
  · exact ⟨AlgebraicSize.mono (r1 _ _).1 hChain, (r1 _ _).2⟩
  · exact ⟨AlgebraicSize.mono (r2 _ _).1 hChain, (r2 _ _).2⟩
end ProjectiveVarieties2.E
