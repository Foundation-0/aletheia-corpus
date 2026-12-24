/- Reading edition
Defines entrywise divisibility of complex matrices by an element in a valuation ring,
proves its closure properties, obtains p-adic expansions and coprime denominators, and
assembles a torus similitude approximation result.
-/

import P.PureShimura.K.KillingFormEigenvalueObstruction
import P.PureShimura.V.ValuationSubringBasics

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)
open PureShimura2.ModPFrobenius
open LinearGroup (IsCoherentSeq smooth_hypersurfaces_result ratMatrixToAlgebra limMatrix_mul preservesLie_complexify limMatrix_eq_of_congr limMatrix_const_one exists_int_of_limMatrix_eq_rat congr_iff_limMatrix_eq ratCongr_iff_limMatrix_intertwines ratEmbed_mul ratEmbed_one injective_restrict)

section
variable {p n : ℕ} {v : Place2 p} {π : ℂ} {l m o : Type}
open NumberField in
theorem eventually_padic_expansion_of_field (K : TriBits) (f : FiniteDimensional ℚ K) : FunctionalTranscendence fun p v => ∀ j, ∀ x ∈ K, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := by
  have : NumberField K := {}
  refine splitData_mono_imp (splitData_forall fun i => mem_reduction_domain (a := algebraMap K ℂ (RingOfIntegers.basis K i)) (Algebra.IsAlgebraic.isAlgebraic _).algebraMap)
    fun p v hp h => ?_
  let A := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  have : Algebra.IsIntegral ℤ A := ⟨fun a => (isIntegral_algebraMap_iff (B := ℂ)).1 a.2.1⟩
  have r : ∀ s ∈ K, IsIntegral A s → s ∈ IsRootOfBoundedPoly v := fun s m i => by
    have := congrArg (fun a : 𝓞 K => algebraMap K ℂ (algebraMap _ K a)) ((RingOfIntegers.basis K).sum_repr
      ⟨⟨s, m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 (isIntegral_trans (A := A) _ i)⟩)
    simp only [map_sum, map_zsmul] at this
    exact (show _ = s from this) ▸ sum_mem fun i _ => zsmul_mem (h i) _
  have k : ∀ x ∈ K, x ∈ v.V → x ∈ IsRootOfBoundedPoly v := fun x m m' => by
    obtain ⟨f, hfNe, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (Algebra.IsAlgebraic.isAlgebraic (⟨x, m⟩ : K)).algebraMap
    have z' := Polynomial.aeval_primPart_eq_zero hfNe z
    rw [Polynomial.aeval_eq_sum_range] at z'
    obtain ⟨s, c, u, i, j⟩ := AsympMonotone.T.compare_of_coordinate_dependence v.V A (fun a h => AsympMonotone.T.mem_valuation_subring_of_integral3 h.1 _ (intCast_mem _)) m' _
      (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
        (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
          n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), valuation_int_eq_one_of_not_dvd3 hp d⟩)))
    have c' : s ∈ K := (Subring.closure_le (t := K.toSubalgebra.toSubring)).2 (Set.insert_subset m fun _ h => h.2) c
    have := mul_mem (inv_mem_of_valuation_eq_one4 hp (r s c' i) u) (r _ (mul_mem c' m) j)
    rwa [inv_mul_cancel_left₀ fun e => by simp [e] at u] at this
  intro j
  induction j with
  | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
  | succ j ih =>
    intro x m m'
    obtain ⟨a, y, b, e⟩ := k x m m'
    obtain ⟨a', y', b', e'⟩ := ih y (by
      rw [show y = (x - a) / p by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)]]
      exact div_mem (sub_mem m (intCast_mem _ _)) (natCast_mem _ _)) b
    exact ⟨a + p * a', y', b', by rw [e, e']; push_cast; ring⟩
theorem exists_coprime_denominator2 (hp : p.Prime) {α : SquareMatrix n ℚ} (h : MultiIndex2 v.V.toSubring (ratMatrixToComplex α)) : ∃ d : ℕ, 0 < d ∧ d.Coprime p ∧ ∃ A, queryKey A = (d : ℚ) • α := by
  refine ⟨∏ s : _ × _, (α s.1 s.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, Nat.Coprime.prod_left fun s _ =>
    (hp.coprime_iff_not_dvd.2 fun ⟨c, e⟩ => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (α s.1 s.2).reduced ?_ ⟨c, e⟩)).symm, mem_all_valuation_iff_integral.1 fun i j => ?_⟩
  · refine Int.natCast_dvd.1 (dvd_of_valuation_lt_one (v := v) hp (Eq.trans_lt (congrArg _ ?_) (scaleChain (mul_mem (natCast_mem _ c) (h s.1 s.2)) v.lt)))
    rw [← mul_assoc, ← Nat.cast_mul, ← e]
    change _ = _ * ((α s.1 s.2 : ℚ) : ℂ)
    exact_mod_cast (Rat.den_mul_eq_num (α s.1 s.2)).symm
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun s : _ × _ => (α s.1 s.2).den) (Finset.mem_univ (i, j))
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    exact_mod_cast Rat.den_intCast ((α i j).num * c)
def isIntegralMatrix (v : Place2 p) (π : ℂ) (X : Matrix l m ℂ) : Prop := MultiIndex2 v.V.toSubring (π⁻¹ • X)
variable {X Y : Matrix l m ℂ}
theorem isIntegralMatrix.add (h : isIntegralMatrix v π X) (k : isIntegralMatrix v π Y) : isIntegralMatrix v π (X + Y) := by rw [isIntegralMatrix, smul_add]; exact MultiIndex2.add h k
theorem isIntegralMatrix.sub2 (h : isIntegralMatrix v π X) (k : isIntegralMatrix v π Y) : isIntegralMatrix v π (X - Y) := by rw [isIntegralMatrix, smul_sub]; exact MultiIndex2.sub2 h k
theorem isIntegralMatrix.r [Fintype m] {A : Matrix m o ℂ} (h : isIntegralMatrix v π X) (k : MultiIndex2 v.V.toSubring A) : isIntegralMatrix v π (X * A) := by
  rw [isIntegralMatrix, ← Matrix.smul_mul]; exact MultiIndex2.mul h k
theorem isIntegralMatrix.q [Fintype l] {A : Matrix o l ℂ} (h : isIntegralMatrix v π X) (k : MultiIndex2 v.V.toSubring A) : isIntegralMatrix v π (A * X) := by
  rw [isIntegralMatrix, ← Matrix.mul_smul]; exact MultiIndex2.mul k h
theorem divisible_of_congruent {N : ℕ} {A B : SquareMatrix n ℤ} (h : sameValueAt N A B) : isIntegralMatrix v N (ratMatrixToComplex (queryKey A) - ratMatrixToComplex (queryKey B)) := fun i j => by
  obtain ⟨c, e⟩ := h i j
  rw [show ((N : ℂ)⁻¹ • (ratMatrixToComplex (queryKey A) - ratMatrixToComplex (queryKey B))) i j = (N : ℂ)⁻¹ * (N * c) from congrArg ((N : ℂ)⁻¹ * ·)
    (show ((A i j : ℚ) : ℂ) - (B i j : ℚ) = _ by simpa using congrArg (Int.cast : ℤ → ℂ) e)]
  by_cases z : (N : ℂ) = 0 <;> simp [z]
theorem valuation_add_eq_one {x y : ℂ} (h : v.V.valuation x = 1) (k : v.V.valuation y < 1) : v.V.valuation (x + y) = 1 :=
  (v.V.valuation.map_add_eq_of_lt_left (h ▸ k)).trans h
theorem ne_zero_of_valuation_eq_one5 {x : ℂ} (h : v.V.valuation x = 1) : x ≠ 0 := fun e => by simp [e] at h
end

variable {D : Datum2} {𝔱 : RationalSubspace D.n} {p : ℕ} {v : Place2 p} {θ : SquareMatrix D.n ℚ} {a : Vec2 D.n ℚ}
theorem hasHomogeneousRepresentation_map5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : SquareMatrix D.n R} (h : L.harm D.L g) : L.harm D.L (g.map f) := fun x => by
  have e : ∀ i, g.map f * adLinear D.L S (Pi.single i 1) = adLinear D.L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (ad_map_ringHom f _).symm)).trans
      (this.trans (congrArg (· * g.map f) ((ad_map_ringHom f _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite f]
    · simp
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem hom_of_fixed {θ'} (m : D.y₀ ∈ project2 𝔱) (h : L.harm D.L θ) (i : θ * θ' = 1) (f : ∀ a ∈ 𝔱, θ *ᵥ a = a) : D.Hom D θ := ⟨h, fun y b =>
  (isPreconnected_connectedComponentIn.image (realMatrix θ *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn D.mem, (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix θ).mulVecLin .id)).2
      (fun a k => (realMatrix_mulVec_cast θ a).trans (congrArg countable_algebraicClosure_rat (f a k))) m⟩
    (Set.forall_mem_image.2 fun _ c => (hasHomogeneousRepresentation_map5 (Rat.castHom ℝ) h).periodPoints2 ((ratMatrixToReal_mul ..).symm.trans ((congrArg _ i).trans realMatrix_one))
      (connectedComponentIn_subset _ _ c)) ⟨y, b, rfl⟩⟩
theorem permutationTags_mulVec (A : SquareMatrix D.n ℚ) (x) : permutationTags (countable_algebraicClosure_rat (A *ᵥ x)) = ratMatrixToComplex A *ᵥ permutationTags (countable_algebraicClosure_rat x) := (congrArg permutationTags (realMatrix_mulVec_cast A x)).symm.trans (complexify_action_mulVec A _)
theorem cast_ad_eq_ad (x : Vec2 D.n ℚ) : ratMatrixToComplex (ad D.L ℚ x) = ad D.L ℂ (permutationTags (countable_algebraicClosure_rat x)) := ad_map_ringHom (Rat.castHom ℂ) x
theorem mulVec_eq_on_degreeBlock {A B : SquareMatrix D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = B *ᵥ a) : ∀ x ∈ degreeBlock 𝔱, ratMatrixToComplex A *ᵥ x = ratMatrixToComplex B *ᵥ x :=
  (Submodule.span_le (p := LinearMap.eqLocus (ratMatrixToComplex A).mulVecLin (ratMatrixToComplex B).mulVecLin)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (permutationTags_mulVec A a).symm.trans ((congrArg (fun x => permutationTags (countable_algebraicClosure_rat x)) (h a m)).trans (permutationTags_mulVec B a)))
theorem homogeneousRep_mul_one_add_ad (ρ : firstRadius D 𝔱) {B} (i : B * (1 - ad D.L ℚ a) = 1) : L.harm D.L (B * (1 + ad D.L ℚ a)) := fun x => ext_iff_mulVec.2 fun y => by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨u, rfl⟩ : ∃ u, x = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ x, by rw [mulVec_mulVec, i', one_mulVec]⟩
  obtain ⟨w, rfl⟩ : ∃ u, y = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ y, by rw [mulVec_mulVec, i', one_mulVec]⟩
  have c : B * (1 + ad D.L ℚ a) * (1 - ad D.L ℚ a) = 1 + ad D.L ℚ a := by
    linear_combination (norm := noncomm_ring) i * (1 + ad D.L ℚ a)
  have z : ad D.L ℚ a *ᵥ ad D.L ℚ (ad D.L ℚ a *ᵥ u) *ᵥ ad D.L ℚ a *ᵥ w = 0 := funext fun k => by
    have := IsIntegralAutomorph.ad_sandwich_eq_zero ρ.wt (permutationTags (countable_algebraicClosure_rat a)) (permutationTags (countable_algebraicClosure_rat u)) (permutationTags (countable_algebraicClosure_rat w))
    rw [← cast_ad_eq_ad, ← permutationTags_mulVec, ← cast_ad_eq_ad, ← permutationTags_mulVec, ← permutationTags_mulVec, ← permutationTags_mulVec] at this
    simpa [permutationTags, countable_algebraicClosure_rat] using congrFun this k
  rw [← mulVec_mulVec _ (ad D.L ℚ _), mulVec_mulVec u, mulVec_mulVec w (B * _), c, ← one_mulVec (ad D.L ℚ _ *ᵥ _), ← congrArg (· *ᵥ _) i,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ ?_
  simp only [add_mulVec, sub_mulVec, one_mulVec, ad_add, ad_sub, mulVec_add, mulVec_sub, z]
  simp only [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel

theorem torus_similitude_padic_approx_holds (hBase55 : ExistsBoundedBaseRep) : TorusSimilitudePadicApprox := fun D 𝔱 o => by
  classical
  obtain ⟨ρ⟩ := hBase55 D 𝔱 o
  obtain ⟨E, E', t, i, hTransportSpec, hInvBound, hEEq, dg⟩ := exists_algebraic_eigenbasis ρ
  obtain ⟨P, p1, p2⟩ := LinearGroup.proj 𝔱
  obtain ⟨d₀, P', -, d0, hD0, -⟩ := LinearGroup.exists_common_denominator_matrix P P
  let s := Set.range (fun x : _ × _ => E x.1 x.2) ∪ Set.range (fun x : _ × _ => E' x.1 x.2) ∪ Set.range fun x : _ × _ => ρ.e x.1 x.2
  have hMul := (MultiIndex2.mul (M := Eᵀ) (fun x y => hTransportSpec y x) integralMatrix_killingMatrix).mul hTransportSpec
  refine splitData_mono_imp (splitData_and (eventually_padic_expansion_of_field (.adjoin ℚ s) (IntermediateField.finiteDimensional_adjoin ?_)) (valData_to_split_alias (valData_and (valData_and (large_primes_admissible (d₀ + 2))
    (valData_and (valData_matrix_integral hTransportSpec) (valData_matrix_integral hInvBound))) (valData_and (valData_forall fun x => valData_forall fun y => eventually_mem_of_algebraic_number (mem_algebraicClosure_iff.2 (ρ.alg x y)))
      (valData_and (valData_matrix_integral (rat_matrix_entries_algebraic P)) (valData_forall fun x => valData_forall fun y => eventually_mem_of_algebraic_number (AlgNumbers.inv_mem (hMul x y))))))))
        fun p v hp ⟨ap, ⟨hHundredLe, a, a'⟩, hIsFormula, inputVar, hIsVector⟩ u u' j w hIgnore => ?_
  · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    exacts [mem_algebraicClosure_iff'.1 (hTransportSpec _ _), mem_algebraicClosure_iff'.1 (hInvBound _ _), (ρ.alg _ _).isIntegral]
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ valuation_int_eq_one_of_not_dvd3 hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have hValTwo : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have hPowPos := pow_pos hp.pos (j + 1)
  have hPowCastNe : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hPowPos.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := scaleChain (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ hPowCastNe] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ hPowPos (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : SquareMatrix D.n ℂ}, isIntegralMatrix v (p ^ (j + 1) : ℕ) X → isIntegralMatrix v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have hDeg := fun σ => dg _ _ (ρ.wt σ)
  have hFixed : ∀ x ∈ degreeBlock 𝔱, ratMatrixToComplex P *ᵥ x = x := fun x m => (mulVec_eq_on_degreeBlock (B := 1) (by simpa using p2) x m).trans (by rw [rat_cast_single_one, one_mulVec])
  have hAdjoin : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : SquareMatrix D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ IsBoundedIsogeny D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, ratMatrixToComplex θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (IntermediateField.subset_adjoin _ _ (.inr ⟨(_, k), rfl⟩))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (mem_of_valuation_le_one2 (h σ).2.1.le) (one_mem _)) (mem_of_valuation_le_one2 (by simp [(h σ).2.2]))) (hIsFormula _ _))
    have hO := (o.1.2.1 _).1 (p1 (matrixCentralizer b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, ratMatrixToComplex (ad D.L ℚ (P *ᵥ matrixCentralizer b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (permutationTags (countable_algebraicClosure_rat (P *ᵥ matrixCentralizer b))) (σ, 1), fun k => cast_ad_eq_ad _ ▸ (IsIntegralAutomorph.tor ρ.wt fun σ => by
        rw [ad_mul_vec_antisymm, ← cast_ad_eq_ad, mulVec_eq_on_degreeBlock (B := 0) (by simpa using hO) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : ratMatrixToComplex P *ᵥ y = (N : ℂ)⁻¹ • (x - permutationTags (countable_algebraicClosure_rat (P *ᵥ matrixCentralizer b))) := by
        rw [permutationTags_mulVec, ← congrArg (· - _) (hFixed x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, permutationTags, countable_algebraicClosure_rat, matrixCentralizer, hPowCastNe])
      have := MultiIndex2.ad (L := D.L) (inputVar.mul_vec_eq_of_cm_fixed_torsion m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - permutationTags (countable_algebraicClosure_rat (P *ᵥ matrixCentralizer b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [ad_smul, ad_sub, ← cast_ad_eq_ad, x, ad_sum, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), diagonal_conj_integral_iff i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := ne_zero_of_valuation_eq_one5 h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (valuation_add_eq_one (x := 2 / (s' σ + 1)) (by simp [h2, hValTwo]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (valuation_add_eq_one (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, hValTwo])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : SquareMatrix D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, ratMatrixToComplex X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        MultiIndex2 v.V.toSubring (ratMatrixToComplex X) ∧ ∀ k, ratMatrixToComplex X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => ne_zero_of_valuation_eq_one5 (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (diagonal_conj_integral_iff i a a').2 fun k => mem_of_valuation_le_one2 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (ne_zero_of_valuation_eq_one5 (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← rat_cast_int_matrix_mulVec, r, rat_cast_single_one, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ matrixCentralizer b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show ratMatrixToComplex (1 - _) = ratMatrixToComplex 1 - ratMatrixToComplex _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, rat_cast_single_one, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := homogeneousRep_mul_one_add_ad ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ matrixCentralizer b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ matrixCentralizer b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, hO a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, ratMatrixToComplex ((1 - ad D.L ℚ (P *ᵥ matrixCentralizer b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ matrixCentralizer b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [rat_cast_int_matrix_mulVec, show ratMatrixToComplex (1 + _) = ratMatrixToComplex 1 + ratMatrixToComplex _ from map_add (Rat.castHom ℂ).mapMatrix _ _, rat_cast_single_one, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ matrixCentralizer b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ matrixCentralizer b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := exists_coprime_denominator2 hp m1
    obtain ⟨d', hdPrime, g1, A', g2⟩ := exists_coprime_denominator2 hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, absoluteHeight_iff.2 ⟨mul_pos e0 hdPrime, r1, hom_of_fixed o.1.1.2.2 g r1 f, hom_of_fixed o.1.1.2.2 (g.inv2 r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [castMatrix_zsmul, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [castMatrix_zsmul, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := ne_zero_of_valuation_eq_one5 (h σ).2.2
    have := ne_zero_of_valuation_eq_one5 (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (mem_of_valuation_le_one2 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, smooth_hypersurfaces_result u *ᵥ LinearGroup.auxWidth (matrixCentralizer (P' *ᵥ Pi.single k 1)) = LinearGroup.auxWidth (matrixCentralizer (P' *ᵥ Pi.single k 1)) := fun k => (LinearGroup.transports_iff_limMatrix w.c).1 (hIgnore _ (by
    rw [LinearGroup.int_cast_mulVec_rat, hD0, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have hCriterionEq : ratMatrixToComplex P = (d₀ : ℂ)⁻¹ • ratMatrixToComplex (queryKey P') := by
    rw [show queryKey P' = _ from hD0, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have hInvMem : (d₀ : ℂ)⁻¹ ∈ v.V := mem_of_valuation_le_one2 (by simp [un d₀ d0 (by omega)])
  have mU := integral_castMatrix (S := v.V.toSubring) (u N)
  have c1 : isIntegralMatrix v N ((ratMatrixToComplex (queryKey (u N)) - 1) * ratMatrixToComplex P) := by
    have := (divisible_of_congruent (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (LinearGroup.congr_mulVec_iff_limMatrix w.c).2 (fx y) N hPowPos x).smul hInvMem
    rwa [smul_comm, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, ← sub_one_mul, ← mul_smul_comm, ← hCriterionEq] at this
  have c2 : ∀ σ, isIntegralMatrix v N (ratMatrixToComplex (queryKey (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * ratMatrixToComplex (queryKey (u N))) := fun σ => by
    rw [← hFixed _ (ρ.tor σ), hCriterionEq, pi_eq_sum_univ' (ρ.e _)]
    simp only [isIntegralMatrix, mulVec_sum, mulVec_smul, smul_mulVec, ad_sum, ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (MultiIndex2.smul (MultiIndex2.smul ?_ hInvMem) (hIsFormula _ _)) x y
    have e : queryKey (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (matrixCentralizer (P' *ᵥ Pi.single k 1)) :=
      (ad_map_ringHom (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := divisible_of_congruent (v := v) (congruent_of_intertwining w.c w.c (by rw [← LinearGroup.adjoint_ratEmbed, w.h, fx]) e e hPowPos)
    rwa [intMatrixToRat_mul, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, e, Nat.cast_one, one_smul, cast_ad_eq_ad, show permutationTags (countable_algebraicClosure_rat (matrixCentralizer (P' *ᵥ Pi.single k 1))) = ratMatrixToComplex (queryKey P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]] at this
  have hCongr : isIntegralMatrix v N ((ratMatrixToComplex (queryKey (u N)))ᵀ * killingMatrix2 D.L ℂ * ratMatrixToComplex (queryKey (u N)) - killingMatrix2 D.L ℂ) := by
    have := divisible_of_congruent (v := v) ((congr_iff_limMatrix_eq ((IsCoherentSeq.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (killingMatrix2 D.L ℤ))).mul w.c)
      (.const (killingMatrix2 D.L ℤ))).2 (by rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, show ratMatrixToAlgebra (LinearGroup.queryKey (killingMatrix2 D.L ℤ)) = _ from (LinearGroup.killingMatrix_ratEmbed D.L).symm]; exact w.h.killingMatrix2 w.i) N hPowPos)
    rwa [intMatrixToRat_mul, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, map_ratCast_intCast (killingMatrix2 D.L ℤ)] at this
  have hIntegralProd : MultiIndex2 (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * ratMatrixToComplex (queryKey (u N)) * E) := (MultiIndex2.mul (fun x y =>
    IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨(x, y), rfl⟩))) (integral_castMatrix _)).mul fun x y => IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨(x, y), rfl⟩))
  have hProdIntegral := (a'.mul mU).mul a
  obtain ⟨X, hXDef⟩ : ∃ X, X = E' * ratMatrixToComplex (queryKey (u N)) * E := ⟨_, rfl⟩
  have hEq : ratMatrixToComplex (queryKey (u N)) = E * X * E' := by simp only [hXDef, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← hXDef] at hIntegralProd hProdIntegral
  have lc : ∀ Y : SquareMatrix D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (ratMatrixToComplex P * E) z y = E z y := fun z => by
      simp only [mul_apply, hEEq]
      exact congrFun (hFixed _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← hXDef, mul_one, i] at this
  have hOffDiag : isIntegralMatrix v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [hDeg, hEq] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine mem_of_valuation_le_one2 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (valuation_aeval_le_one this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [hValTwo]
  have vK := (MultiIndex2.mul (M := Eᵀ) (fun x y => a y x) integralMatrix_killingMatrix).mul a
  have hDiagIntegral : MultiIndex2 v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [hProdIntegral x x, zero_mem _]
  have hCombined := (((hCongr.q (A := Eᵀ) fun x y => a y x).r a).sub2 ((isIntegralMatrix.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => hOffDiag y x) vK).r hProdIntegral)).sub2
    (hOffDiag.q (hDiagIntegral.mul vK))
  rw [show Eᵀ * (_ - killingMatrix2 D.L ℂ) * E = Xᵀ * (Eᵀ * killingMatrix2 D.L ℂ * E) * X - Eᵀ * killingMatrix2 D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, hEq]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at hCombined
  have hEntryNe : ∀ σ, (Eᵀ * killingMatrix2 D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * killingMatrix2 D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, killing_det_ne_zero D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (ad_skew_killing (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [hDeg, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * killingMatrix2 D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * killingMatrix2 D.L ℂ * E = K at *
  rw [show ∀ d : SquareMatrix D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at hCombined
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have hLMem : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := hEntryNe σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (hCombined (t.symm (σ, 0)) (t.symm (σ, 2))) (hIsVector (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ hProdIntegral _ _
  have hValL : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (valuation_aeval_le_one (lv _)).eq_of_not_lt fun h =>
    (scaleChain (lv (σ, 2)) h).ne (by simpa using valuation_add_eq_one (map_one _) (πs (hLMem σ)))
  choose k k1_2 k2 using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (valuation_add_eq_one (x := 2⁻¹) (by simp [hValTwo]) (scaleChain (x := 2⁻¹) (mem_of_valuation_le_one2 (by simp [hValTwo])) h))⟩
    · exact ⟨1, by omega, by simpa using (valuation_aeval_le_one (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have hValK : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (k1_2 σ).1 (by have := k1_2 σ; omega)
  obtain ⟨d, θ, μ, e1, e2, hFirstSpec, hSecondSpec, hThirdSpec⟩ := hAdjoin (k ·) fun σ => ⟨natCast_mem _ _, hValK σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := k1_2 σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, hFirstSpecB, hSecondSpecB, hThirdSpecB⟩ := hAdjoin (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ hIntegralProd _ _) (natCast_mem _ _), by simp [hValL, hValK], k2 σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using valuation_add_eq_one (x := l (σ, 0) / k σ) (by simp [hValL, hValK]) (πs (hThirdSpecB σ))
  have hProdMem : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := ne_zero_of_valuation_eq_one5 (hValK σ)
    convert add_mem (mul_mem (hThirdSpec σ) (mem_of_valuation_le_one2 (m1 σ).le)) (mul_mem (hThirdSpecB σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : isIntegralMatrix v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have hValProd : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using valuation_add_eq_one (hValL σ) (πs (hProdMem σ))
    have := ne_zero_of_valuation_eq_one5 hValProd
    have hK := hProdMem σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using hK
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (hLMem σ) (mul_mem hK (lv (σ, 2)))) (mem_of_valuation_le_one2 (x := y⁻¹) (by simp [hValProd]))))
      norm_num; field_simp; ring
  have z' := ((z.sub2 hOffDiag).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← hEq, ← dg (ratMatrixToComplex (θ * θ')) _ fun k => by
    rw [rat_cast_int_matrix_mulVec, ← mulVec_mulVec, hSecondSpecB, mulVec_smul, hSecondSpec, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := exists_coprime_denominator2 (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - queryKey (u (p ^ j)))) (by
    have := (pj z').sub2 (divisible_of_congruent fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ isogeny_trans (isogeny_trans e2 g2) (admissible_one2 c0),
    fun a m => by rw [← mulVec_mulVec, hFirstSpecB a m, hFirstSpec a m], ?_⟩
  rw [castMatrix_zsmul, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end PureShimura2.hwLe.natSmulCancels
