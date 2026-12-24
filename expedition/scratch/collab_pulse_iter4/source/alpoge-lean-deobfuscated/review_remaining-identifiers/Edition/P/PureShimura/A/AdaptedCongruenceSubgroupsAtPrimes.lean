/- Reading edition
Defines subgroups of integer matrices congruent to the identity modulo p^j on integral
cut-out vectors, proves closure, conjugation and lifting properties, and relates Galois
action on theta ratios to congruences.
-/

import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure
import P.PureShimura.S.SpecialPointsInProductDomains
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.C.CongruenceReductionSeparation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.GoodParams
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted queryKey ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet)
open LinearGroup (congr_iff_reduce_eq2 congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds)
open LinearGroup.CoordinateAgreement (ratio_eq_of_proportional2)
open LatticeModel.K (absoluteHeight_iff admissible_mul_inv admissible_inv_mul admissible_inv mem_principalCongruence_iff roundedWeight_le_scaled conj_mem_congruence_of_admissible)
variable {D : Datum2} {n d M N Q p j : ℕ} {α β β' : SquareMatrix D.n ℚ} {γ δ : IntGL D.n} {y y' : Vec2 D.n ℝ} {V : ValuationSubring ℂ} {v : Place2 p}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem large_primes_mono_imp (h : ForAlmostAllPrimes P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : ForAlmostAllPrimes Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem of_forall3 (k : ∀ p V, P p V) : ForAlmostAllPrimes P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem large_primes_and_max (h : ForAlmostAllPrimes P) (k : ForAlmostAllPrimes Q) : ForAlmostAllPrimes fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem large_primes_forall_index {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, ForAlmostAllPrimes (P i)) : ForAlmostAllPrimes fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
end
theorem valuation_natCast_eq_one_of_coprime2 (l : V.valuation p < 1) (c : d.Coprime p) : V.valuation d = 1 := by
  refine ((V.valuation_le_one_iff _).2 (natCast_mem V d)).eq_of_not_lt fun k => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have i : ∀ (a : ℤ) (x : ℂ), V.valuation x < 1 → V.valuation (a * x) < 1 := fun a x h => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a))).trans_lt h
  have := V.valuation.map_add_lt (i a _ k) (i b _ l)
  rw [show (a * d + b * p : ℂ) = 1 by exact_mod_cast e, map_one] at this
  exact lt_irrefl _ this
theorem mem_of_unit_mul_mem3 {u x : ℂ} (h : V.valuation u = 1) (a : u * x ∈ V) : x ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff] at a
theorem large_primes_coprime (h : 0 < d) : ForAlmostAllPrimes fun p _ => d.Coprime p := ⟨d, h, fun _ a b _ _ => (a.coprime_iff_not_dvd.2 b).symm⟩
theorem large_primes_mem_valuation {c : ℂ} (h : IsAlgebraic ℚ c) : ForAlmostAllPrimes fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine large_primes_mono_imp (large_primes_coprime (Int.natAbs_pos.2 d0)) fun p V _ l a => mem_of_unit_mul_mem3 (valuation_natCast_eq_one_of_coprime2 l a) ?_
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul d.sign).tower_top (A := V))
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at e
  exact e ▸ w.2
theorem congr_one_of_mem_congruence (h : γ ∈ D.level2 M) : sameValueAt M γ.1 1 := (mem_principalCongruence_iff.1 h).2
theorem mem_principalCongruenceSubgroup_of_congr (h : γ ∈ D.level2 N) (c : sameValueAt M γ.1 1) : γ ∈ D.level2 M := mem_principalCongruence_iff.2 ⟨(mem_principalCongruence_iff.1 h).1, c⟩
theorem sameValueAt_pow_one {n : ℕ} {A : SquareMatrix n ℤ} (c : sameValueAt M A 1) (e : ℕ) : sameValueAt M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact congr_refl2
  | succ e a => simpa [pow_succ] using sameValueAt_mul2 a c
theorem bounded_mul6 {n : ℕ} (a : M ∈ coprimeLevelSet n p) (b : N ∈ coprimeLevelSet n p) : M * N ∈ coprimeLevelSet n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem pow_mem6 {n : ℕ} (a : M ∈ coprimeLevelSet n p) (j : ℕ) : M ^ j ∈ coprimeLevelSet n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem large_primes_valid_act (n : ℕ) (h : 0 < Q) : ForAlmostAllPrimes fun p _ => Q ∈ coprimeLevelSet n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem ord2 {n : ℕ} (hp : p.Prime) (a : M ∈ coprimeLevelSet n p) {A B : SquareMatrix n ℤ} (c : sameValueAt M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ sameValueAt M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (sameValueAt_of_dvd (Dvd.intro_left _ rfl) c)
    have c' := congr_iff_reduce_eq2.1 (sameValueAt_of_dvd (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have hPowCong : sameValueAt l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := congr_iff_reduce_eq2.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => sameValueAt_pow_one (sameValueAt_of_dvd q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : SquareMatrix n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact sameValueAt_pow_one hPowCong e i j)
        (by rw [pow_mul]; exact sameValueAt_pow_one e2 _ i j)
section
variable {C : D.ThetaFamilyData} {σ : ℂ ≃+* ℂ} {u u' : ℕ → SquareMatrix D.n ℤ}
theorem posPowerValues_act_target (m : C.GaloisCompatibleData σ y y' u) (h : γ ∈ D.level2 3) : C.GaloisCompatibleData σ y (act2 γ y') fun N => γ.1 * u N := ((inverse_matching_holds D (correspondenceOfDatum C) σ y y' u m).2.2.1 γ h).1
theorem exists_congr_relating_targets {z : Vec2 D.n ℝ} (m : C.GaloisCompatibleData σ y y' u) (m' : C.GaloisCompatibleData σ y z u') :
    ∃ β ∈ D.level2 3, z = act2 β y' ∧ ∀ N, 0 < N → sameValueAt N (u' N) (β.1 * u N) := by
  simpa using (inverse_matching_holds D (correspondenceOfDatum C) σ y y' u m).2.1 1 (one_mem _) z u' ((PrimeFiltrationFamily.arithmeticAction_one_apply y).symm ▸ m')
theorem theta_ratio_image_of_congr_one (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.GaloisCompatibleData σ y y' u) (c : sameValueAt M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (ratio_eq_of_proportional2 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem exists_values_of_fixed_ratios (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.GaloisCompatibleData σ y y u ∧ sameValueAt M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (theta_ratio_image_of_congr_one p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using posPowerValues_act_target m (roundedWeight_le_scaled d a), by simpa using sameValueAt_mul2 (congr_one_of_mem_congruence a) c⟩
end
theorem galois_level_statement_of_inputs (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (c2 : F.hTwoLeC) : SpecialPointGaloisTriviality := fun D C c M cm p d => by
  let S : Set ℂ := {C.ζ 3, C.ζ M} ∪ .range fun q : _ × _ => C.θ M c q.1 / C.θ M c q.2
  have := ((Set.toFinite _).union (Set.finite_range _) : S.Finite).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ h => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨q, rfl⟩)
    exacts [(C.base 3 three_pos dvd_rfl).2.isIntegral, (C.base M p d).2.isIntegral,
      (mem_algebraicClosure_iff.1 (LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C p d cm _ _)).isIntegral]
  replace h := fun a m => h a (IntermediateField.subset_adjoin ℚ S m)
  obtain ⟨u, m, k⟩ := exists_values_of_fixed_ratios p d (h _ (.inl (.inr rfl))) cm.1 fun i j => h _ (.inr ⟨(i, j), rfl⟩)
  refine ⟨h _ (.inl (.inl rfl)), ⟨u, m⟩, fun u' m' => sameValueAt_trans ?_ k⟩
  obtain ⟨β, a, b, e⟩ := exists_congr_relating_targets m m'
  simpa [scaleFactor5.ChartAssembly.linear_combination_not_torsion c2 a cm.1 b.symm] using e M p

def placeDividesInt (V : ValuationSubring ℂ) (r : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ w ∈ V, z = r * w}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, h, rfl⟩; exact ⟨_, neg_mem h, (mul_neg _ _).symm⟩
abbrev ratCastComplexMatrix : SquareMatrix n ℚ →+* SquareMatrix n ℂ := (Rat.castHom ℂ).mapMatrix
abbrev intCastRatMatrix : SquareMatrix n ℤ →+* SquareMatrix n ℚ := (Int.castRingHom ℚ).mapMatrix
def intGLToRatMatrix : IntGL n →* SquareMatrix n ℚ := (intCastRatMatrix (n := n)).toMonoidHom.comp (Units.coeHom _)
section
variable {r a z : ℂ} {A : SquareMatrix n ℂ} {x : Vec2 n ℂ}
theorem dvd_mulVec_apply (h : a ∈ V) (k : z ∈ placeDividesInt V r) : a * z ∈ placeDividesInt V r := let ⟨_, b, e⟩ := k; ⟨_, mul_mem h b, by rw [e, mul_left_comm]⟩
theorem mulVec_mem_ideal_of_vec_mem (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ placeDividesInt V r) (i) : (A *ᵥ x) i ∈ placeDividesInt V r :=
  sum_mem (t := .univ) fun j _ => dvd_mulVec_apply (h i j) (k j)
theorem mulVec_mem_ideal_of_matrix_mem (h : ∀ i k, A i k ∈ placeDividesInt V r) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ placeDividesInt V r :=
  sum_mem (t := .univ) (f := fun j => A i j * x j) fun j _ => mul_comm (x j) _ ▸ dvd_mulVec_apply (k j) (h i j)
theorem mulVec_mem_of_entries_mem (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ V :=
  sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)
theorem intMatrix_entry_mem (A : SquareMatrix n ℤ) (i k) : ratCastComplexMatrix (intCastRatMatrix A) i k ∈ V := by simp
theorem congr_sub_entry_mem_ideal {A B : SquareMatrix n ℤ} (c : sameValueAt N A B) (i k) : (ratCastComplexMatrix (intCastRatMatrix A) - ratCastComplexMatrix (intCastRatMatrix B)) i k ∈ placeDividesInt V N :=
  let ⟨w, e⟩ := c i k; ⟨w, intCast_mem V w, by simpa using congrArg (Int.cast : ℤ → ℂ) e⟩
theorem monoidHom_map_inv_eq_inv {G : Type} [Group G] (f : G →* SquareMatrix n ℚ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
theorem cast_mulVec (α : SquareMatrix n ℚ) (x : Vec2 n ℚ) : permutationTags (countable_algebraicClosure_rat (α *ᵥ x)) = ratCastComplexMatrix α *ᵥ permutationTags (countable_algebraicClosure_rat x) := funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, mulVec, dotProduct]
end
def IsInAdjointKernel (D : Datum2) (x : Vec2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0
def PreservesIntegralCutOut (V : ValuationSubring ℂ) (β : SquareMatrix D.n ℚ) : Prop := ∀ x, (∀ i, x i ∈ V) → IsInAdjointKernel D x → ∀ i, (ratCastComplexMatrix β *ᵥ x) i ∈ V
variable {x : Vec2 D.n ℂ}
theorem isAdapted_iff_forall_mem : IsAdapted v D j α β ↔ ∀ x, (∀ i, x i ∈ v.V) → IsInAdjointKernel D x → ∀ i, (ratCastComplexMatrix α *ᵥ x - ratCastComplexMatrix β *ᵥ x) i ∈ placeDividesInt v.V (p ^ j : ℕ) := by
  simp only [← sub_mulVec, ← map_sub, Nat.cast_pow]; rfl
theorem adapted_one_iff : IsAdapted v D j α 1 ↔ ∀ x, (∀ i, x i ∈ v.V) → IsInAdjointKernel D x → ∀ i, (ratCastComplexMatrix α *ᵥ x - x) i ∈ placeDividesInt v.V (p ^ j : ℕ) := by
  simp only [isAdapted_iff_forall_mem, map_one, one_mulVec]
theorem adapted_of_congr {A B : SquareMatrix D.n ℤ} (c : sameValueAt (p ^ j) A B) : IsAdapted v D j (intCastRatMatrix A) (intCastRatMatrix B) :=
  isAdapted_iff_forall_mem.2 fun x a _ => sub_mulVec (ratCastComplexMatrix (intCastRatMatrix A)) _ x ▸ mulVec_mem_ideal_of_matrix_mem (congr_sub_entry_mem_ideal c) a
theorem preservesLie_complexify (h : L.harm D.L α) : L.harm D.L (ratCastComplexMatrix α) := fun y => by
  have e : ∀ x, ratCastComplexMatrix (ad D.L ℚ x) = ad D.L ℂ (permutationTags (countable_algebraicClosure_rat x)) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, permutationTags, countable_algebraicClosure_rat]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_sum, L.ad_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ratCastComplexMatrix (h (Pi.single i 1))
  rw [map_mul, map_mul, e, e, cast_mulVec, show permutationTags (countable_algebraicClosure_rat (Pi.single i 1)) = Pi.single i 1 from funext fun k => by
    by_cases c : k = i <;> simp [permutationTags, countable_algebraicClosure_rat, c]] at this
  rw [mulVec_smul, L.ad_smul, L.ad_smul, mul_smul_comm, smul_mul_assoc, this]
theorem inv_mulVec (h : α * β = 1) (x : Vec2 D.n ℂ) : ratCastComplexMatrix α *ᵥ ratCastComplexMatrix β *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, h, map_one, one_mulVec]
theorem cutOut_mulVec_of_height (h : IsBoundedIsogeny D D d α) (c : IsInAdjointKernel D x) : IsInAdjointKernel D (ratCastComplexMatrix α *ᵥ x) := fun y u => by
  have t : ratCastComplexMatrix α⁻¹ *ᵥ permutationTags y = permutationTags (translateWitt α⁻¹ y) := funext fun i => by simp [translateWitt, permutationTags, mulVec, dotProduct]
  rw [Datum2.complexAdjoint, ← inv_mulVec (admissible_mul_inv h) (permutationTags y), ← (preservesLie_complexify h.2.1.1).monoElt, t]
  exact (congrArg _ (c _ ((admissible_inv h).2.1.2 y u))).trans (mulVec_zero _)
theorem cutOut_ratCast_iff {a : Vec2 D.n ℚ} : IsInAdjointKernel D (permutationTags (countable_algebraicClosure_rat a)) ↔ ∀ y ∈ D.X, LinearGroup.IsKilledByAd D y a := forall₂_congr fun y _ => by
  rw [Datum2.complexAdjoint, L.ad_complexify, ← L.complexify_mulVec2, LinearGroup.IsKilledByAd, funext_iff, funext_iff]; simp [permutationTags]
theorem height_one_of_mem_congruence (h : γ ∈ D.level2 M) : IsBoundedIsogeny D D 1 (intGLToRatMatrix γ) := LatticeModel.K.height_of_mem_congruence h
theorem preservesIntegral_of_coprime_degree (h : IsBoundedIsogeny D D d α) (c : d.Coprime p) : PreservesIntegralCutOut v.V α := fun _ a _ => mulVec_mem_of_entries_mem (fun i k => mem_of_unit_mul_mem3 (valuation_natCast_eq_one_of_coprime2 v.lt c) (by
  obtain ⟨A, e⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  have := intMatrix_entry_mem (V := v.V) A i k
  rw [show intCastRatMatrix A = _ from e] at this
  simpa using this)) a
theorem isAdapted_conj (p0 : p ≠ 0) (h : IsBoundedIsogeny D D d β) (k : PreservesIntegralCutOut v.V β) (k' : PreservesIntegralCutOut v.V β⁻¹) (a : IsBoundedIsogeny D D N α) (o : IsAdapted v D j α 1) :
    IsAdapted v D j (β⁻¹ * α * β) 1 := adapted_one_iff.2 fun x m c i => by
  choose w hw e using adapted_one_iff.1 o _ (k x m c) (cutOut_mulVec_of_height h c)
  replace e : ratCastComplexMatrix α *ᵥ ratCastComplexMatrix β *ᵥ x - ratCastComplexMatrix β *ᵥ x = ((p ^ j : ℕ) : ℂ) • w := funext e
  refine ⟨_, k' w hw (fun y u => (smul_eq_zero.1 ?_).resolve_left ((Nat.cast_ne_zero (R := ℂ)).2 (pow_ne_zero j p0))) i,
    congrFun (g := ((p ^ j : ℕ) : ℂ) • ratCastComplexMatrix β⁻¹ *ᵥ w) ?_ i⟩
  · rw [← mulVec_smul, ← e, mulVec_sub, cutOut_mulVec_of_height a (cutOut_mulVec_of_height h c) y u, cutOut_mulVec_of_height h c y u, sub_zero]
  · rw [← mulVec_smul, ← e, mulVec_sub, inv_mulVec (admissible_inv_mul h), map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
def adaptedCongruenceSubgroup (v : Place2 p) (D : Datum2) (M j : ℕ) : Subgroup (IntGL D.n) where
  carrier := affineLineGrading v D M j
  mul_mem' {γ δ} a b := ⟨mul_mem a.1 b.1, adapted_one_iff.2 fun x m c i => by
    have := add_mem (mulVec_mem_ideal_of_vec_mem (intMatrix_entry_mem γ.1) (adapted_one_iff.1 b.2 x m c) i) (adapted_one_iff.1 a.2 x m c i)
    rw [mulVec_sub, mulVec_mulVec, ← map_mul] at this
    exact (congrArg (· ∈ _) ((sub_add_sub_cancel _ _ _).trans (congrArg (fun t => (ratCastComplexMatrix t *ᵥ x - x) i) (intGLToRatMatrix.map_mul γ δ).symm))).mp this⟩
  one_mem' := ⟨one_mem _, (map_one intCastRatMatrix) ▸ adapted_of_congr congr_refl2⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, adapted_one_iff.2 fun x m c i => by
    have := neg_mem (mulVec_mem_ideal_of_vec_mem (intMatrix_entry_mem γ⁻¹.1) (adapted_one_iff.1 a.2 x m c) i)
    rwa [mulVec_sub, inv_mulVec (α := intCastRatMatrix γ⁻¹.1) (β := queryKey γ.1) (L.cast_integral_matrix_inv_products γ).2, Pi.sub_apply, neg_sub] at this⟩
theorem level_bound (h : γ ∈ D.level2 (M * p ^ j)) : γ ∈ affineLineGrading v D M j :=
  ⟨roundedWeight_le_scaled (Dvd.intro _ rfl) h, (map_one intCastRatMatrix) ▸ adapted_of_congr (sameValueAt_of_dvd (Dvd.intro_left _ rfl) (congr_one_of_mem_congruence h))⟩
theorem exists_conjugate_mem_adapted (p0 : p ≠ 0) (h : IsBoundedIsogeny D D d α) (c : d.Coprime p) (u : δ ∈ affineLineGrading v D (M * d ^ 2) j) :
    ∃ γ ∈ affineLineGrading v D M j, α⁻¹ * intGLToRatMatrix δ * α = intGLToRatMatrix γ :=
  let ⟨γ, a, e⟩ := conj_mem_congruence_of_admissible h u.1
  ⟨γ, ⟨a, (show queryKey γ.1 = α⁻¹ * intGLToRatMatrix δ * α from e) ▸ isAdapted_conj p0 h (preservesIntegral_of_coprime_degree h c) (preservesIntegral_of_coprime_degree (admissible_inv h) c) (height_one_of_mem_congruence u.1) u.2⟩, e.symm⟩

variable {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {C : D.ThetaFamilyData} {g : T.G} {A : Subgroup T.G} {f : T.R}
def realization (o : TorsionExponents T D) (S : Subgroup (IntGL D.n)) : Subgroup T.G where
  carrier := {g | ∃ γ ∈ S, o.mat g = intGLToRatMatrix γ}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, by rw [map_mul, map_mul, b, d]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, map_one]⟩
  inv_mem' := fun ⟨_, a, b⟩ => ⟨_, inv_mem a, by rw [monoidHom_map_inv_eq_inv, monoidHom_map_inv_eq_inv, b]⟩
theorem indicatorWeight (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.level2 M, o.mat g = intGLToRatMatrix γ := by
  rw [is.level2 g]; simp only [Matrix.one_mul, Matrix.mul_one]; rfl
theorem mappedLift_injective : Function.Injective (intGLToRatMatrix : IntGL n → _) := fun _ _ e => Units.ext (LatticeModel.K.intMatrixToRat_injective e)
theorem exists_preimage_of_mem_congruence (o : TorsionExponents T D) (h : γ ∈ D.level2 M) : ∃ g, o.mat g = intGLToRatMatrix γ := (o.inj.2 _).2 ⟨1, height_one_of_mem_congruence h⟩
theorem separates2 (l : Enumerates2 v o M j A) (e : o.mat g = intGLToRatMatrix γ) : g ∈ A ↔ γ ∈ affineLineGrading v D M j :=
  (l g).trans ⟨fun ⟨_, a, b⟩ => mappedLift_injective (e.symm.trans b) ▸ a, fun a => ⟨γ, a, e⟩⟩
theorem pr_smul_eq_action (e : o.mat g = intGLToRatMatrix γ) (x : T.X) : o.pr (g • x) = act2 γ (o.pr x) := by rw [o.eqv, e]; exact LatticeModel.K.mulVec_castInt_eq γ _
theorem z_mem_invariants (m : T.termModel) (i : m.κ) : m.z i ∈ T.fixedPoints m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem rho_mul_apply (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem sector_and_auxiliary_inputs (op : A ∈ T.Op) (le : A ≤ m.Γ) (h : ∀ f ∈ T.fixedPoints A, T.ρ g f = f) (x : T.X) : ∃ a ∈ A, g • x = a • x :=
  m.sep A op le x _ fun f r => (congrArg (T.ev (g • x)) (h f r).symm).trans (T.ev_smul_action g f x)
end PureShimura2.Lattice3.GoodParams
