/- Reading edition
Defines iterated tensor-power levels and bounded data predicates, then bounds denominators
of Killing matrices, projectors and transfer maps to find prime thresholds beyond which
integral reductions exist.
-/

import P.PureShimura.T.ThetaFrameworkAssembly
import P.SpecialPoints.F.FactorialUnitThresholds
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2 PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A PureShimura2.FrobeniusChartsAndTransfer.coordDiff PureShimura2.LatticeModel AlgebraicHeight
open Transfer4 (WeightedLieData)
variable {n N l l₀ R b p : ℕ} {H : WeightedLieData N l} {H₀ : WeightedLieData n l₀}

def IsBoundedData (R : ℕ) {D : Datum2} {C : D.ThetaFamilyData} (g : DominatesLogIterates D C) : Prop := ScaleAtLeast65536 R ∧ Sc R g.s.L ∧ Sc R g.H₀.L ∧ ∀ i j, flagWeightsSatisfy R (g.P₀ i j)
def EffectivePrimeBound (F : ℕ → ℕ) (X : Prop) {P : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} (_ : X = forAllLargePrimeData P) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) (g : DominatesLogIterates D C), Top.IsVariableOrZero D → ∀ R, IsBoundedData R g → ∃ c ≤ F R, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : Environment D C p), e.toDominatesLogIterates = g → c < p → P e c
theorem IsBoundedData.budget {D : Datum2} {C : D.ThetaFamilyData} {g : DominatesLogIterates D C} (h : IsBoundedData R g) : Sc R g.H.L := g.hH.2.1 ▸ h.2.1
def PowerOfTwoConstraints (R k : ℕ) : ℕ := scale2^[k] R
theorem tensorPow_powerOfTwo (k) : scale2 (PowerOfTwoConstraints R k) = PowerOfTwoConstraints R (k + 1) := (Function.iterate_succ_apply' _ _ _).symm
theorem iterate_tower_level_add (j k) : scale2^[j] (PowerOfTwoConstraints R k) = PowerOfTwoConstraints R (j + k) := (Function.iterate_add_apply _ _ _ _).symm
theorem tensorPow_le (k) : scale2 R ≤ PowerOfTwoConstraints R (k + 1) := iterated_scale_mono (k := 1) le_add_self R
theorem tower_le_level_two (h : 99 ≤ R) {k} (a : k ≤ 99 := by omega) : AuxiliaryBounds R k ≤ PowerOfTwoConstraints R 2 :=
  twice_pow_le (x := scale2 R) ((scale_le_level_bound R).trans le_self_add) ((twice_pow_le le_self_add (by omega)).trans le_self_add)
theorem tensorPow_mul (h : 99 ≤ R) (k) : 99 * PowerOfTwoConstraints R k ≤ PowerOfTwoConstraints R (k + 1) := (val_prod_le_add (h.trans (ground_le_iterated_scale k R)) le_rfl).trans (tensorPow_powerOfTwo k).le
theorem sum_le_next_level {f : Fin n × Fin n → ℕ} (c : n ≤ R) {k} (a : ∀ s, f s ≤ PowerOfTwoConstraints R (k + 1)) : ∑ s, f s ≤ PowerOfTwoConstraints R (k + 2) :=
  (Finset.sum_le_card_nsmul _ _ _ fun s _ => a s).trans ((val_prod_le_add (by simpa using (val_prod_le_add c c).trans (tensorPow_le k)) le_rfl).trans (tensorPow_powerOfTwo _).le)
theorem powerOfTwo_bounds (h : ScaleAtLeast65536 R) : 99 ≤ R ∧ R ≤ PowerOfTwoConstraints R 30 ∧ AuxiliaryBounds R 3 ≤ PowerOfTwoConstraints R 30 ∧ AuxiliaryBounds R 5 ≤ PowerOfTwoConstraints R 30 ∧ AuxiliaryBounds R 6 ≤ PowerOfTwoConstraints R 30 ∧ 99 * PowerOfTwoConstraints R 30 ≤ PowerOfTwoConstraints R 31 ∧
    99 * PowerOfTwoConstraints R 31 ≤ PowerOfTwoConstraints R 32 ∧ 99 * PowerOfTwoConstraints R 32 ≤ PowerOfTwoConstraints R 33 :=
  have a := ninety_nine_le_of_large h
  have b : PowerOfTwoConstraints R 2 ≤ PowerOfTwoConstraints R 30 := iterated_scale_mono (by omega) R
  ⟨a, ground_le_iterated_scale _ _, (tower_le_level_two a).trans b, (tower_le_level_two a).trans b, (tower_le_level_two a).trans b, tensorPow_mul a _, tensorPow_mul a _, tensorPow_mul a _⟩

open Polynomial in
theorem exists_integral_lift {a : ℂ} (h : flagWeightsSatisfy R a) (r : 2 ≤ R) {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V} (k : FrobeniusChartsAndTransfer.GaloisTorusUnits.PadicValuationEmbedding p ι)
    (c : PowerOfTwoConstraints R 13 < p) : ∃ w, (ι w : ℂ) = a := by
  have i := (K.EqualityExpansion.algebraic_height_properties R a h).2.2.2.2.1
  have r' : ∀ j, 2 ≤ PowerOfTwoConstraints R j := fun j => r.trans (ground_le_iterated_scale j R)
  have h1 : flagWeightsSatisfy (PowerOfTwoConstraints R 5) (R.factorial * a) := iterate_tower_level_add 4 1 ▸ bounded_mul6 (by
    simpa using of_int_cast_abs_le (K := ℂ) (c := R.factorial) (R := PowerOfTwoConstraints R 1) (by simpa using (factorial_le_tensorPow R).trans (tensorPow_le 0)) (one_le_two.trans (r' 1))) (alg_bound_mono h (scale_le_level_bound R)) (r' 1)
  obtain ⟨u, hu⟩ := (k.int (m := R.factorial) fun z => (((ground_le_iterated_scale 13 R).trans_lt c).trans_le
    (k.hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 z))).false).exists_left_inv
  suffices ∃ w, (ι w : ℂ) = R.factorial * a from let ⟨w, e⟩ := this; ⟨u * w, by
    have := congrArg (V.subtype.comp ι) hu
    rw [map_mul, map_intCast, map_one, Int.cast_natCast] at this
    exact (map_mul (V.subtype.comp ι) u w).trans ((congrArg _ e).trans (by rw [← mul_assoc, this, one_mul]))⟩
  generalize R.factorial * a = s at *
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have hMinpolyDerivNeZero : aeval s (minpoly ℤ s).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ s)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : (aeval s (minpoly ℤ s).derivative)⁻¹ ∈ V := by
    classical
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ s))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t, v, rfl⟩ := Multiset.mem_map.1 u
    have h2 : flagWeightsSatisfy (PowerOfTwoConstraints R 5) t := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v)))⟩
    have h3 := bounded_add4 (alg_bound_mono h1 (ground_le_iterated_scale 4 _)) (bounded_mul6 (of_int_cast_abs_le (c := -1) (by simpa using one_le_two.trans (r' 5)) (one_le_two.trans (r' 5))) h2 (r' 5))
      ((r' 5).trans (ground_le_iterated_scale 4 _))
    rw [iterate_tower_level_add, iterate_tower_level_add, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (K.EqualityExpansion.algebraic_height_properties _ _ (K.EqualityExpansion.bounded_inv h3)).2.2.2.2.2.1 p k.hp c V (by
      simpa using (V.valuation_lt_one_iff _).1 ((k.mem p).1 dvd_rfl))
  exact k.exists_root_of_pow_eq ((minpoly.monic i).map (Int.castRingHom W)) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z =>
      .of_mul_eq_one ⟨_, bi⟩ (Subtype.ext ((map_mul V.subtype _ _).trans (by
        rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]
        exact (congrArg (aeval · (minpoly ℤ s).derivative * _) z).trans (mul_inv_cancel₀ hMinpolyDerivNeZero))))
theorem weight_det {P : SquareMatrix n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, flagWeightsSatisfy R (P i j)) : flagWeightsSatisfy (PowerOfTwoConstraints R 12) P.det := by
  have r' := r.trans (ground_le_iterated_scale 4 R)
  rw [det_apply', ← iterate_tower_level_add 4 8]
  refine bounded_sum4 (by simpa [Fintype.card_perm] using ((Nat.factorial_le c).trans (factorial_le_tensorPow R)).trans (tensorPow_le 7))
    fun σ _ => iterate_tower_level_add 4 4 ▸ bounded_mul6 (of_int_cast_abs_le ?_ (one_le_two.trans r')) (bounded_prod3 (by simpa using c) fun i _ => a _ _) r'
  rw [Int.abs_eq_natAbs, Int.units_natAbs]
  exact_mod_cast one_le_two.trans r'
theorem det_inverse_integral_bound (w : boundedFiberWitnesses) {P : SquareMatrix n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, flagWeightsSatisfy R (P i j)) :
    (∃ c : Fin n × Fin n → ℕ, ∑ s, c s ≤ PowerOfTwoConstraints R 30 ∧ ∀ s p (e : Loc p), c s < p → ∃ w, (e.ι w : ℂ) = P s.1 s.2) ∧
      ∃ c ≤ PowerOfTwoConstraints R 30, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = P.det⁻¹ :=
  ⟨⟨fun _ => PowerOfTwoConstraints R 13, sum_le_next_level c fun _ => iterated_scale_mono (by omega) R, fun _ _ e => exists_integral_lift (a _ _) r (FrobeniusChartsAndTransfer.GaloisTorusUnits.supportFiltration w e)⟩, _,
    (iterate_tower_level_add 13 12).le.trans (iterated_scale_mono (by omega) R), fun _ e => exists_integral_lift (K.EqualityExpansion.bounded_inv (weight_det c r a)) (r.trans (ground_le_iterated_scale _ _)) (FrobeniusChartsAndTransfer.GaloisTorusUnits.supportFiltration w e)⟩

def Lower2 (b : ℕ) {σ τ : Type} (M : Matrix σ τ ℂ) : Prop := ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ b ∧ ∀ i j, D * M i j ∈ (Int.castRingHom ℂ).range
theorem exists_common_denominator_bound (w : boundedFiberWitnesses) {ι σ τ : Type} (T : ι → Matrix σ τ ℂ → Prop) (h : ∀ i M, T i M → Lower2 b M) :
    ∃ c ≤ b, ∀ p (e : Loc p), c < p → ∀ i M, T i M → ∃ M₀ : Matrix σ τ e.W, M₀.map (toComplex2 e) = M := ⟨b, le_rfl, fun p e l i M t => by
  obtain ⟨D, d0, d1, d2⟩ := h i M t
  choose z hz using d2
  obtain ⟨u, hu⟩ := ((FrobeniusChartsAndTransfer.GaloisTorusUnits.supportFiltration w e).int fun q => d0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (d1.trans_lt l))).exists_left_inv
  refine ⟨of fun i j => u * z i j, Matrix.ext fun i j => ?_⟩
  rw [map_apply, of_apply, map_mul, map_intCast, show (z i j : ℂ) = _ from hz i j, ← mul_assoc, ← map_intCast (toComplex2 e), ← map_mul, hu, map_one, one_mul]⟩
theorem killing_matrix_cast (L : LieLattice2 n) : killingMatrix2 L ℂ = (Int.castRingHom ℂ).mapMatrix (killingMatrix2 L ℤ) := Matrix.ext fun _ _ => by simp [killingMatrix2]
theorem solve {L : LieLattice2 n} {x : Vec2 n ℂ} (h : ∀ i, (killingMatrix2 L ℂ *ᵥ x) i ∈ (Int.castRingHom ℂ).range) (i) :
    (killingMatrix2 L ℤ).det * x i ∈ (Int.castRingHom ℂ).range := by
  have := mulVec_mem_subring2 (M := (killingMatrix2 L ℂ).adjugate) (fun i j => by rw [killing_matrix_cast, ← RingHom.map_adjugate]; exact ⟨_, rfl⟩) h i
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, killing_matrix_cast, ← RingHom.map_det] at this
theorem killing_det_ne_zero3 (σ : Std H) : (killingMatrix2 H.L ℤ).det ≠ 0 := fun z => killingMatrix_det_ne_zero σ (by rw [killing_det_cast, z, Int.cast_zero])
variable {Q : Matrix (Fin N) (Fin n) ℂ} (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R)
include s h
theorem projector_lower_bound (σ : Std H) {J : Finset (Fin N)} {π} (a : IsCompatibleDerivation H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ basisVec3 i = if i ∈ J then basisVec3 i else 0) : Lower2 (AuxiliaryBounds R 3) π := by
  refine ⟨_, killing_det_ne_zero3 σ, le_of_add_le_left (killingDet_add_three_le σ s h), fun i j => ?_⟩
  rw [show π i j = (π *ᵥ basisVec3 j) i by simp]
  by_cases f : H.wt j = 0
  swap
  · refine mul_mem (intCast_mem _ _) ?_
    rw [e j f, ite_apply, basisVec3, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have c : π *ᵥ basisVec3 j ∈ zeroWeightSpace H := mem_cartan_of_centralizes2 σ fun y m => by rw [← a.r, cartan_bracket_eq_zero σ m (single_mem_supportedOn (S := {0}) f), mulVec_zero]
  refine solve (fun t => ?_) i
  rw [← single_one_dotProduct t (_ *ᵥ _), killing_eq_trace_ad_mul, ad_eq_diagonal_of_cartan c, coeff_operator_eigen_eq]
  refine sum_mem fun i _ => ?_
  rw [diag_apply, mul_diagonal]
  refine mul_mem (intCast_mem _ _) ((em (H.wt i = 0)).elim (fun z => ?_) fun z => ?_)
  · rw [weight_coord_zero_of_zero_weight σ c z]; exact zero_mem _
  have := congrFun ((bracket_cartan_basis c i).symm.trans ((a.ignoreExtra _ _).symm.trans (a.r _ _))) i
  rw [e i z, Pi.smul_apply, show basisVec3 i i = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one] at this
  rw [this]
  split_ifs
  exacts [by simp [bracket_apply, coeff_operator_eigen_eq], by simp]
include s₀
theorem transfer_lower_bound (q : IsCompatibleProjection H H₀ Q) {b : Fin l → Fin N} {t : Fin l → Fin n} (hb : ∀ k, H.wt (b k) = Pi.single k 1) (e : ∀ k, Q (b k) (t k) = 1) : Lower2 (AuxiliaryBounds R 5) Q := by
  choose r u using q.row
  obtain ⟨V, w⟩ := q.exists_shift
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 → r i = j := fun i j a c => H₀.one _ _ ((w _ _ (u i)).trans (w i j c).symm) (q.weight_ne_zero_of_entry_ne_zero (u i) a)
  obtain ⟨D, δ, a, -, c⟩ := den q.σ s s₀ h r
  obtain ⟨c, d⟩ := c ℂ Q ⟨(exists_factorial_bound2 q.σ).2, q.hm, fun i f => ⟨q.weight_ne_zero_of_entry_ne_zero (u i) f, u i, fun a g => not_not.1 fun z => g (H.one _ _ (q.weight_eq_of_nonzero_entries (u i) z rfl) f).symm,
    fun j g => not_not.1 fun z => g (k i j f z).symm⟩, fun a j f g => not_not.1 fun z => q.weight_ne_zero_of_entry z g f, fun i j f => by
      obtain rfl := H.one i (b j) (f.trans (hb j).symm) (by simp [f])
      rw [k _ (t j) (by simp [f]) (e j ▸ one_ne_zero), e]⟩
  exact ⟨D, Int.cast_ne_zero.1 c, a, fun i j => ⟨_, congrFun₂ d i j⟩⟩
omit s in
theorem inverse_lower_bound (q : IsCompatibleProjection H H₀ Q) (d : Lower2 (AuxiliaryBounds R 5) Q) {S : Matrix (Fin n) (Fin N) ℂ} (e : Q * S = 1) (c : IsCompatibleDerivation H₀.L (S * Q)) : Lower2 (AuxiliaryBounds R 6) S := by
  obtain ⟨D, d0, d1, d2⟩ := d
  refine ⟨_, mul_ne_zero (killing_det_ne_zero3 q.σ₀) d0, (Int.natAbs_mul _ _).trans_le ((Nat.mul_le_mul ((le_of_add_le_left (killingDet_add_three_le q.σ₀ s₀ h)).trans
    (fieldConstruction_mono h (by omega))) d1).trans ((sq _).symm.trans_le (tower_pow_le (e := 1) h (by rw [pow_one]; omega)))), fun i j => ?_⟩
  have k : ad H₀.L ℂ (S *ᵥ basisVec3 j) = S * ad H.L ℂ (basisVec3 j) * Q := ext_iff_mulVec.2 fun v => by
    rw [← bracket_apply, ← Matrix.mul_one S, ← e, ← Matrix.mul_assoc, ← mulVec_mulVec, ← c.ignoreExtra, ← mulVec_mulVec, q.monoElt, mulVec_mulVec (basisVec3 j), e, one_mulVec,
      Matrix.mul_assoc S, e, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, bracket_apply]
  have := solve (L := H₀.L) (x := (D : ℂ) • S *ᵥ basisVec3 j) (fun t => by
    rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct t (_ *ᵥ _), killing_eq_trace_ad_mul, k, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, q.hm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, e, Matrix.one_mul, ← killing_eq_trace_ad_mul, ← smul_dotProduct, killing_matrix_cast]
    exact sum_mem fun a _ => mul_mem (by rw [mulVec_single_one]; exact d2 a t) ⟨killingMatrix2 H.L ℤ a j, by simp⟩) i
  rw [mulVec_single_one] at this
  rw [Int.cast_mul, mul_assoc]
  exact this
omit s₀
theorem two_pow_le_powerOfTwo {z : ℤ} (a : AbsLePow R (3 + (3 + 1) * R + 1) z) : 2 ^ z.natAbs ≤ PowerOfTwoConstraints R 3 :=
  (twice_pow_le le_add_self (((a.slotDegree (k := 2) h (by nlinarith)).trans (tower_le_level_two h)).trans le_self_add)).trans (tensorPow_powerOfTwo 2).le
theorem exists_separating_weight_vector (σ : Std H) : ∃ ν, ∑ t : Fin N × Fin N, 2 ^ (H.wt t.1 ⬝ᵥ ν - H.wt t.2 ⬝ᵥ ν).natAbs ≤ PowerOfTwoConstraints R 30 ∧
    ∀ t : {t : Fin N × Fin N // H.wt t.1 ≠ H.wt t.2}, (H.wt t.1.1 - H.wt t.1.2) ⬝ᵥ ν ≠ 0 := (target2 h ((rank_le_dim σ).trans s.1) 3).imp fun ν a =>
  have b := fun i j => a (H.wt i - H.wt j) fun k => ((s.wt σ i k).sub2 h (s.wt σ j k)).le h
  ⟨sum_le_next_level s.1 fun t => (two_pow_le_powerOfTwo s h (sub_dotProduct _ _ ν ▸ (b t.1 t.2).2)).trans (iterated_scale_mono (by omega) R), fun t => mt (b _ _).1 (sub_ne_zero.2 t.2)⟩
theorem exists_prime_separating_character (σ : Std H) {op : Fin N → Fin N} {m : Fin N → ℤ} {ν : Fin N → Fin l → ℤ} (c : ∀ o, H.wt o ≠ 0 → LocalPowers H o (op o) (m o) (ν o)) : ∃ ν₁, ∃ c ≤ PowerOfTwoConstraints R 30, ∀ t, weightDifference H ν t ≠ 0 →
    ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 → (2 : F) ^ (weightDifference H ν t ⬝ᵥ ν₁) ≠ 1 := by
  obtain ⟨μ, a⟩ := target2 h ((rank_le_dim σ).trans s.1) 3
  refine ⟨μ, PowerOfTwoConstraints R 3, iterated_scale_mono (by omega) R, fun t f F _ p q d z e => ?_⟩
  obtain ⟨u, v⟩ := a (weightDifference H ν t) fun k => by
    have w := fun i => ((height_bound3 σ i).2 k).le.trans s.1
    have : (∑ o ∈ t.2.2.1, (1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o * H.wt o k).natAbs ≤ R * (2 * 4 * R) :=
      (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (em (H.wt o = 0)).elim (fun z => by simp [z]) fun z => by
        have := (c o z).rowSchedule t.1
        have := (c o z).rowSchedule t.2.1
        have := Int.units_natAbs (t.2.2.2 o)
        rw [Int.natAbs_mul, Int.natAbs_mul, sub_dotProduct]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (w o)).trans
          (Nat.mul_le_mul_right _ (t.2.2.1.card_le_univ.trans (by simpa using s.1))))
    have := w t.1
    have := w t.2.1
    have : 4 * R + R * (2 * 4 * R) ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul h h]
    simp only [AbsLePow, weightDifference, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    omega
  have g := two_pow_le_powerOfTwo s h v
  generalize weightDifference H ν t ⬝ᵥ μ = r at *
  have o := one_lt_pow₀ (one_lt_two (α := ℤ)) (Int.natAbs_ne_zero.2 (mt u f))
  refine int_cast_ne_zero_of_lt_prime q z (sub_ne_zero.2 o.ne') (by zify at g d ⊢; rw [abs_lt]; omega) ?_
  rcases r.natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e

end PureShimuraBounds2.FiniteGrowthAlgebra
