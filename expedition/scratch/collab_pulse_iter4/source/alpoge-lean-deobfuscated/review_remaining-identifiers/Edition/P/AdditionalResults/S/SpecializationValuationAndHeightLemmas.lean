/- Reading edition
Collects specialization lemmas for germs, including valuation bounds for homogeneous
polynomial evaluations, compatibility of chosen representatives with sums and matrix
products, and an eventual lower height bound for nondegenerate homogeneous maps.
-/

import P.AdditionalResults.L.LimitFieldSpecializationLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace SupplementaryConditions.TraceForms
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open BoundContext (algebraicTupleLogHeight HeightElimination maxValuation2 Over)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 ConjugateDefinedOver weightedCopies)
noncomputable section
variable {ι τ : Type}

theorem exists_coeff_restriction {k : Type} [Field k] {k₀ : Subfield k} {P : MvPolynomial τ k} (h : Support2 k₀ P) :
    ∃ P₀ : MvPolynomial τ k₀, map k₀.subtype P₀ = P :=
  ⟨∑ α ∈ P.support, monomial α ⟨_, h α⟩, by rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm⟩
theorem isAlgClosed_of_closed_subfield {k : Type} [Field k] [IsAlgClosed k] {k₀ : Subfield k} (h : IsRelAlgClosed2 k₀) : IsAlgClosed k₀ :=
  .of_exists_root _ fun p m i => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k p (Polynomial.degree_pos_of_irreducible i).ne'
    exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ k).injective
      ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩
theorem valuation_eval_homogeneous_le {R Ω : Type} [CommRing R] [Field Ω] (O : ValuationSubring Ω) (ρ : R →+* Ω) {A : MvPolynomial τ R} {M : ℕ}
    (h : A.IsHomogeneous M) {y : τ → Ω} {a b : O.ValueGroup} (ha : ∀ α ∈ A.support, O.valuation (ρ (A.coeff α)) ≤ a)
    (hb : ∀ i, O.valuation (y i) ≤ b) : O.valuation (eval₂ ρ y A) ≤ a * b ^ M := by
  rw [eval₂_eq]
  refine O.valuation.map_sum_le fun α s => ?_
  rw [map_mul, map_prod, ← h (mem_support_iff.1 s), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (ha α s) (Finset.prod_le_prod' fun i _ => by simpa using pow_le_pow_left' (hb i) (α i))
theorem eventually_out_sum {K : Type} [Field K] (s : Finset τ) (a : τ → Germ hyperfilterNat K) :
    ∀ᶠ n in hyperfilterNat, germRep (∑ i ∈ s, a i) n = ∑ i ∈ s, germRep (a i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using eventually_rep_zero
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, eventually_out_add (a i) (∑ i ∈ s, a i)] with n x y using y.trans (congrArg _ x)
variable [Fintype ι]
theorem eventually_out_mulVec {K : Type} [Field K] (g : Matrix ι ι (Germ hyperfilterNat K)) (z : ι → Germ hyperfilterNat K) :
    ∀ᶠ n in hyperfilterNat, germFamilyRep n (g *ᵥ z) = g.map (germRep · n) *ᵥ germFamilyRep n z := by
  filter_upwards [eventually_all.2 fun i => eventually_out_sum Finset.univ fun j => g i j * z j,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_out_mul (g i j) (z j)] with n x y
  exact _root_.funext fun i => (x i).trans (Finset.sum_congr rfl fun j _ => y i j)
theorem eventually_det_ne_zero {K : Type} [Field K] [DecidableEq ι] {g : Matrix ι ι (Germ hyperfilterNat K)} (h : g.det ≠ 0) :
    ∀ᶠ n in hyperfilterNat, (g.map (germRep · n)).det ≠ 0 := by
  refine (eventually_forall_of_germ (p := fun n x => x ≠ 0 → g.map (germRep · n) *ᵥ x ≠ 0) fun y => ?_).mono fun n a b =>
    (exists_mulVec_eq_zero_iff.2 b).elim fun x c => a x c.1 c.2
  rcases eq_or_ne y 0 with rfl | hyPos
  · exact (eventually_rep_zero (K := K)).mono fun n a b => absurd (_root_.funext fun _ => a) b
  · filter_upwards [eventually_component_ne_zero fun z => h (exists_mulVec_eq_zero_iff.1 ⟨y, hyPos, z⟩), eventually_out_mulVec g y] with n a b _ using b ▸ a
theorem aeval_mulVec_of_conj {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L] {F G : ι → MvPolynomial ι k} {g : Matrix ι ι k}
    (h : ∀ y, weightedCopies F (g *ᵥ y) = g *ᵥ weightedCopies G y) (z : ι → L) :
    (fun i => aeval (g.map (algebraMap k L) *ᵥ z) (F i)) = g.map (algebraMap k L) *ᵥ fun i => aeval z (G i) := by
  have k1_2 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : ι → MvPolynomial ι k),
      (fun i => aeval z (∑ j, C (g i j) * A j)) = g.map (algebraMap k L) *ᵥ fun j => aeval z (A j) :=
    fun L _ _ z A => _root_.funext fun i => by simp [mulVec, dotProduct]
  have hAevalEq : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : MvPolynomial ι k),
      aeval (g.map (algebraMap k L) *ᵥ z) A = aeval z (bind₁ (fun i => ∑ j, C (g i j) * X j) A) := fun L _ _ z A => by
    rw [aeval_bind₁, k1_2]; simp only [aeval_X]
  rw [← k1_2]
  exact _root_.funext fun i => (hAevalEq L z _).trans (congrArg _ (MvPolynomial.funext fun y =>
    (hAevalEq k y _).symm.trans ((congrFun (h y) i).trans (congrFun (k1_2 k y G) i).symm)))

theorem eventually_height_lower_bound {D : ℕ → ℕ} {w : ℕ → ℝ} (p : SlotIndex D w) {R : Type} [Field R] [IsAlgClosed R] (ρ : R →+* Q)
    (hρ : ∀ a, ρ a ∈ basisThreePointLimit D w) (G : ι → MvPolynomial ι R) {e : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : ι → R, (∀ i, eval y (G i) = 0) → y = 0) (z : ι → Q) : ∃ c : ℕ, ∀ᶠ n in hyperfilterNat,
      e * algebraicTupleLogHeight (germFamilyRep n z) ≤ algebraicTupleLogHeight (germFamilyRep n fun i => eval₂ ρ z (G i)) + c * (D n : ℝ) ^ c * w n := by
  classical
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (congrArg (_ * ·) (BoundContext.affineHeight_const (germRep 0 n))).trans_le (by simpa using BoundContext.normalized_log_height_nonneg3 _)⟩
  obtain ⟨M, q, hqSpec, hIdentity⟩ := ArithmeticBackground.exists_homogeneous_power_identity G e hG h
  obtain ⟨ι', _, x, ⟨c, a1⟩, ⟨i₁, a2⟩, a3⟩ := exists_tuple_containing p
    (Finset.univ.biUnion fun j : ι × ι => (q j.1 j.2).support.image fun α => ρ ((q j.1 j.2).coeff α)) fun a s => by
      obtain ⟨_, -, s⟩ := Finset.mem_biUnion.1 s
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 s
      exact (mem_boundedField_iff p).1 (hρ _)
  have hPowIdentity : ∀ l, z l ^ (M + e) = ∑ i, eval₂ ρ z (q l i) * eval₂ ρ z (G i) := fun l => by
    simpa only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X] using (congrArg (eval₂ ρ z) (hIdentity l)).symm
  obtain ⟨u, hu⟩ : ∃ u : ι → Q, ∀ i, eval₂ ρ z (G i) = u i := ⟨_, fun _ => rfl⟩
  simp only [hu] at hPowIdentity ⊢
  obtain ⟨l₀, hzl0Ne⟩ := Function.ne_iff.1 z0
  have u0 : u ≠ 0 := fun s => pow_ne_zero (M + e) hzl0Ne (by simp [hPowIdentity, s])
  obtain ⟨B, hB⟩ := degree_scaleCols_le.eventually_height_le_of_valuations z (fun j : ι' × ι => x j.1 * u j.2) z0 e 1 one_ne_zero fun O _ => by
    obtain ⟨l, -, hl : maxValuation2 O z = O.valuation (z l)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun i => O.valuation (z i)
    obtain ⟨j, -, hj : maxValuation2 O x = O.valuation (x j)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => O.valuation (x i)
    have hValPos : 0 < maxValuation2 O z := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 hzl0Ne)).trans_le (valuation_le_maxValuation_of_mem3 O ⟨l₀, rfl⟩)
    rw [map_one, one_mul, pow_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos hValPos M)
    rw [← pow_add]
    refine ((congrArg (· ^ (M + e)) hl).trans (map_pow _ _ _).symm).trans_le ?_
    rw [hPowIdentity]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (valuation_eval_homogeneous_le O ρ (hqSpec l i) (fun α s => valuation_le_maxValuation_of_mem3 O (a3 _ (Finset.mem_biUnion.2 ⟨(l, i), Finset.mem_univ _,
      Finset.mem_image_of_mem _ s⟩))) fun i => valuation_le_maxValuation_of_mem3 O ⟨i, rfl⟩) le_rfl).trans ?_
    rw [hj, mul_right_comm, ← map_mul, mul_comm]
    exact mul_le_mul' le_rfl (valuation_le_maxValuation_of_mem3 O ⟨(j, i), rfl⟩)
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨c + b, ?_⟩
  filter_upwards [a1, hB, p, eventually_component_ne_zero (Function.ne_iff.2 ⟨i₁, a2.trans_ne one_ne_zero⟩ : x ≠ 0), eventually_component_ne_zero u0,
    eventually_all.2 fun i : ι' × ι => eventually_out_mul (x i.1) (u i.2)] with n h s p x0 u0 r
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := sum_power_bound_le d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  have k := (congrArg algebraicTupleLogHeight (_root_.funext r)).trans (BoundContext.affineHeight_mul_outer x0 u0)
  rw [Nat.cast_one, one_mul] at s
  exact le_trans s ((congrArg (· + B) k).trans_le (by change _ ≤ algebraicTupleLogHeight (germFamilyRep n u) + _; linarith))

theorem HeightDescentDatum.top {δ n : ℕ} (d : HeightDescentDatum δ n) {g : Matrix (Fin 3) (Fin 3) Qbar} (h : g.det ≠ 0) : ∃ z u : Fin 3 → Qbar,
    n * (d.D : ℝ) ^ n * (d.τ + d.U / (δ : ℝ) ^ d.J) < algebraicTupleLogHeight z ∧ algebraicTupleLogHeight u ≤ algebraicTupleLogHeight z ∧ g *ᵥ u = d.f.up d.σ (g *ᵥ z) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 3) Qbar, γ.1 = g := ⟨.mkOfDetNeZero g h, rfl⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun s => d.badLocus ⟨γ⁻¹, s⟩
  obtain ⟨⟨a, b, c, lt, e⟩, hy⟩ := Classical.not_imp.1 hy
  obtain ⟨j, hjMem, hjMax⟩ := (Finset.range b).exists_max_image (fun j => algebraicTupleLogHeight ((γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j] y))
    ⟨a, Finset.mem_range.2 lt⟩
  simp only [Finset.mem_range] at hjMem hjMax
  have k : ∀ v : Fin 3 → Qbar, γ.1 *ᵥ ((γ⁻¹).1 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  refine ⟨_, (γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j + 1] y, (not_le.1 hy).trans_le (hjMax 0 (by omega)), ?_,
    by rw [k, k, Function.iterate_succ_apply']⟩
  rcases (Nat.succ_le_of_lt hjMem).eq_or_lt with rfl | s
  · rw [e, mulVec_smul]
    rcases eq_or_ne c 0 with rfl | c0
    · rw [zero_smul]
      exact (BoundContext.affineHeight_const 0).trans_le (BoundContext.normalized_log_height_nonneg3 _)
    · exact (BoundContext.affineHeight_smul3 _ c0).trans_le (hjMax a lt)
  · exact hjMax _ s

theorem lieEnvelopeDimensionCondition_holds : LieEnvelopeDimensionCondition := fun δ S f hf => by
  refine ⟨S.limitHeightField_closed, fun ⟨g, G, hRegular, hG, hGSpec, e⟩ => ?_⟩
  haveI := isAlgClosed_of_closed_subfield S.limitHeightField_closed
  choose G₀ h₀ using fun i => exists_coeff_restriction (hGSpec i)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.map (algebraMap S.LimitAlgebraicClosure Q) := ⟨_, rfl⟩
  have hDetNe : γ.det ≠ 0 := fun s => hRegular ((algebraMap S.LimitAlgebraicClosure Q).injective
    (((algebraMap S.LimitAlgebraicClosure Q).map_det g).trans ((congrArg det hγ).symm.trans (s.trans (map_zero _).symm))))
  choose! z u a1 a2 a3 using fun n => (S.d n).top (g := γ.map (germRep · n))
  obtain ⟨Z, hZSpec⟩ := exists_germ_vector z
  obtain ⟨c, hc⟩ := eventually_height_lower_bound S.limit_weights_ge_one ((algebraMap S.LimitAlgebraicClosure Q).comp S.boundedLimitSubfield.subtype) (fun a => a.2) G₀
    (fun i => IsHomogeneous.of_map S.boundedLimitSubfield.subtype.injective (h₀ i ▸ hG.hom i)) (fun y s => _root_.funext fun i =>
      Subtype.ext (congrFun (hG.hSolutions (S.boundedLimitSubfield.subtype ∘ y) fun j => by rw [← h₀, ← MvPolynomial.map_eval, s, map_zero]) i)) Z
  have k := aeval_mulVec_of_conj e Z
  rw [← hγ, show (fun i => aeval Z (G i)) = fun i => eval₂ ((algebraMap S.LimitAlgebraicClosure Q).comp S.boundedLimitSubfield.subtype) Z (G₀ i) from
    _root_.funext fun i => by rw [← h₀, aeval_def, eval₂_map]] at k
  generalize (fun i => eval₂ ((algebraMap S.LimitAlgebraicClosure Q).comp S.boundedLimitSubfield.subtype) Z (G₀ i)) = W at k hc
  have : ∀ᶠ n in hyperfilterNat, False := by
    filter_upwards [hc, hZSpec, eventually_det_ne_zero hDetNe, eventually_out_mulVec γ Z, eventually_out_mulVec γ W, hf.2, eventually_ge c, S.limit_weights_ge_one,
      eventually_all.2 fun i => S.specialize_aeval (γ *ᵥ Z) (f.F i)] with n b1 b2 first_index_card_le_two_pow_T hSecondEq hFirstEq6 hMapEq58 hFiniteSum2 hDegPos9 hEvalEq57
    have k1_2 : γ.map (germRep · n) *ᵥ germFamilyRep n W = γ.map (germRep · n) *ᵥ u n := by
      rw [← hFirstEq6, ← k, a3 n first_index_card_le_two_pow_T, ← b2, ← hSecondEq]
      exact _root_.funext fun i => (hEvalEq57 i).trans (by rw [hMapEq58, eval_map]; rfl)
    rw [b2, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 first_index_card_le_two_pow_T.isUnit) k1_2] at b1
    have d1 : (1 : ℝ) ≤ (S.d n).D := Nat.one_le_cast.2 hDegPos9.1
    have d2 : (2 : ℝ) ≤ f.d := by exact_mod_cast hG.two
    have hNonneg := zero_le_one.trans hDegPos9.2
    have : c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) ≤
      n * ((S.d n).D : ℝ) ^ n * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) := by gcongr
    have := mul_le_mul_of_nonneg_right d2 (BoundContext.normalized_log_height_nonneg3 (z n))
    linarith [a1 n first_index_card_le_two_pow_T, a2 n first_index_card_le_two_pow_T]
  exact this.exists.elim fun _ => id

end
end SupplementaryConditions.TraceForms
