/- Reading edition
Relates squarefreeness away from p to determinants connecting conjugate j-values and
constructs a new interpretation preserving the original determinant under a common
divisibility bound.
-/

module
public import P.AdditionalResults.P.PrimitiveMatrixTransportAndReduction
public import P.AdditionalResults.S.SquarefreeFamilyReciprocalBound

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImages.D
open H
variable {Y B B' E : EntrywiseBound} {x x' z z' s t : ℍ} {σ : ℂ ≃+* ℂ} {l p : ℕ}

def AreGaloisConjugate (x s : ℍ) : Prop := ∃ σ : ℂ ≃+* ℂ, σ (modularJ x) = modularJ s
def HasPrimitiveIsogenyOfDet (x : ℍ) (n : ℤ) : Prop := ∃ y Y, AreGaloisConjugate x y ∧ IsPrimitiveMatrix Y ∧ IsMobiusTransform Y x y ∧ Y.det = n
def Good (l : ℕ) (x : ℍ) (B : EntrywiseBound) : Prop :=
  ∀ y Y, AreGaloisConjugate x y → IsPrimitiveMatrix Y → IsMobiusTransform Y x y → (l : ℤ) ∣ Y.det → reduceMod l B * (reduceMod l Y).adjugate = 0

theorem AreGaloisConjugate.symm (h : AreGaloisConjugate s t) : AreGaloisConjugate t s := let ⟨σ, e⟩ := h; ⟨σ.symm, σ.symm_apply_eq.2 e.symm⟩
theorem AreGaloisConjugate.trans (h : AreGaloisConjugate x s) (h' : AreGaloisConjugate s t) : AreGaloisConjugate x t :=
  let ⟨σ, e⟩ := h; let ⟨σ', e'⟩ := h'; ⟨σ.trans σ', by simp [e, e']⟩
theorem exists_conjugate_j (σ : ℂ ≃+* ℂ) (s : ℍ) : ∃ t, σ (modularJ s) = modularJ t := (j_surjective_and_orbits.1 _).imp fun _ => Eq.symm

theorem squarefree_product_eq_gcd_sq_mul {a b c k : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (h : a * b = k ^ 2 * c) :
    c * a.gcd b ^ 2 = a * b := by
  have hkNe6 : k ≠ 0 := fun z => mul_ne_zero ha.ne_zero hb.ne_zero (by simp [h, z])
  rw [h, mul_comm, Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne_zero) hkNe6 fun q => ?_]
  have := congrArg (·.factorization q) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul (pow_ne_zero 2 hkNe6) hc.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have := ha.natFactorization_le_one q
  have := hb.natFactorization_le_one q
  have := hc.natFactorization_le_one q
  rw [Nat.factorization_gcd ha.ne_zero hb.ne_zero, Finsupp.inf_apply]
  omega

theorem squarefree_det_ord_compl (h : IsogenyDegreeCompatible p x) {n : ℤ} (d : HasPrimitiveIsogenyOfDet x n) : Squarefree (ordCompl[p] n.natAbs) := by
  obtain ⟨y, Y, a, b, c, rfl⟩ := d
  exact (h ![x, y, y] Y 1 Y (fun k => by
    fin_cases k
    exacts [⟨.refl _, rfl⟩, a, a]) b (primitive_of_squarefree_det (by simp)) b c (affine_compatible_one3 _) c).1

theorem exists_transport_between_prime_steps [Fact l.Prime] (c : WithoutComplexMultiplication2 x) (g : Good l x B) (g' : Good l x' B') (j : AreGaloisConjugate x x') (b : IsMobiusTransform B x z)
    (b' : IsMobiusTransform B' x' z') (d : B.det = l) (d' : B'.det = l) (pr : IsPrimitiveMatrix E) (e : IsMobiusTransform E x x') {n : ℤ}
    (w : HasPrimitiveIsogenyOfDet x n) (w' : (l : ℤ) ∣ n) : ∃ W, IsMobiusTransform W z z' ∧ W.det = E.det ∧ ((l : ℤ) ^ 2 ∣ E.det → reduceMod l W = 0) := by
  have hlNeZero := (int_prime_of_fact_prime l).ne_zero
  by_cases u : (l : ℤ) ∣ E.det
  · obtain ⟨Z, a, f, h⟩ := exists_compatible_div_of_reduction_zero (l := l) (e.mul_comp2 (affineCompatible_adjugate2 b)) (by
      simpa [reduceMod_mul2, reduce_adjugate, adjugate_mul_distrib, adjugate_adjugate_two] using congrArg adjugate (g _ _ j pr e u))
    obtain rfl : E = Z * B := smul_right_injective _ hlNeZero (by
      simp only [← Matrix.smul_mul, ← f, Matrix.mul_assoc, adjugate_mul, d, Matrix.mul_smul, Matrix.mul_one])
    refine ⟨_, b'.mul_comp2 a, by rw [det_mul, det_mul, d, d', mul_comm], fun v => ?_⟩
    rw [det_mul, d, sq, mul_dvd_mul_iff_right hlNeZero, ← det_adjugate_two] at v
    have := g' _ _ j.symm (primitive_adjugate pr) (affineCompatible_adjugate2 e) (by rwa [det_adjugate_two])
    rw [reduce_adjugate, adjugate_adjugate_two] at this
    have k := reduce_mul_adjugate_eq_zero v
    rw [reduce_adjugate, adjugate_adjugate_two] at k
    rw [reduceMod_mul2, ← adjugate_adjugate_two (reduceMod l Z)]
    exact target_matches (periods_ne_zero pr) this (by rw [reduceMod_mul2, ← Matrix.mul_assoc, k, Matrix.zero_mul])
  · obtain ⟨y, Y, a, hYPrimitive, hAffineCompat2, rfl⟩ := w
    obtain ⟨Y', hOrthPrime, hPhiFst⟩ := exists_primitive_compatible2 (hAffineCompat2.mul_comp2 (affineCompatible_adjugate2 e))
    obtain ⟨k, f, h⟩ := exists_smul_of_primitive_compatible c hYPrimitive hAffineCompat2 (hPhiFst.mul_comp2 e)
    have := target_matches (V := reduceMod l B * (reduceMod l E).adjugate) (reduce_adjugate l Y' ▸ periods_ne_zero (primitive_adjugate hOrthPrime)) (g' _ _ (j.symm.trans a)
      hOrthPrime hPhiFst (((int_prime_of_fact_prime l).dvd_or_dvd (by rw [← det_mul, h]; exact w'.mul_left _)).resolve_right u)) (by
        rw [Matrix.mul_assoc, ← adjugate_mul_distrib, ← reduceMod_mul2, f, reduce_smul3, adjugate_smul, Matrix.mul_smul,
          g _ _ a hYPrimitive hAffineCompat2 w', smul_zero])
    obtain ⟨W, a, -, h⟩ := exists_compatible_div_of_reduction_zero (l := l) (b'.mul_comp2 (e.mul_comp2 (affineCompatible_adjugate2 b))) (by
      rwa [reduceMod_mul2, reduceMod_mul2, reduce_adjugate, ← adjugate_adjugate_two (reduceMod l E), ← adjugate_mul_distrib])
    rw [det_mul, det_mul, det_adjugate_two, d, d'] at h
    exact ⟨W, a, mul_left_cancel₀ (pow_ne_zero 2 hlNeZero) (by rw [← h]; ring),
      fun v => absurd ((dvd_pow_self _ two_ne_zero).trans v) u⟩

variable (hC : GaloisConjugateTorsion) (hI : GaloisTransportOfMatrices)
include hC hI

theorem det_mem_of_conjugate_endpoints (c : WithoutComplexMultiplication2 x) (a : AreGaloisConjugate x s) (b : AreGaloisConjugate x t) (pr : IsPrimitiveMatrix Y) (h : IsMobiusTransform Y s t) : HasPrimitiveIsogenyOfDet x Y.det := by
  obtain ⟨σ, e⟩ := a.symm
  obtain ⟨y, f⟩ := exists_conjugate_j σ t
  obtain ⟨Z, u, v, w⟩ := move hI (non_cm_of_conjugate_j hC c a.choose_spec) h e f
  exact ⟨y, Z, b.trans ⟨σ, f⟩, w pr, u, v⟩

theorem criterion_of_squarefree_ord_compl (c : WithoutComplexMultiplication2 x) (h : ∀ n, HasPrimitiveIsogenyOfDet x n → Squarefree (ordCompl[p] n.natAbs)) : IsogenyDegreeCompatible p x :=
  fun t X Y Z j hXPrimitive hYPrimitive hZPrimitive hXMobius hAffineCompat2 hZMobius => by
    have a := h _ (det_mem_of_conjugate_endpoints hC hI c (j 0) (j 1) hXPrimitive hXMobius)
    obtain ⟨k, -, e⟩ := exists_smul_of_primitive_compatible (non_cm_of_conjugate_j hC c (j 0).choose_spec) hZPrimitive hZMobius (hAffineCompat2.mul_comp2 hXMobius)
    refine ⟨a, squarefree_product_eq_gcd_sq_mul (k := ordCompl[p] k.natAbs) a (h _ (det_mem_of_conjugate_endpoints hC hI c (j 1) (j 2) hYPrimitive hAffineCompat2))
      (h _ (det_mem_of_conjugate_endpoints hC hI c (j 0) (j 2) hZPrimitive hZMobius)) ?_⟩
    simp only [detCoprimePart, sq, ← Nat.ordCompl_mul, ← Int.natAbs_mul]
    rw [← sq, ← e, det_mul, mul_comm]

theorem exists_isogeny_of_prime_dvd [Fact l.Prime] (c : WithoutComplexMultiplication2 x) {N : ℕ} (hNNeZero11 : N ≠ 0) (hN : ∀ n, HasPrimitiveIsogenyOfDet x n → n ∣ N) {n : ℤ} (w : HasPrimitiveIsogenyOfDet x n)
    (w' : (l : ℤ) ∣ n) : ∃ B : EntrywiseBound, B.det = l ∧ Good l x B := by
  obtain ⟨a, ⟨_, ⟨y, Y, j, pr, hAffineCompat2, rfl⟩, u⟩, v⟩ : ∃ a, (∃ n, HasPrimitiveIsogenyOfDet x n ∧ (l : ℤ) ^ (a + 1) ∣ n) ∧
      ¬∃ n, HasPrimitiveIsogenyOfDet x n ∧ (l : ℤ) ^ (a + 1 + 1) ∣ n := by
    by_contra! k
    obtain ⟨m, a, b⟩ : ∃ n, HasPrimitiveIsogenyOfDet x n ∧ (l : ℤ) ^ (N + 1) ∣ n := N.rec ⟨n, w, by simpa⟩ k
    have := Nat.le_of_dvd hNNeZero11.bot_lt (by exact_mod_cast b.trans (hN m a) : l ^ (N + 1) ∣ N)
    have := Nat.lt_pow_self (n := N + 1) (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨B, d, -, e⟩ := exists_kernel_matrix_of_det_eq_zero (A := (reduceMod l Y).adjugate) (by
    rw [← reduce_adjugate, det_reduce, det_adjugate_two, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_pow_self _ a.succ_ne_zero).trans u)
  refine ⟨B, d, fun y' Y' j' hjSpec hPhiFst u' => target_matches (reduce_adjugate l Y ▸ periods_ne_zero (primitive_adjugate pr)) e (by_contra fun f => v ?_)⟩
  have h := hPhiFst.mul_comp2 (affineCompatible_adjugate2 hAffineCompat2)
  obtain ⟨R, hPrimitive13, hCompatible15⟩ := exists_primitive_compatible2 h
  obtain ⟨k, hSmulEq, hkSpec⟩ := exists_smul_of_primitive_compatible (non_cm_of_affine_compatible c hAffineCompat2) hPrimitive13 hCompatible15 h
  refine ⟨_, det_mem_of_conjugate_endpoints hC hI c j j' hPrimitive13 hCompatible15, (int_prime_of_fact_prime l).pow_dvd_of_dvd_mul_left _ (a := k ^ 2) (fun z => f ?_) ?_⟩
  · rw [← reduce_adjugate, ← reduceMod_mul2, hSmulEq, reduce_smul3, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ((int_prime_of_fact_prime l).dvd_of_dvd_pow z),
      zero_smul]
  · rw [← hkSpec, det_mul, det_adjugate_two, pow_succ']
    exact mul_dvd_mul u' u

theorem exists_conjugate_prime_step [Fact l.Prime] (c : WithoutComplexMultiplication2 x) (g : Good l x B) (b : IsMobiusTransform B x z) (d : B.det = l)
    (e : σ (modularJ x) = modularJ x') (f : σ (modularJ z) = modularJ z') : ∃ B', IsMobiusTransform B' x' z' ∧ B'.det = l ∧ Good l x' B' := by
  obtain ⟨B', b', d', -⟩ := move hI c b e f
  rw [d] at d'
  refine ⟨B', b', d', fun y' Y' j pr hPhiFst u => ?_⟩
  obtain ⟨y, h⟩ := exists_conjugate_j σ.symm y'
  have c' := non_cm_of_conjugate_j hC c e
  obtain ⟨Y, hAffineCompat2, hYSpec39, hYPrimitive⟩ := move hI c' hPhiFst (σ.symm_apply_eq.2 e.symm) h
  obtain ⟨W, hWSpec21, -, hWEq24⟩ := exists_compatible_div_of_reduction_zero (l := l) (b.mul_comp2 (affineCompatible_adjugate2 hAffineCompat2)) (by
    rw [reduceMod_mul2, reduce_adjugate, g y Y ((AreGaloisConjugate.trans ⟨σ, e⟩ j).trans ⟨_, h⟩) (hYPrimitive pr) hAffineCompat2 (hYSpec39 ▸ u)])
  obtain ⟨W', hWPrimeMobius, hWPrimeAux, -⟩ := move hI (non_cm_of_affine_compatible c hAffineCompat2) hWSpec21 (σ.symm_apply_eq.1 h).symm f
  rw [det_mul, det_adjugate_two, d, sq, mul_assoc, mul_right_inj' (int_prime_of_fact_prime l).ne_zero] at hWEq24
  have k : reduceMod l (B' * (B'.adjugate * W')) = 0 :=
    reduction_eq_zero_iff_exists_smul.2 ⟨W', by rw [← Matrix.mul_assoc, mul_adjugate, d', smul_one_mul]⟩
  rw [← reduce_adjugate, ← reduceMod_mul2]
  rcases eq_or_eq_neg_of_primitive_det_eq (non_cm_of_affine_compatible c' hPhiFst) (primitive_adjugate pr) (affineCompatible_adjugate2 hPhiFst) ((affineCompatible_adjugate2 b').mul_comp2 hWPrimeMobius) (by
    rw [det_mul, det_adjugate_two, det_adjugate_two, d', hWPrimeAux, ← hWEq24, hYSpec39]) with r | r
  · rwa [← r]
  · rwa [r, Matrix.mul_neg, ← neg_one_smul ℤ, reduce_smul3, smul_eq_zero_iff_right (by simp)] at k

variable [Fact p.Prime] {K : Type} [Field K] {ι : K →+* ℂ} {φ : ModMatrix p}

theorem exists_reduced_interpretation (N : ℕ) (hNNeZero11 : N ≠ 0) (hN : ∀ n, HasPrimitiveIsogenyOfDet x n → n ∣ N) (S : TracelessNonCMWitness ι x φ) :
    ∃ (τ' : ℍ) (φ' : ModMatrix p), TracelessNonCMWitness ι τ' φ' ∧ φ'.det = φ.det ∧ IsogenyDegreeCompatible p τ' := by
  induction N using Nat.strong_induction_on generalizing x φ with | _ N ih => ?_
  by_cases q : ∀ n, HasPrimitiveIsogenyOfDet x n → Squarefree (ordCompl[p] n.natAbs)
  · exact ⟨x, φ, S, rfl, criterion_of_squarefree_ord_compl hC hI S.cm q⟩
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at q
  obtain ⟨n, w, l, hl, q⟩ := q
  have := Fact.mk hl
  have hlSqDvd : (l : ℤ) * l ∣ n := by exact_mod_cast Int.natCast_dvd.2 (q.trans (Nat.ordCompl_dvd _ _))
  have hlDvd := dvd_of_mul_left_dvd hlSqDvd
  have hlSqDvdN := hlSqDvd.trans (hN n w)
  have hlNeZero2 : (l : ZMod p) ≠ 0 := fun z => Nat.not_dvd_ordCompl Fact.out
    (Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero (by simpa) (hN n w)))
    (((ZMod.natCast_eq_zero_iff _ _).1 z).trans (dvd_of_mul_left_dvd q))
  obtain ⟨B, d, g⟩ := exists_isogeny_of_prime_dvd hC hI S.cm hNNeZero11 hN w hlDvd
  obtain ⟨z, b⟩ := exists_compatible_of_det_pos (X := B) x (by rw [d]; exact_mod_cast hl.pos)
  obtain ⟨N, rfl⟩ : l ∣ N := by exact_mod_cast dvd_of_mul_left_dvd hlSqDvdN
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (int_prime_of_fact_prime l).ne_zero] at hlSqDvdN
  have u : IsUnit (reduceMod p B).det := by rw [det_reduce, d]; simpa
  have hRightNeZero := right_ne_zero_of_mul hNNeZero11
  have hNonCM := non_cm_of_affine_compatible S.cm b
  have U := (isUnit_iff_isUnit_det _).2 u
  rw [← det_conj U φ]
  refine ih N (lt_mul_of_one_lt_left hRightNeZero.bot_lt hl.one_lt) (x := z) hRightNeZero ?_ ⟨hNonCM, fun e => S.ne ?_, ?_, fun σ h => ?_⟩
  · rintro _ ⟨z', R, ⟨σ, f⟩, hPrimitive13, hCompatible15, rfl⟩
    obtain ⟨x', e⟩ := exists_conjugate_j σ x
    obtain ⟨B', b', d', g'⟩ := exists_conjugate_prime_step hC hI S.cm g b d e f
    obtain ⟨E, pE, hECompat⟩ := exists_primitive_compatible2 ((affineCompatible_adjugate2 b').mul_comp2 (hCompatible15.mul_comp2 b))
    obtain ⟨W, hWSpec21, hWEq24, k⟩ := exists_transport_between_prime_steps S.cm g g' ⟨σ, e⟩ b b' d d' pE hECompat w hlDvd
    have h := hN _ ⟨x', E, ⟨σ, e⟩, pE, hECompat, rfl⟩
    rw [Nat.cast_mul] at h
    by_cases v : (l : ℤ) ^ 2 ∣ E.det
    · obtain ⟨V, hVMobius, -, hVSpec⟩ := exists_compatible_div_of_reduction_zero hWSpec21 (k v)
      rw [← hWEq24, hVSpec, sq, mul_assoc, mul_dvd_mul_iff_left (int_prime_of_fact_prime l).ne_zero] at h
      exact (primitive_det_dvd hNonCM hPrimitive13 hCompatible15 hVMobius).trans (dvd_of_mul_left_dvd h)
    refine (primitive_det_dvd hNonCM hPrimitive13 hCompatible15 hWSpec21).trans (hWEq24 ▸ ?_)
    by_cases v' : (l : ℤ) ∣ E.det
    · obtain ⟨m, hm⟩ := v'
      rw [hm, sq, mul_dvd_mul_iff_left (int_prime_of_fact_prime l).ne_zero] at v
      rw [hm, mul_dvd_mul_iff_left (int_prime_of_fact_prime l).ne_zero] at h
      exact hm ▸ ((int_prime_of_fact_prime l).coprime_iff_not_dvd.2 v).mul_dvd hlSqDvdN h
    · exact ((int_prime_of_fact_prime l).coprime_iff_not_dvd.2 v').symm.dvd_of_dvd_mul_left h
  · rw [← U.mul_right_eq_zero, ← nonsing_inv_mul_cancel_right _ (reduceMod p B * φ) u, e, Matrix.zero_mul]
  · rw [trace_mul_cycle, nonsing_inv_mul _ u, Matrix.one_mul, S.tr]
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    have e := a ▸ conjugate_j_of_translation r
    obtain ⟨z', f⟩ := exists_conjugate_j σ z
    obtain ⟨B', b', d', g'⟩ := exists_conjugate_prime_step hC hI S.cm g b d e f
    obtain ⟨W, hWSpec21, hWEq24, -⟩ := exists_transport_between_prime_steps S.cm g g' ⟨σ, e⟩ b b' d d' (primitive_of_squarefree_det (by simp)) (affine_compatible_one3 _) w hlDvd
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := exists_intertwiner_of_fixed_j hC hI S.cm b (primitive_of_squarefree_det (d ▸ (int_prime_of_fact_prime l).squarefree)) a r
      (f.trans (modularJ_eq hWSpec21 (by simp [hWEq24])).symm)
    refine ⟨Q, Q', M', c, a1, a2, r', U.mul_right_cancel ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, o, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u]
    rw [← Matrix.mul_assoc, o, Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, smul_comm]

omit [Fact p.Prime] in
theorem compatibleNonCM_of_ext (hE : Ext) : CompatibleNonCMWitnessExists := fun p _ K _ _ ι x φ _ S => by
  obtain ⟨j, hj⟩ := (hE K ι).2 (modularJ x) fun σ h => by
    obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
    rw [conjugate_j_of_translation r, a]
  have f : {n | HasPrimitiveIsogenyOfDet x n}.Finite := (Set.finite_iUnion (f := fun ι' : K →+* ℂ =>
    {n | ∃ y Y, ι' j = modularJ y ∧ IsPrimitiveMatrix Y ∧ IsMobiusTransform Y x y ∧ Y.det = n}) fun ι' => Set.Subsingleton.finite (by
      rintro _ ⟨y, Y, a, b, c, rfl⟩ _ ⟨y', Y', a', b', c', rfl⟩
      obtain ⟨Z, u, v, w⟩ := move (σ := .refl _) hI S.cm c rfl (a.symm.trans a')
      exact v ▸ Int.dvd_antisymm u.1.le c'.1.le (primitive_det_dvd S.cm (w b) u c') (primitive_det_dvd S.cm b' c' u))).subset
    fun n ⟨y, Y, ⟨σ, a⟩, b⟩ => Set.mem_iUnion.2 ⟨σ.toRingHom.comp ι, y, Y, by simp [hj, a], b⟩
  refine exists_reduced_interpretation hC hI (∏ n ∈ f.toFinset, n).natAbs (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n h => ?_))
    (fun n h => Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 h))) S
  obtain ⟨_, _, _, _, c, rfl⟩ := f.mem_toFinset.1 h
  exact c.1.ne'

omit [Fact p.Prime] in
theorem dual_holds : Dual := fun p hp K _ _ ι x φ _ S d0 ce => by
  obtain ⟨B, d, hBSpec, hkNe6⟩ := exists_kernel_matrix_of_det_eq_zero d0
  obtain ⟨z, b⟩ := exists_compatible_of_det_pos (X := B) x (by rw [d]; exact_mod_cast hp.out.pos)
  have hNonCM := non_cm_of_affine_compatible S.cm b
  have pB := primitive_of_squarefree_det (d ▸ (int_prime_of_fact_prime p).squarefree)
  refine ⟨z, !![0, 0; 1, 0], B, ⟨hNonCM, fun e => by simpa using congrFun (congrFun e 1) 0, by simp, fun σ h => ?_⟩,
    by simp, criterion_of_squarefree_ord_compl hC hI hNonCM ?_, b, d⟩
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    obtain ⟨z', f⟩ := exists_conjugate_j σ z
    obtain ⟨-, -, M', Y, m, -, -, -, y, hYSpec39, m0, o⟩ := exists_conjugate_translationBound hC hI S.cm b r f
    have U := (isUnit_iff_isUnit_det _).2 r.2.2.1
    obtain ⟨W, hWSpec21, -, hWEq24⟩ := exists_compatible_div_of_reduction_zero (l := p) (y.mul_comp2 (a ▸ affineCompatible_adjugate2 b)) (by
      rw [reduceMod_mul2, reduce_adjugate]
      refine target_matches (mt U.mul_right_eq_zero.1 S.ne) ?_ ?_
      · rw [← smul_eq_zero_iff_right m0, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← o, Matrix.mul_assoc, hkNe6,
          Matrix.mul_zero]
      · rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, hkNe6, Matrix.zero_mul, smul_zero])
    rw [det_mul, det_adjugate_two, hYSpec39, d, ← sq, left_eq_mul₀ (pow_ne_zero 2 (int_prime_of_fact_prime p).ne_zero)] at hWEq24
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := exists_intertwiner_of_fixed_j hC hI S.cm b pB a r (f.trans (modularJ_eq hWSpec21 hWEq24).symm)
    have e : M' 0 1 = 0 := by_contra fun e => periods_ne_zero (l := p) pB (ext fun i j => by
      have := congrFun (congrFun o 0) j
      simp only [mul_apply, Matrix.smul_apply, Fin.sum_univ_two, hBSpec, Pi.zero_apply, mul_zero, zero_mul, zero_add, smul_zero,
        mul_eq_zero_iff_left e] at this
      fin_cases i
      exacts [congrFun hBSpec j, this])
    have n : M' 0 0 ≠ 0 := fun n => r'.2.2.1.ne_zero (by simp [det_fin_two, e, n])
    refine ⟨Q, Q', M', M' 1 1 / M' 0 0, a1, a2, r', ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, e, n]
  · rintro _ ⟨z', R, ⟨σ, f⟩, hPrimitive13, hCompatible15, rfl⟩
    obtain ⟨x', e⟩ := exists_conjugate_j σ x
    obtain ⟨B', b', d', -⟩ := move hI S.cm b e f
    obtain ⟨E, pE, hECompat⟩ := exists_primitive_compatible2 ((affineCompatible_adjugate2 b').mul_comp2 (hCompatible15.mul_comp2 b))
    refine (squarefree_det_ord_compl ce ⟨x', E, ⟨σ, e⟩, pE, hECompat, rfl⟩).squarefree_of_dvd ((Nat.ordCompl_dvd_ordCompl_of_dvd
      (Int.natAbs_dvd_natAbs.2 (primitive_det_dvd hNonCM hPrimitive13 hCompatible15 (b'.mul_comp2 (hECompat.mul_comp2 (affineCompatible_adjugate2 b))))) p).trans (dvd_of_eq ?_))
    rw [det_mul, det_mul, det_adjugate_two, d', d, Int.natAbs_mul, Int.natAbs_mul, Nat.ordCompl_mul, Nat.ordCompl_mul]
    simp [hp.out.factorization_self, Nat.div_self hp.out.pos]

end LargeGaloisImages.D
