/- Reading edition
Uses the resultant of a primitive separable model and its derivative to control the fibres
where both vanish, bounding degrees of Sylvester entries and checking nonvanishing
specializations.
-/

module
public import P.Arithmetic.P.PlaneModelFinitenessAndPointReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves

open Polynomial IntermediateField

namespace SingularFibreBound

theorem natDegree_det_le3 {R : Type*} [CommRing R] {k n : ℕ} (M : Matrix (Fin k) (Fin k) R[X])
    (h : ∀ i j, (M i j).natDegree ≤ n) : M.det.natDegree ≤ k * n := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hPermProductDegreeLe : (∏ i, M (σ i) i).natDegree ≤ k * n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => h _ _
      _ = k * n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using hPermProductDegreeLe
  · simpa using hPermProductDegreeLe

theorem sylvester_entry_natDegree_le {R : Type*} [CommRing R] {f g : R[X][X]} {n : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ n) (hg : ∀ i, (g.coeff i).natDegree ≤ n) (m d : ℕ)
    (i j : Fin (m + d)) : (sylvester f g m d i j).natDegree ≤ n := by
  induction j using Fin.addCases with
  | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs <;> simp [hg]
  | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs <;> simp [hf]

theorem natDegree_coeff_derivative_le2 {R : Type*} [CommRing R] {G : R[X][X]} {n : ℕ}
    (hG : ∀ i, (G.coeff i).natDegree ≤ n) (i : ℕ) : ((derivative G).coeff i).natDegree ≤ n := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : R[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hG _

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem algebraMap_aeval_gen (t : K) (p : F[X]) :
    algebraMap F⟮t⟯ K (aeval (AdjoinSimple.gen F t) p) = aeval t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem aeval_gen_injective2 {t : K} (ht : Transcendental F t) :
    Function.Injective (aeval (R := F) (AdjoinSimple.gen F t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp ht
  simpa [algebraMap_aeval_gen] using congrArg (algebraMap F⟮t⟯ K) hpq

theorem model_separable [CharZero F] {G : F[X][X]} {t y : K} (hG : ArithmeticResults.Curves2.importedIsModel G t y) :
    (G.map (aeval (AdjoinSimple.gen F t)).toRingHom).Separable := by
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := aeval_gen_injective2 hG.transcendental
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have hAevalMapEqZero : aeval y (G.map φ) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hG.root using 2
    exact RingHom.ext fun p => algebraMap_aeval_gen t p
  have hMapNeZero : G.map φ ≠ 0 := by
    intro h
    have := hG.natDegree_pos
    rw [← natDegree_map_eq_of_injective hinj, h, natDegree_zero] at this
    exact lt_irrefl _ this
  have hint : IsIntegral F⟮t⟯ y := IsAlgebraic.isIntegral ⟨_, hMapNeZero, hAevalMapEqZero⟩
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have hIndexWeightEq : (minpoly F⟮t⟯ y).natDegree = (G.map φ).natDegree := by
    rw [← adjoin.finrank hint, htop, finrank_top', natDegree_map_eq_of_injective hinj, hG.natDegree_eq]
  obtain ⟨q, hq⟩ := minpoly.dvd F⟮t⟯ y hAevalMapEqZero
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    exact hMapNeZero (by simpa using hq)
  have hQDegreeZero : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) hQNeZero] at this
    omega
  have hc : q.coeff 0 ≠ 0 := by
    intro h
    exact hQNeZero (by rw [eq_C_of_natDegree_eq_zero hQDegreeZero, h, map_zero])
  rw [hq, eq_C_of_natDegree_eq_zero hQDegreeZero, Separable, derivative_mul, derivative_C, mul_zero, add_zero,
    isCoprime_mul_unit_right (isUnit_C.mpr (Ne.isUnit hc))]
  exact (minpoly.irreducible hint).separable

theorem resultant_derivative_ne_zero4 [CharZero F] {G : F[X][X]} {t y : K} (hG : ArithmeticResults.Curves2.importedIsModel G t y) :
    G.resultant (derivative G) ≠ 0 := by
  intro h
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := aeval_gen_injective2 hG.transcendental
  have := resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree φ
  rw [h, map_zero, ← natDegree_map_eq_of_injective hinj G,
    ← natDegree_map_eq_of_injective hinj (derivative G), ← derivative_map] at this
  exact Polynomial.resultant_ne_zero _ _ (model_separable hG) this

theorem resultant_eval_eq_zero_of_singular {G : F[X][X]} (hm : G.natDegree ≠ 0) {a b : F} (h₁ : G.evalEval a b = 0)
    (h₂ : (derivative G).evalEval a b = 0) : (G.resultant (derivative G)).eval a = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ :=
    exists_mul_add_mul_eq_C_resultant G (derivative G) le_rfl le_rfl (Or.inl hm)
  have := congrArg (evalEval a b) hpq
  simp only [evalEval, eval_add, eval_mul, eval_C] at this h₁ h₂
  rw [← this, h₁, h₂, zero_mul, zero_mul, add_zero]

theorem eval_map_evalRingHom (G : F[X][X]) (a b : F) : (G.map (evalRingHom a)).eval b = G.evalEval a b := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp [evalEval]

theorem map_eval_ne_zero_of_primitive {G : F[X][X]} (hprim : G.IsPrimitive) (a : F) :
    G.map (evalRingHom a) ≠ 0 := by
  intro h
  have hdvd : C (X - C a) ∣ G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [dvd_iff_isRoot]
    simpa [coeff_map] using congrArg (coeff · i) h
  exact not_isUnit_X_sub_C a (hprim _ hdvd)

end SingularFibreBound

open SingularFibreBound in
theorem singular_fibres_bounded : SingularFibreBound := by
  intro F K _ _ _ _ G t y n hG hIndexWeightEq hprim
  classical
  set R := G.resultant (derivative G)
  have hR : R ≠ 0 := resultant_derivative_ne_zero4 hG
  have hm := hG.natDegree_pos
  have hmn : G.natDegree ≤ n := hIndexWeightEq.1
  have hRDegreeLe : R.natDegree ≤ (2 * n - 1) * n := by
    have hd : (derivative G).natDegree ≤ G.natDegree - 1 := natDegree_derivative_le G
    calc R.natDegree ≤ (G.natDegree + (derivative G).natDegree) * n :=
          natDegree_det_le3 _ (sylvester_entry_natDegree_le hIndexWeightEq.2 (natDegree_coeff_derivative_le2 hIndexWeightEq.2) _ _)
      _ ≤ (2 * n - 1) * n := Nat.mul_le_mul_right _ (by omega)
  set T : Finset (F × F) := R.roots.toFinset.biUnion fun a =>
    (G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)
  have hsub : {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0} ⊆ (T : Set (F × F)) := by
    rintro ⟨a, b⟩ ⟨h₁, h₂⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨a, ?_, Finset.mem_image.2 ⟨b, ?_, rfl⟩⟩
    · rw [Multiset.mem_toFinset, mem_roots hR]
      exact resultant_eval_eq_zero_of_singular hm.ne' h₁ h₂
    · rw [Multiset.mem_toFinset, mem_roots (map_eval_ne_zero_of_primitive hprim a), IsRoot, eval_map_evalRingHom]
      exact h₁
  have hcard : T.card ≤ n ^ 2 * (2 * n - 1) := by
    calc T.card ≤ ∑ a ∈ R.roots.toFinset, ((G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ R.roots.toFinset, n := Finset.sum_le_sum fun a _ => Finset.card_image_le.trans
          ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hmn)))
      _ = R.roots.toFinset.card * n := by simp
      _ ≤ R.natDegree * n := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
      _ ≤ (2 * n - 1) * n * n := Nat.mul_le_mul_right _ hRDegreeLe
      _ = n ^ 2 * (2 * n - 1) := by ring
  calc _ ≤ (T : Set (F × F)).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) := by exact_mod_cast hcard
    _ = _ := by push_cast [ENat.natCast_sub]; rfl

end ArithmeticCore.HankelDeterminantsAndCurves
