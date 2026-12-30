import AbcConjecture.NumberFields.CurveHeightBound.WittAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

variable {K : Type} [Field K]

def homogeniseToDegree (d : ℕ) (c : K[X]) : BinaryFormRing K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem weight_one_fin_two (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem degree_fin_two (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact weight_one_fin_two m

theorem exps_of_mem_support {F : BinaryFormRing K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← weight_one_fin_two]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem dehomogeniseForm_monomial (m : Fin 2 →₀ ℕ) (c : K) : dehomogeniseForm (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [dehomogeniseForm, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem dehomogeniseForm_eq_sum (F : BinaryFormRing K) : dehomogeniseForm F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [dehomogeniseForm, map_sum]
  exact Finset.sum_congr rfl fun m _ => dehomogeniseForm_monomial m _

theorem dehomogeniseForm_mul (F F' : BinaryFormRing K) : dehomogeniseForm (F * F') = dehomogeniseForm F * dehomogeniseForm F' := map_mul _ _ _

theorem isHomogeneous_homogeniseToDegree (d : ℕ) (c : K[X]) : (homogeniseToDegree d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [degree_fin_two]; simp at hj ⊢; omega

theorem dehomogeniseForm_homogeniseToDegree {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : dehomogeniseForm (homogeniseToDegree d c) = c := by
  have e : dehomogeniseForm (homogeniseToDegree d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [homogeniseToDegree, dehomogeniseForm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change dehomogeniseForm _ = _
    rw [dehomogeniseForm_monomial]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem natDegree_dehomogeniseForm_le {F : BinaryFormRing K} {d : ℕ} (hF : F.IsHomogeneous d) : (dehomogeniseForm F).natDegree ≤ d := by
  rw [dehomogeniseForm_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := exps_of_mem_support hF hm; omega

theorem coeff_dehomogeniseForm_top {F : BinaryFormRing K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (dehomogeniseForm F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [dehomogeniseForm_eq_sum, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := exps_of_mem_support hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem natDegree_dehomogeniseForm {F : BinaryFormRing K} {d : ℕ} (hF : F.IsHomogeneous d) (h01 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (dehomogeniseForm F).natDegree = d :=
  le_antisymm (natDegree_dehomogeniseForm_le hF) (le_natDegree_of_ne_zero (by rwa [coeff_dehomogeniseForm_top hF]))

def toFrac : K[X] →+* FractionRing (BinaryFormRing K) :=
  eval₂RingHom ((algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K))).comp MvPolynomial.C)
    (algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 1) /
      algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 0))

theorem algebraMap_X_zero_ne_zero : algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (BinaryFormRing K) (FractionRing (BinaryFormRing K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem algebraMap_eq_of_isHomogeneous {F : BinaryFormRing K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) F =
      algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 0) ^ d * toFrac (dehomogeniseForm F) := by
  have hx := (algebraMap_X_zero_ne_zero : algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [dehomogeniseForm_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := exps_of_mem_support hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [toFrac, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem eq_of_dehomogeniseForm_eq {F F' : BinaryFormRing K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : dehomogeniseForm F = dehomogeniseForm F') : F = F' :=
  IsFractionRing.injective (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (by
    rw [algebraMap_eq_of_isHomogeneous hF, algebraMap_eq_of_isHomogeneous hF', h])

theorem homogeniseToDegree_dvd {D : BinaryFormRing K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ dehomogeniseForm D) :
    homogeniseToDegree h.natDegree h ∣ D := by
  by_cases h0 : dehomogeniseForm D = 0
  · have : D = 0 := eq_of_dehomogeniseForm_eq hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [dehomogeniseForm])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have hh0 : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have hdeg : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul hh0 hk0, ← hk]; exact natDegree_dehomogeniseForm_le hD
  refine ⟨homogeniseToDegree (δ - h.natDegree) k, eq_of_dehomogeniseForm_eq hD ?_ ?_⟩
  · have := (isHomogeneous_homogeniseToDegree h.natDegree h).mul (isHomogeneous_homogeniseToDegree (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [dehomogeniseForm_mul, dehomogeniseForm_homogeniseToDegree le_rfl, dehomogeniseForm_homogeniseToDegree (by omega), hk]

theorem totalDegree_homogeniseToDegree {h : K[X]} (h0 : h ≠ 0) : (homogeniseToDegree h.natDegree h).totalDegree = h.natDegree :=
  (isHomogeneous_homogeniseToDegree _ _).totalDegree fun e => h0 (by
    have := dehomogeniseForm_homogeniseToDegree (c := h) le_rfl; rw [e] at this; rw [← this]; simp [dehomogeniseForm])

theorem coeff_dehomogenise (G : (BinaryFormRing K)[X]) (i : ℕ) : (dehomogenise₂ G).coeff i = dehomogeniseForm (G.coeff i) := by
  simp [dehomogenise₂, dehomogeniseForm]

theorem monic_dehomogenise {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) : (dehomogenise₂ G).Monic := hG.monic.map _

theorem natDegree_dehomogenise {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) : (dehomogenise₂ G).natDegree = N := by
  rw [dehomogenise₂, hG.monic.natDegree_map, hG.deg]

theorem scaleRoots_dehomogenise {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) :
    ((dehomogenise₂ G).map toFrac).scaleRoots (algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeff_dehomogenise, (monic_dehomogenise hG).natDegree_map, natDegree_dehomogenise hG]
  by_cases hi : i ≤ N
  · rw [algebraMap_eq_of_isHomogeneous (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [dehomogeniseForm]

theorem irreducible_dehomogenise {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (hi : Irreducible G) :
    Irreducible (dehomogenise₂ G) := by
  have hiL : Irreducible (G.map (algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((monic_dehomogenise hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := natDegree_dehomogenise hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have hprod : G.map (algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K))) =
      (f.map toFrac).scaleRoots (algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 0) ^ a) *
        (g.map toFrac).scaleRoots (algebraMap (BinaryFormRing K) (FractionRing (BinaryFormRing K)) (MvPolynomial.X 0) ^ a) := by
    rw [← scaleRoots_dehomogenise hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map toFrac).leadingCoeff, (hg.map toFrac).leadingCoeff, mul_one]; exact one_ne_zero
  rcases hiL.isUnit_or_isUnit hprod with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end AbcNumberFields.D
