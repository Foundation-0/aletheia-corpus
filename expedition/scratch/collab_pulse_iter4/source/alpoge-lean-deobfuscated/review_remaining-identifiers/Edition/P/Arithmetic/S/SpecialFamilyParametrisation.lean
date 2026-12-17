/- Reading edition
Shows two quadric relations force the Fermat-type octic sum to vanish, verifies an
explicit elliptic parametrisation satisfies them, and assembles the special family
parametrisation.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace special_family_parametrised

open Polynomial

theorem octic_sum_zero_of_quadrics {L : Type} [Field L] [CharZero L] (δ β γ A B C E : L) (hδ : δ ^ 2 = -2)
    (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4) (e1 : δ * A ^ 2 - γ ^ 2 * B ^ 2 = δ * β * (C * E))
    (e2 : δ * C ^ 2 + β ^ 2 * E ^ 2 = δ * γ * (A * B)) :
    A ^ 8 + B ^ 8 + C ^ 8 + E ^ 8 = 0 := by
  have f1 : A ^ 2 + δ * γ ^ 2 / 2 * B ^ 2 - β * C * E = 0 := by
    linear_combination (-δ / 2) * e1 + (A ^ 2 - β * C * E) / 2 * hδ
  have f2 : C ^ 2 - δ * β ^ 2 / 2 * E ^ 2 - γ * A * B = 0 := by
    linear_combination (-δ / 2) * e2 + (C ^ 2 - γ * A * B) / 2 * hδ
  have g1 : A ^ 4 + δ * γ ^ 2 * A ^ 2 * B ^ 2 - γ ^ 4 / 2 * B ^ 4
      - β ^ 2 * C ^ 2 * E ^ 2 = 0 := by
    linear_combination (A ^ 2 + δ * γ ^ 2 / 2 * B ^ 2 + β * C * E) * f1
      - B ^ 4 * γ ^ 4 / 4 * hδ
  have g2 : C ^ 4 - δ * β ^ 2 * C ^ 2 * E ^ 2 - β ^ 4 / 2 * E ^ 4
      - γ ^ 2 * A ^ 2 * B ^ 2 = 0 := by
    linear_combination (C ^ 2 - δ * β ^ 2 / 2 * E ^ 2 + γ * A * B) * f2
      - E ^ 4 * β ^ 4 / 4 * hδ
  linear_combination
    (A ^ 4 - γ ^ 4 / 2 * B ^ 4 + β ^ 2 * C ^ 2 * E ^ 2 - δ * γ ^ 2 * A ^ 2 * B ^ 2) * g1
    + (C ^ 4 - β ^ 4 / 2 * E ^ 4 + γ ^ 2 * A ^ 2 * B ^ 2 + δ * β ^ 2 * C ^ 2 * E ^ 2) * g2
    + A ^ 4 * B ^ 4 * γ ^ 4 * hδ - B ^ 8 / 4 * hγ
    + C ^ 4 * E ^ 4 * β ^ 4 * hδ - E ^ 8 / 4 * hβ

theorem param_satisfies_quadrics {L : Type} [Field L] [CharZero L] (δ β γ s κ r a b p y : L) (v : Fin 4 → L)
    (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    (hs : s ^ 2 * δ = γ ^ 2) (hκ : 4 * s * κ = δ * γ) (hr : r ^ 2 * β ^ 2 = δ * κ)
    (ha : a ^ 2 * δ = -(κ * β ^ 2)) (hb : b ^ 2 * κ = β ^ 2)
    (hy : y ^ 2 = (p - a) * (p + a) * (p - b) * (p + b))
    (h0 : v 0 = s * β * (p * (r * y) + (β ^ 2 - κ * p ^ 2)))
    (h1 : v 1 = β * (p * (r * y) - (β ^ 2 - κ * p ^ 2)))
    (h2 : v 2 = 2 * s * (β ^ 2 - κ * p ^ 2) * p) (h3 : v 3 = 2 * s * β * (r * y)) :
    (δ * v 0 ^ 2 - γ ^ 2 * v 1 ^ 2 = δ * β * (v 2 * v 3) ∧
      δ * v 2 ^ 2 + β ^ 2 * v 3 ^ 2 = δ * γ * (v 0 * v 1)) ∧
      v 0 ^ 8 + v 1 ^ 8 + v 2 ^ 8 + v 3 ^ 8 = 0 := by
  have e1 : δ * v 0 ^ 2 - γ ^ 2 * v 1 ^ 2 = δ * β * (v 2 * v 3) := by
    rw [h0, h1, h2, h3]
    linear_combination β ^ 2 * (p * (r * y) - (β ^ 2 - κ * p ^ 2)) ^ 2 * hs
  have e2 : δ * v 2 ^ 2 + β ^ 2 * v 3 ^ 2 = δ * γ * (v 0 * v 1) := by
    rw [h0, h1, h2, h3]
    linear_combination β ^ 2 * r ^ 2 * s * (4 * β ^ 2 * s - δ * γ * p ^ 2) * hy
      - s * ((p - a) * (p + a) * (p - b) * (p + b)) * (δ * γ * p ^ 2 - 4 * β ^ 2 * s) * hr
      + κ * s * ((p - b) * (p + b)) * (δ * γ * p ^ 2 - 4 * β ^ 2 * s) * ha
      + s * (β ^ 2 * κ + δ * p ^ 2) * (δ * γ * p ^ 2 - 4 * β ^ 2 * s) * hb
      + s * (κ * p ^ 2 - β ^ 2) * (β ^ 4 + δ * p ^ 4) * hκ
  exact ⟨⟨e1, e2⟩, octic_sum_zero_of_quadrics δ β γ _ _ _ _ hδ hβ hγ e1 e2⟩

theorem aeval_transcendental_ne_zero {k L : Type} [Field k] [Field L] [Algebra k L] {p : L}
    (hp : Transcendental k p) (Q : k[X]) (hQ : Q.eval 0 ≠ 0) : aeval p Q ≠ 0 :=
  fun h => hQ (by rw [transcendental_iff.1 hp Q h]; simp)

end special_family_parametrised

theorem special_family_parametrised : QuadricRealizationFromCurveModels := by
  intro hRoot hPeriod k _ _ _ δ β γ hδ hβ hγ
  have hBetaNe : β ≠ 0 := by rintro rfl; norm_num at hβ
  have hGammaNe : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have hDeltaNe : δ ≠ 0 := by rintro rfl; norm_num at hδ
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  have hs' : s ^ 2 * δ = γ ^ 2 := by rw [hs]; field_simp
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hGammaNe
    have h : γ ^ 2 = 0 := by rw [← hs']; ring
    simpa using h
  obtain ⟨κ, hκ⟩ : ∃ κ : k, 4 * s * κ = δ * γ := ⟨δ * γ / (4 * s), by field_simp⟩
  have hKappaNe : κ ≠ 0 := by
    rintro rfl
    apply mul_ne_zero hDeltaNe hGammaNe
    rw [← hκ]; ring
  have hKappaSq : κ ^ 2 = -δ / 8 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hGammaNe)
    linear_combination (-κ ^ 2) * hs' + δ / 16 * (4 * s * κ + δ * γ) * hκ
      + γ ^ 2 * δ / 16 * hδ
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(κ * β ^ 2) / δ) two_pos
  have ha' : a ^ 2 * δ = -(κ * β ^ 2) := by rw [ha]; field_simp
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 / κ) two_pos
  have hb' : b ^ 2 * κ = β ^ 2 := by rw [hb]; field_simp
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (δ * κ / β ^ 2) two_pos
  have hr' : r ^ 2 * β ^ 2 = δ * κ := by rw [hr]; field_simp
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply mul_ne_zero hKappaNe (pow_ne_zero 2 hBetaNe)
    linear_combination ha'
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    apply pow_ne_zero 2 hBetaNe
    linear_combination -hb'
  have hab : a ^ 2 ≠ b ^ 2 := by
    intro h
    have h7 : β ^ 2 * δ * 7 / 8 = 0 := by
      linear_combination κ * ha' - δ * hb' - δ * κ * h - β ^ 2 * hKappaSq
    simp [hBetaNe, hDeltaNe] at h7
  have hinj : Function.Injective ![a, -a, b, -b] := by
    have h1 : a ≠ -a := fun h => ha0 (by linear_combination h / 2)
    have h2 : b ≠ -b := fun h => hBNeZero (by linear_combination h / 2)
    have h3 : a ≠ b := fun h => hab (by rw [h])
    have h4 : a ≠ -b := fun h => hab (by rw [h]; ring)
    have h5 : -a ≠ b := fun h => hab (by rw [← h]; ring)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; simp [h1, h2, h1.symm, h2.symm, h3, h3.symm, h4, h4.symm, h5, h5.symm] at hij)
  set f : Polynomial k := ∏ i : Fin 4, (Polynomial.X - Polynomial.C (![a, -a, b, -b] i)) with hf
  have hsq : Squarefree f := (Polynomial.separable_prod_X_sub_C_iff.2 hinj).squarefree
  have hDegFour : f.natDegree = 4 := by
    rw [hf, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]; simp
  obtain ⟨L, _, _, p, y, hCurveField, hModelSpec⟩ := hPeriod k f hsq (by omega)
  have hgen : genus2 k L = 1 := by
    rw [hRoot k L f p y hsq (by omega) hModelSpec, hDegFour]
  have hy : y ^ 2 = (p - algebraMap k L a) * (p + algebraMap k L a) * (p - algebraMap k L b)
      * (p + algebraMap k L b) := by
    rw [hModelSpec.2.2.1, hf, map_prod]
    simp [Fin.prod_univ_four, sub_neg_eq_add]
  have hp : Transcendental k p := hModelSpec.1
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have mδ : algebraMap k L δ ^ 2 = -2 := by rw [← map_pow, hδ, map_neg, map_ofNat]
  have hBeta8 : algebraMap k L β ^ 8 = 4 := by rw [← map_pow, hβ, map_ofNat]
  have mγ : algebraMap k L γ ^ 8 = 4 := by rw [← map_pow, hγ, map_ofNat]
  have ms := congrArg (algebraMap k L) hs'
  have hKappaMap := congrArg (algebraMap k L) hκ
  have hRMap := congrArg (algebraMap k L) hr'
  have hAMap := congrArg (algebraMap k L) ha'
  have hBMap := congrArg (algebraMap k L) hb'
  simp only [map_mul, map_pow, map_neg, map_ofNat] at ms hKappaMap hRMap hAMap hBMap
  obtain ⟨v, hV0Eq, hv1, hV2Eq, hV3Eq⟩ : ∃ v : Fin 4 → L,
      v 0 = algebraMap k L s * algebraMap k L β * (p * (algebraMap k L r * y)
        + (algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2)) ∧
      v 1 = algebraMap k L β * (p * (algebraMap k L r * y)
        - (algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2)) ∧
      v 2 = 2 * algebraMap k L s * (algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2) * p ∧
      v 3 = 2 * algebraMap k L s * algebraMap k L β * (algebraMap k L r * y) :=
    ⟨![_, _, _, _], rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e1, e2⟩, hsum⟩ :=
    special_family_parametrised.param_satisfies_quadrics _ _ _ _ _ _ _ _ p y v mδ hBeta8 mγ
    ms hKappaMap hRMap hAMap hBMap hy hV0Eq hv1 hV2Eq hV3Eq
  refine ⟨L, inferInstance, inferInstance, v, hCurveField, hgen, ?_, ?_, ?_⟩
  · refine ⟨3, 2, fun halg => ?_⟩
    obtain ⟨c, hc⟩ := hCurveField.2 _ halg
    have hp0 : p ≠ 0 := hp.ne_zero
    have hD : algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2 ≠ 0 := by
      have := special_family_parametrised.aeval_transcendental_ne_zero hp
        (Polynomial.C (β ^ 2) - Polynomial.C κ * Polynomial.X ^ 2) (by simp [hBetaNe])
      simpa using this
    have h2s : 2 * algebraMap k L s ≠ 0 := by simp [hs0]
    have hV2Ne : v 2 ≠ 0 := by rw [hV2Eq]; exact mul_ne_zero (mul_ne_zero h2s hD) hp0
    rw [eq_div_iff hV2Ne, hV2Eq, hV3Eq] at hc
    have heq : algebraMap k L β * (algebraMap k L r * y)
        = algebraMap k L c * ((algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2) * p) := by
      apply mul_left_cancel₀ h2s
      linear_combination -hc
    set P : Polynomial k := Polynomial.C (δ * κ) * ((Polynomial.X - Polynomial.C a)
        * (Polynomial.X + Polynomial.C a) * (Polynomial.X - Polynomial.C b)
        * (Polynomial.X + Polynomial.C b)) - Polynomial.C (c ^ 2)
        * (Polynomial.C (β ^ 2) - Polynomial.C κ * Polynomial.X ^ 2) ^ 2 * Polynomial.X ^ 2
      with hP
    apply special_family_parametrised.aeval_transcendental_ne_zero hp P (by simp [hP, ha0, hBNeZero, hDeltaNe, hKappaNe])
    simp only [hP, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    linear_combination (-y ^ 2) * hRMap - algebraMap k L δ * algebraMap k L κ * hy
      + (algebraMap k L β * (algebraMap k L r * y)
        + algebraMap k L c * ((algebraMap k L β ^ 2 - algebraMap k L κ * p ^ 2) * p)) * heq
  · simp only [SatisfiesOcticQuadrics, Algebra.smul_def, map_mul, map_pow]
    exact ⟨e1, e2⟩
  · rw [Fin.sum_univ_four]; exact hsum

end ArithmeticCore.PlaneOctic2
