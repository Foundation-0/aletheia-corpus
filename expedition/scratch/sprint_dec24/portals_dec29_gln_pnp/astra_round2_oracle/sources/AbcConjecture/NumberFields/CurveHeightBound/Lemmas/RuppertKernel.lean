import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IrreducibilityStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem coeff_innerDerivative_eq (u : K[X][X]) (i : ℕ) : (dT u).coeff i = derivative (u.coeff i) := by
  unfold dT
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeffDerivation_add (u v : K[X][X]) : dT (u + v) = dT u + dT v := by
  ext1 i; simp only [coeff_innerDerivative_eq, coeff_add, derivative_add]

private theorem coeffDerivation_mul (u v : K[X][X]) : dT (u * v) = dT u * v + u * dT v := by
  ext1 i
  simp only [coeff_innerDerivative_eq, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem coeffDerivation_C_C (c : K) : dT (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [coeff_innerDerivative_eq, coeff_C, coeff_zero]; split_ifs <;> simp

theorem coeffDerivation_map {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (dT u).map (mapRingHom f) = dT (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, coeff_innerDerivative_eq, coe_mapRingHom, derivative_map]

private theorem dZero_mul (G u v : K[X][X]) : dZero G (u * v) = dZero G u * v + u * dZero G v := by
  simp only [dZero, coeffDerivation_mul, derivative_mul]; ring

theorem dZero_C_C_mul (G u : K[X][X]) (c : K) : dZero G (C (C c) * u) = C (C c) * dZero G u := by
  rw [dZero_mul]; simp only [dZero, coeffDerivation_C_C, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem dZero_map {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (dZero G u).map (mapRingHom f) = dZero (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [dZero, Polynomial.map_sub, Polynomial.map_mul, coeffDerivation_map, derivative_map]

theorem ruppertEq_map {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : RuppertEq G u w) :
    RuppertEq (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold RuppertEq at h ⊢
  rw [derivative_map, ← dZero_map, ← dZero_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem ruppertEq_mul (G₁ G₂ : K[X][X]) :
    RuppertEq (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * dT G₁ - dT G₂ * derivative G₁))) +
        derivative G₂ * dZero (G₁ * G₂) (derivative G₁) - derivative G₁ * dZero (G₁ * G₂) (derivative G₂)) := by
  unfold RuppertEq
  simp only [dZero, coeffDerivation_mul, coeffDerivation_add, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem DegBox.mono {A A' T T' : ℕ} {u : K[X][X]} (h : DegBox A T u) (hA : A ≤ A') (hT : T ≤ T') :
    DegBox A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem DegBox.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : DegBox A₁ T₁ u) (hv : DegBox A₂ T₂ v) :
    DegBox (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 hv.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (hv.2 _))⟩

private theorem DegBox.add {A T : ℕ} {u v : K[X][X]} (hu : DegBox A T u) (hv : DegBox A T v) : DegBox A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 hv.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (hv.2 i))⟩

private theorem DegBox.neg {A T : ℕ} {u : K[X][X]} (hu : DegBox A T u) : DegBox A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem DegBox.sub {A T : ℕ} {u v : K[X][X]} (hu : DegBox A T u) (hv : DegBox A T v) : DegBox A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem DegBox.C_C_mul {A T : ℕ} {u : K[X][X]} (c : K) (hu : DegBox A T u) : DegBox A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem DegBox.derivative {A T : ℕ} {u : K[X][X]} (hu : DegBox A T u) : DegBox (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem DegBox.dT {A T : ℕ} {u : K[X][X]} (hu : DegBox A T u) : DegBox A T (dT u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [coeff_innerDerivative_eq, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [coeff_innerDerivative_eq]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem degBox_of_wt {a A n : ℕ} {u : K[X][X]} (hw : HasWeightedDegreeLE a (n : ℕ) u) (hA : u.natDegree ≤ A) : DegBox A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem derivative_ne_zero_of_monic {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem irrCharP_of : IrrCharP := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 hk1 hk2 hN hNp hwt
  have hdeg : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨w1, w2⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have b1 : DegBox G₁.natDegree (a * G₁.natDegree) G₁ := degBox_of_wt w1 le_rfl
  have b2 : DegBox G₂.natDegree (a * G₂.natDegree) G₂ := degBox_of_wt w2 le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, hdeg]
  have hg : derivative G ≠ 0 :=
    derivative_ne_zero_of_monic (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) hNp)
  refine ⟨hg, ?_⟩
  have hd2 : derivative G₂ ≠ 0 := derivative_ne_zero_of_monic h2 hk2 (hcast _ hk2 (by omega))
  have bG : DegBox N (a * N) G := by rw [hG, ← hdeg, mul_add]; exact b1.mul b2
  have bg := bG.derivative
  have btG := bG.dT
  have bd1 := b1.derivative
  have bd2 := b2.derivative
  have bu : DegBox (N - 1) (a * N) (derivative G₁ * G₂) := (bd1.mul b2).mono (by omega) (by omega)
  have bh : DegBox N (a * N) (derivative G₂ * dT G₁ - dT G₂ * derivative G₁) :=
    ((bd2.mul b1.dT).mono (by omega) (by omega)).sub ((b2.dT.mul bd1).mono (by omega) (by omega))
  have bδ1 : DegBox (N + G₁.natDegree) (a * N + a * G₁.natDegree) (dZero G (derivative G₁)) :=
    ((bg.mul bd1.dT).mono (by omega) (by omega)).sub ((btG.mul bd1.derivative).mono (by omega) (by omega))
  have bδ2 : DegBox (N + G₂.natDegree) (a * N + a * G₂.natDegree) (dZero G (derivative G₂)) :=
    ((bg.mul bd2.dT).mono (by omega) (by omega)).sub ((btG.mul bd2.derivative).mono (by omega) (by omega))
  have h2aN : 2 * a * N = a * N + a * N := by ring
  have t1 : DegBox (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * dT G₁ - dT G₂ * derivative G₁)) := ((bd1.mul bd2).mul bh).mono (by omega) (by omega)
  have t2 : DegBox (2 * N) (2 * a * N) (derivative G₂ * dZero G (derivative G₁)) :=
    (bd2.mul bδ1).mono (by omega) (by omega)
  have t3 : DegBox (2 * N) (2 * a * N) (derivative G₁ * dZero G (derivative G₂)) :=
    (bd1.mul bδ2).mono (by omega) (by omega)
  have bw : DegBox (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * dT G₁ - dT G₂ * derivative G₁))) + derivative G₂ * dZero G (derivative G₁) -
        derivative G₁ * dZero G (derivative G₂)) := by
    have t1' := t1.add t1
    rw [← two_mul] at t1'
    exact (t1'.neg.add t2).sub t3
  have hR := ruppertEq_mul G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, bd2.neg.mono (by omega) (by omega),
      (b2.C_C_mul _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr hd2)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, bw, hR, Or.inr hex⟩

end CharP

section CharZero

theorem irrCharZero_of : IrrCharZero := by
  intro hk L _ _ N G hmon hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := hmon.map _
  have hNb : (G.map (mapRingHom ι)).natDegree = N := by rw [hmon.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivative_ne_zero_of_monic hmb (by omega) (by rw [hNb]; exact_mod_cast (by omega : N ≠ 0))
  have hdg : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [hNb])
  constructor
  · intro u w hu hR
    have hRb := ruppertEq_map ι hR
    obtain ⟨cb, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have hzero : u.map (mapRingHom ι) - C (C cb) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [hNb]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans hdg))) (by omega)
    have hgL : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, hmon.coeff_natDegree, one_mul]
    have hco := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp hzero)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, hgL, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at hco
    have hN0 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have hcb' : cb = ι c := by
      rw [map_div₀, hco, map_natCast]
      exact (mul_div_cancel_right₀ cb (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← hcb', ← derivative_map]
      exact sub_eq_zero.mp hzero
    refine ⟨?_, c, hu'⟩
    unfold RuppertEq at hR
    rw [hu', dZero_C_C_mul] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left hmon.ne_zero
  · intro x y hy hxy
    have hxyb : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination hxyb⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [hNb]; exact lt_of_le_of_lt natDegree_map_le hy)
      have hy0' : y = 0 := hinj (by simpa using hy0)
      rw [hy0', zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right hmon.ne_zero, hy0'⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end AbcNumberFields.D
