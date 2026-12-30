import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section Derivations
variable {K : Type} [Field K]

theorem coeff_innerDerivative_eq (u : K[X][X]) (n : ℕ) : (dT u).coeff n = derivative (u.coeff n) := by
  simp only [dT, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

theorem innerDerivative_zero : dT (0 : K[X][X]) = 0 :=
  Polynomial.ext fun n => by rw [coeff_innerDerivative_eq, coeff_zero, derivative_zero]

theorem coeffDerivation_add (a b : K[X][X]) : dT (a + b) = dT a + dT b :=
  Polynomial.ext fun n => by simp only [coeff_innerDerivative_eq, coeff_add, derivative_add]

theorem coeffDerivation_mul (a b : K[X][X]) : dT (a * b) = dT a * b + a * dT b :=
  Polynomial.ext fun n => by
    simp only [coeff_innerDerivative_eq, coeff_add, coeff_mul, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem coeffDerivation_C₂ (q : K[X]) : dT (C q) = C (derivative q) :=
  Polynomial.ext fun n => by
    rw [coeff_innerDerivative_eq, coeff_C, coeff_C]
    split_ifs <;> simp

theorem natDegree_innerDerivative_le (Q : K[X][X]) : (dT Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [coeff_innerDerivative_eq, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

variable (G : K[X][X])

theorem dZero_add (a b : K[X][X]) : dZero G (a + b) = dZero G a + dZero G b := by
  simp only [dZero, coeffDerivation_add, derivative_add]; ring

theorem dZero_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    dZero G (∑ i ∈ s, f i) = ∑ i ∈ s, dZero G (f i) :=
  map_sum (AddMonoidHom.mk' (dZero G) (dZero_add G)) f s

theorem dZero_mul (a b : K[X][X]) : dZero G (a * b) = dZero G a * b + a * dZero G b := by
  simp only [dZero, coeffDerivation_mul, derivative_mul]; ring

theorem dZero_C (q : K[X]) : dZero G (C q) = derivative G * C (derivative q) := by
  simp only [dZero, coeffDerivation_C₂, derivative_C]; ring

theorem dZero_one : dZero G 1 = 0 := by
  simpa using dZero_C G 1

theorem dZero_self : dZero G G = 0 := by
  simp only [dZero]; ring

variable {G}

theorem dvd_weight_mul {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * dZero G x - (a : K[X][X]) * x * dZero G (derivative G))
    (hy : G ∣ derivative G * dZero G y - (b : K[X][X]) * y * dZero G (derivative G)) :
    G ∣ derivative G * dZero G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * dZero G (derivative G) := by
  have h : derivative G * dZero G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * dZero G (derivative G) =
      (derivative G * dZero G x - (a : K[X][X]) * x * dZero G (derivative G)) * y +
        x * (derivative G * dZero G y - (b : K[X][X]) * y * dZero G (derivative G)) := by
    rw [dZero_mul]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem dvd_weight_pow {x : K[X][X]}
    (hx : G ∣ derivative G * dZero G x - ((1 : ℕ) : K[X][X]) * x * dZero G (derivative G)) (k : ℕ) :
    G ∣ derivative G * dZero G (x ^ k) - (k : K[X][X]) * x ^ k * dZero G (derivative G) := by
  induction k with
  | zero => simp [dZero_one]
  | succ k ih => rw [pow_succ]; exact dvd_weight_mul ih hx

end Derivations

section Homogenize
variable {K : Type} [Field K]

def homogenizedEval (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem dvd_homogenizedEval_innerDerivative {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * dZero G u - u * dZero G (derivative G)) (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ homogenizedEval N u (derivative G) Q) :
    G ∣ homogenizedEval N u (derivative G) (dT Q) := by
  have hu : G ∣ derivative G * dZero G u - ((1 : ℕ) : K[X][X]) * u * dZero G (derivative G) := by
    simpa using hD
  have hgw : G ∣ derivative G * dZero G (derivative G) -
      ((1 : ℕ) : K[X][X]) * derivative G * dZero G (derivative G) := by simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ derivative G * dZero G (u ^ i * derivative G ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * dZero G (derivative G) := by
    intro i hi
    have h := dvd_weight_mul (dvd_weight_pow hu i) (dvd_weight_pow hgw (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ dZero G (homogenizedEval N u (derivative G) Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, dZero_mul, dZero_self, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : derivative G ^ 2 * homogenizedEval N u (derivative G) (dT Q) =
      derivative G * dZero G (homogenizedEval N u (derivative G) Q) -
        (N : K[X][X]) * homogenizedEval N u (derivative G) Q * dZero G (derivative G) -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (derivative G * dZero G (u ^ i * derivative G ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * dZero G (derivative G)) := by
    simp only [homogenizedEval, dZero_sum, coeff_innerDerivative_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dZero_mul G (C (Q.coeff i)), dZero_C]
    ring
  have h2 : G ∣ derivative G ^ 2 * homogenizedEval N u (derivative G) (dT Q) := by
    rw [key]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _) ?_)
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _
  rcases hP.dvd_or_dvd h2 with h | h
  · exact absurd (hP.dvd_of_dvd_pow h) hg
  · exact h

theorem div_pow_mul_pow_of_le {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  have hn : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hn, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem map_homogenizedEval {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X]) (hg : φ g ≠ 0)
    (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (homogenizedEval N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [homogenizedEval, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← div_pow_mul_pow_of_le (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem eval_innerDerivative_eq_zero {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * dZero G u - u * dZero G (derivative G)) (Q : K[X][X])
    (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (dT Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ homogenizedEval Q.natDegree u (derivative G) Q := by
    rw [← hφ, map_homogenizedEval φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (dvd_homogenizedEval_innerDerivative hP hg hD _ Q h1)
  rw [map_homogenizedEval φ u _ (dT Q) hg0 _ (natDegree_innerDerivative_le Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end Homogenize

section Kernel

theorem exists_dvd_sub_of_ringHom {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * dZero G u - u * dZero G (derivative G))
    (hex : ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    ∃ c : K, G ∣ u - C (C c) * derivative G := by
  classical
  set e := φ u / φ (derivative G) with he
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have hS : ∃ m, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ (φ.comp C) e = 0 := by
    obtain ⟨Q, hQ, hv⟩ := hex
    exact ⟨_, Q, hQ, rfl, hv⟩
  have hmin : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (φ.comp C) e = 0 → Nat.find hS ≤ Q.natDegree :=
    fun Q hQ hv => Nat.find_min' hS ⟨Q, hQ, rfl, hv⟩
  have hT : ∃ k, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = Nat.find hS ∧ Q.eval₂ (φ.comp C) e = 0 ∧
      Q.leadingCoeff.natDegree = k := by
    obtain ⟨Q, hQ, hd, hv⟩ := Nat.find_spec hS
    exact ⟨_, Q, hQ, hd, hv, rfl⟩
  obtain ⟨Q, hQ, hd, hv, hk⟩ := Nat.find_spec hT
  have hmin2 : ∀ Q' : K[X][X], Q' ≠ 0 → Q'.natDegree = Nat.find hS → Q'.eval₂ (φ.comp C) e = 0 →
      Nat.find hT ≤ Q'.leadingCoeff.natDegree :=
    fun Q' h1 h2 h3 => Nat.find_min' hT ⟨Q', h1, h2, h3, rfl⟩
  have hdT : dT Q = 0 := by
    by_contra h
    have hv' := eval_innerDerivative_eq_zero φ hφ hP hg hD Q hv
    have hd' : (dT Q).natDegree = Nat.find hS :=
      le_antisymm ((natDegree_innerDerivative_le Q).trans hd.le) (hmin _ h hv')
    have hlc : (dT Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, coeff_innerDerivative_eq]
    have hne : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      hne (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := hmin2 _ h hd' hv'
    rw [hlc] at h4
    omega
  have hconst : ∀ i, Q.coeff i = C ((Q.coeff i).coeff 0) := fun i => by
    have h : derivative (Q.coeff i) = 0 := by rw [← coeff_innerDerivative_eq, hdT, coeff_zero]
    exact eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)
  obtain ⟨P0, hQP⟩ : ∃ P0 : K[X], Q = P0.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      rw [coeff_map, coeff_map, constantCoeff_apply, ← hconst]⟩
  have hP0 : P0 ≠ 0 := by
    rintro rfl
    exact hQ (by rw [hQP, Polynomial.map_zero])
  have hdeg : P0.natDegree = Nat.find hS := by
    rw [← hd, hQP, natDegree_map_eq_of_injective C_injective]
  have hv0 : P0.eval₂ ((φ.comp C).comp C) e = 0 := by
    rw [← eval₂_map, ← hQP]
    exact hv
  have hpos : 0 < Nat.find hS := by
    by_contra h0
    have h00 : Q.natDegree = 0 := by omega
    have hc := hv
    rw [eq_C_of_natDegree_eq_zero h00, eval₂_C] at hc
    exact hQ (by rw [eq_C_of_natDegree_eq_zero h00, hC _ ((hφ _).mp hc), map_zero])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P0 (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hfac : (X - C r) * (P0 /ₘ (X - C r)) = P0 := mul_divByMonic_eq_iff_isRoot.mpr hr
  set P1 := P0 /ₘ (X - C r)
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at hv0
  rcases mul_eq_zero.mp hv0 with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    have he' : e = φ (C (C r)) := sub_eq_zero.mp h
    rw [he, div_eq_iff hg0] at he'
    rw [map_sub, map_mul, sub_eq_zero]
    exact he'
  · exfalso
    have hP1 : P1 ≠ 0 := fun h1 => hP0 (by rw [← hfac, h1, mul_zero])
    have hQ1 : P1.map C ≠ 0 := fun h1 =>
      hP1 (Polynomial.map_injective _ C_injective (by rw [h1, Polynomial.map_zero]))
    have hv1 : (P1.map C).eval₂ (φ.comp C) e = 0 := by
      rw [eval₂_map]
      exact h
    have h5 := hmin _ hQ1 hv1
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have h6 : P0.natDegree = P1.natDegree + 1 := by
      rw [← hfac, natDegree_mul (X_sub_C_ne_zero r) hP1, natDegree_X_sub_C]
      omega
    omega

theorem exists_eval₂_div_eq_zero {K : Type} [Field K] {G : K[X][X]} (hmon : G.Monic) {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' hmon
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G := fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have hnli : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · have h1 := congrArg (fun p : K[X][X] => p.coeff (i₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using h1
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have hterm : ∀ i : Fin (pb.dim + 1), α (c i • v i) =
        α (AdjoinRoot.mk G (C (c i))) * (α (AdjoinRoot.mk G a) ^ (i : ℕ) *
          α (AdjoinRoot.mk G b) ^ (pb.dim - i)) := fun i => by
      simp only [v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow, AdjoinRoot.mk_C]
    have hsum := congrArg α hc
    rw [map_sum, map_zero] at hsum
    simp only [hterm] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, div_pow_mul_pow_of_le hb (Nat.lt_succ_iff.mp i.is_lt)]

theorem kernel_char_zero : KernelCharZero := by
  intro K _ _ _ G u hmon hirr hD
  have hP : Prime G := hirr.prime
  have hdeg : G.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero h, ← h, Polynomial.Monic.coeff_natDegree hmon, C_1]
      exact isUnit_one)
  have hg : ¬ G ∣ derivative G := fun h => by
    have hne : derivative G ≠ 0 := fun h0 => hdeg (derivative_eq_zero.mp h0)
    have h1 := natDegree_le_of_dvd h hne
    have h2 := natDegree_derivative_lt hdeg
    omega
  have hC : ∀ q : K[X], G ∣ C q → q = 0 := fun q h => by
    by_contra hq
    have h1 := natDegree_le_of_dvd h (C_ne_zero.mpr hq)
    rw [natDegree_C] at h1
    omega
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hP
  let α : AdjoinRoot G →+* FractionRing (AdjoinRoot G) := algebraMap _ _
  have hφ : ∀ x, (α.comp (AdjoinRoot.mk G)) x = 0 ↔ G ∣ x := fun x => by
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _), AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact exists_dvd_sub_of_ringHom _ hφ hP hg hC hD (exists_eval₂_div_eq_zero hmon α u _ hg0)

end Kernel

end AbcNumberFields.D
