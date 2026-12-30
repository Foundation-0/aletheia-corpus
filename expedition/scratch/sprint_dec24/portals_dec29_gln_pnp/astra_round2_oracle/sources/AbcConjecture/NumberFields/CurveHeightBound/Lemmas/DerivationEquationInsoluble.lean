import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem coeff_innerDerivative_eq_derivative (u : K[X][X]) (n : ℕ) : (dt u).coeff n = derivative (u.coeff n) := by
  unfold dt
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem dt_add (u v : K[X][X]) : dt (u + v) = dt u + dt v := by
  ext1 n; simp only [coeff_innerDerivative_eq_derivative, coeff_add, derivative_add]

private theorem innerDerivative_neg (u : K[X][X]) : dt (-u) = -dt u := by
  ext1 n; simp only [coeff_innerDerivative_eq_derivative, coeff_neg, derivative_neg]

private theorem derivT_mul (u v : K[X][X]) : dt (u * v) = dt u * v + u * dt v := by
  ext1 n
  simp only [coeff_innerDerivative_eq_derivative, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem innerDerivative_C (f : K[X]) : dt (C f) = C (derivative f) := by
  ext1 n; rw [coeff_innerDerivative_eq_derivative, coeff_C, coeff_C]; split_ifs <;> simp

private theorem d0_add (G u v : K[X][X]) : d0 G (u + v) = d0 G u + d0 G v := by
  simp only [d0, dt_add, derivative_add]; ring

private theorem d0_sub (G u v : K[X][X]) : d0 G (u - v) = d0 G u - d0 G v := by
  simp only [d0, sub_eq_add_neg, dt_add, innerDerivative_neg, derivative_add, derivative_neg]; ring

private theorem d0_zero (G : K[X][X]) : d0 G 0 = 0 := by
  have h := d0_add G 0 0
  rw [add_zero] at h
  linear_combination -h

private theorem d0_sum (G : K[X][X]) (s : Finset ℕ) (f : ℕ → K[X][X]) :
    d0 G (∑ i ∈ s, f i) = ∑ i ∈ s, d0 G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, d0_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, d0_add, ih]

private theorem d0_mul (G u v : K[X][X]) : d0 G (u * v) = d0 G u * v + u * d0 G v := by
  simp only [d0, derivT_mul, derivative_mul]; ring

private theorem d0_self (G : K[X][X]) : d0 G G = 0 := by
  simp only [d0]; ring

private theorem d0_C (G : K[X][X]) (f : K[X]) : d0 G (C f) = derivative G * C (derivative f) := by
  simp only [d0, innerDerivative_C, derivative_C, mul_zero, sub_zero]

private theorem d0_pow_succ (G u : K[X][X]) (k : ℕ) :
    d0 G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * d0 G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, d0_mul, ih]; push_cast; ring

private theorem d0_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : d0 G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have h0 : ((k + 1 : ℕ) : K[X][X]) = 0 := by rw [← hk]; exact CharP.cast_eq_zero _ p
  rw [hk, d0_pow_succ, h0, zero_mul, zero_mul]

private theorem dvd_d0_of_dvd (G w : K[X][X]) (h : G ∣ w) : G ∣ d0 G w := by
  obtain ⟨v, rfl⟩ := h
  rw [d0_mul, d0_self, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem d0_C_mul_X_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X]) (f : K[X]) (i : ℕ) :
    d0 G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [d0_mul, d0_C, show (X : K[X][X]) ^ (p * i) = (X ^ i) ^ p from pow_mul' _ _ _, d0_pow_char p]
  ring

end Derivation

private theorem derivative_ne_X_pow_mul_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m : K[X]) (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (fun q => q.coeff (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ]
    refine (CharP.cast_eq_zero_iff K p _).2 ⟨m.natDegree + 1, ?_⟩
    zify [hp1]; ring
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem pow_char_span_indep {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ)
    (G : K[X][X]) (hmon : G.Monic) (hdeg : G.natDegree = N) (hirr : Irreducible G) (hN : 0 < N)
    (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let Gf : F[X] := G.map φ
  have hGfm : Gf.Monic := hmon.map φ
  have hGfd : Gf.natDegree = N := by rw [hmon.natDegree_map]; exact hdeg
  have hGfi : Irreducible Gf := (hmon.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible Gf) := ⟨hGfi⟩
  have hGf0 : Gf ≠ 0 := hGfm.ne_zero
  let L := AdjoinRoot Gf
  let ι : K[X][X] →+* L := (AdjoinRoot.mk Gf).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := by
    intro w
    change AdjoinRoot.mk Gf (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ hmon
  have hιC : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := by
    intro h
    change AdjoinRoot.mk Gf ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hιX : ι X = AdjoinRoot.root Gf := by
    change AdjoinRoot.mk Gf ((X : K[X][X]).map φ) = _
    rw [map_X, AdjoinRoot.mk_X]
  have hder : derivative Gf ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hsep : Gf.Separable := (separable_iff_derivative_ne_zero hGfi).2 hder
  let s : L := AdjoinRoot.root Gf
  have hmin : minpoly F s = Gf :=
    (minpoly.eq_of_irreducible_of_monic hGfi (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hGfm).symm
  have hssep : IsSeparable F s := by unfold IsSeparable; rw [hmin]; exact hsep
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L hssep p]
    exact IntermediateField.adjoin_root_eq_top Gf
  let pb := AdjoinRoot.powerBasis hGf0
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hGfd]
  have hσint : IsIntegral F (s ^ p) := IsIntegral.of_finite F _
  have hmσ : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank hσint, htop, IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) := by
    have := linearIndependent_pow (K := F) (s ^ p)
    rw [hmσ] at this; exact this
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hιsum : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := by
    intro f
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, hιC, hιX, Algebra.smul_def, pow_mul]
  have hspan : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) (fun i : Fin N => B.repr y i)
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [hιsum]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨b, hb, f, hf⟩ := hspan (ι u)
    refine ⟨b, hb, f, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hιC, hf, sub_self]
  · intro f hf i hi
    rw [← hι, hιsum] at hf
    have := Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩
    exact hφ (this.trans (map_zero φ).symm)
  · intro R' hR'
    have hne : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hspan (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hιC, ← hf, mul_left_comm, mul_inv_cancel₀ hne, mul_one, sub_self]

theorem not_dvd_d0 : NoTangentSolution := by
  intro K _ _ p _ _ a N G b c Δ hA hp R R' hR' hdiv
  have hpp : p.Prime := Fact.out
  have hN0 : 0 < N := by have := hA.N2; omega
  have hNp : N < p := by
    have h1 := hA.a1
    have h2 : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) (Nat.le_mul_of_pos_left N hN0)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff (N - 1)) h0
    simp only [coeff_derivative, coeff_zero] at h1
    have hN1 : N - 1 + 1 = N := by omega
    have hc : ((N - 1 : ℕ) : K[X]) + 1 = (N : K[X]) := by rw [← Nat.cast_succ]; exact congrArg Nat.cast hN1
    rw [hN1, hc, ← hA.deg, hA.monic.coeff_natDegree, one_mul, hA.deg] at h1
    have hdvd : p ∣ N := (CharP.cast_eq_zero_iff K[X] p N).1 h1
    exact absurd (Nat.le_of_dvd hN0 hdvd) (by omega)
  have hGg : ¬ G ∣ derivative G := by
    intro h
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.deg]; omega)
    omega
  have hGp : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irr
  obtain ⟨hspan, hind, hinv⟩ := pow_char_span_indep p N G hA.monic hA.deg hA.irr hN0 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hk1 : p - 1 = k + 1 := by omega
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : d0 G u = S ^ p * R' ^ k * (R' * d0 G R - R * d0 G R') := by
    rw [hu, hk1, d0_mul, d0_pow_char p, d0_mul, d0_pow_succ]
    linear_combination (R * R' ^ k * d0 G R' * S ^ p) * hcast
  have key1 : G ∣ d0 G u - derivative G * tp p * C n ^ p := by
    have e : d0 G u - derivative G * tp p * C n ^ p =
        S ^ p * R' ^ k * (R' * d0 G R - R * d0 G R' - derivative G * tp p * R' ^ 2) +
          derivative G * tp p * ((R' * S) ^ p - C n ^ p) := by
      have hpw : R' ^ p = R' ^ k * R' ^ 2 := by rw [hk, pow_add]
      rw [hdu, mul_pow, hpw]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hdiv _)
      (dvd_mul_of_dvd_right (dvd_trans hSn (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hspan u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have key2 : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl (fun i _ => ?_))
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have key3 : G ∣ C (h ^ p) * d0 G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have hCp : d0 G (C (h ^ p)) = 0 := by rw [map_pow]; exact d0_pow_char p G _
    have := dvd_d0_of_dvd G _ key2
    rwa [d0_sub, d0_mul, d0_sum, hCp, zero_mul, zero_add,
      Finset.sum_congr rfl (fun i _ => d0_C_mul_X_pow_mul p G (f' i) i)] at this
  have key4 : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (d0 G u - derivative G * tp p * C n ^ p) -
          (C (h ^ p) * d0 G u - ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]; simp only [tp, map_mul, map_pow]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right key1 _) key3
  have key5 := (hGp.dvd_or_dvd key4).resolve_left hGg
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i => if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p
    else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) - C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ key5) 0 hN0
  simp only [e, ↓reduceIte] at h0
  have h0' : derivative (f' 0) = X ^ (p - 1) * (h * n) ^ p := by
    rw [mul_pow]; linear_combination h0
  exact derivative_ne_X_pow_mul_pow p (h * n) (mul_ne_zero hh hn) (f' 0) h0'

end AbcNumberFields.D
