import AbcConjecture.NumberFields.CurveHeightBound.RepresentativeStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section
variable {K : Type} [Field K]

private theorem wt_of_eq {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : HasWeightedDegreeLE a n u) : HasWeightedDegreeLE a m u := h ▸ hu

private theorem dvd_modByMonic_sub {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem evalBivariate_modByMonic {G : K[X][X]} {t0 s0 : K} (h0 : at2 G t0 s0 = 0) (u : K[X][X]) :
    at2 (u %ₘ G) t0 s0 = at2 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [at2, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem Rep.modByMonic {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs qt R R' : K[X][X]}
    (h : Rep p G b c Δ q qs qt R R') : Rep p G b c Δ q qs qt (R %ₘ G) (R' %ₘ G) := by
  unfold Rep at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (dvd_modByMonic_sub R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (dvd_modByMonic_sub R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem exists_eq_C_mul_add_coeff_mod (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have hdiv : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have hmod : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, hmod⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, hdiv, hmod]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem wt_of_coeff_mod {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : HasWeightedDegreeLE a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have hiN : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have hdeg : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a hiN
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem exists_mul_eq_algebraMap_norm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem exists_C_sub_mul_dvd {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ Hs : K[X][X], G ∣ C h - H * Hs := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := exists_mul_eq_algebraMap_norm pb.basis (AdjoinRoot.mk G H)
    obtain ⟨Hs, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨Hs, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem wt_d0 (h0 : WeightLaws) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : HasWeightedDegreeLE a (a * N) G) (hu : HasWeightedDegreeLE a n u) :
    HasWeightedDegreeLE a (n + a * N - a - 1) (d0 G u) := by
  obtain ⟨hmul, hadd, -, hdt, hder, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (hder _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (hder _ _ hu)
  exact (hadd _ _ _ (wt_of_eq (by ring) e1) (wt_of_eq (by ring) e2)).2

private theorem wt_modByMonic_of_dvd (h0 : WeightLaws) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : HasWeightedDegreeLE a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : HasWeightedDegreeLE a n X) :
    HasWeightedDegreeLE a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, hmod, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (hmod N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (wt_of_eq (by ring) hw)

end

theorem point_rep (h0 : WeightLaws) (h2 : SmallRep) (h3 : RepDerivation) (h4 : NoTangentSolution) : PointRep := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 hG0 hΔ
  obtain ⟨hmul, hadd, hmono, -, hder, -, -, hmon⟩ := h0 K a
  obtain ⟨q, qs, qt, R, R', hrep, ⟨hwR, hwR'⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨hd0, hlin, hsum, hone⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hk : ((k1 p N + 2 * a * N : ℕ) : ℤ) = (k1 p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have wg : HasWeightedDegreeLE a (a * N - a) (derivative G) := hder _ _ hA.wG
  have wtp : HasWeightedDegreeLE a ((p - 1 : ℕ) : ℤ) (tp p : K[X][X]) := by
    have := hmon (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have wδR := (hadd _ _ _ (wt_d0 h0 hA.wG hwR)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ wg wtp) hwR'))).2
  have wδR' := wt_d0 h0 hA.wG hwR'
  obtain ⟨h, hh, Hs, hHs⟩ := exists_C_sub_mul_dvd hA.monic hA.irr hH
  obtain ⟨A1, hA1e⟩ : ∃ A1, A1 = (C (Δ ^ p) * Hs * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, hA2e⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * Hs * d0 G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, ρ1, hA1, hρ1⟩ := exists_eq_C_mul_add_coeff_mod h A1
  obtain ⟨m2, ρ2, hA2, hρ2⟩ := exists_eq_C_mul_add_coeff_mod h A2
  have hG1 : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have hdA1 : A1.natDegree < N := by
    rw [hA1e, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic hG1
  have hdA2 : A2.natDegree < N := by
    rw [hA2e, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic hG1
  have wρ1 := wt_of_coeff_mod (a := a) hh hdA1 hρ1
  have wρ2 := wt_of_coeff_mod (a := a) hh hdA2 hρ2
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * Hs * R' := by
    rw [hA1e]
    exact dvd_modByMonic_sub _
  have d2 : G ∣ A2 + C (Δ ^ p) * Hs * d0 G R' := by
    rw [hA2e, ← sub_neg_eq_add]
    exact dvd_modByMonic_sub _
  have rδ := hd0 q qs qt R R' hrep
  have r0 := (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ hone (hlin (-m1) _ _ _ _ _ rδ))
    (hlin (-m2) _ _ _ _ _ hrep)).modByMonic
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (d0 G R - derivative G * tp p * R') + -m2 * R) -
      (ρ1 * (d0 G R - derivative G * tp p * R') + ρ2 * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (d0 G R - derivative G * tp p * R') + -m2 * R) -
        (ρ1 * (d0 G R - derivative G * tp p * R') + ρ2 * R) =
        C (Δ ^ p) * (C h - (R' * d0 G R - R * d0 G R' - derivative G * tp p * R' ^ 2) * Hs) -
          (d0 G R - derivative G * tp p * R') * (A1 - C (Δ ^ p) * Hs * R') -
          R * (A2 + C (Δ ^ p) * Hs * d0 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have dX' : G ∣ C h * (0 + -m1 * d0 G R' + -m2 * R') - (ρ1 * d0 G R' + ρ2 * R') := by
    have e : C h * (0 + -m1 * d0 G R' + -m2 * R') - (ρ1 * d0 G R' + ρ2 * R') =
        -(d0 G R' * (A1 - C (Δ ^ p) * Hs * R')) - R' * (A2 + C (Δ ^ p) * Hs * d0 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have wX := (hadd _ _ _ (hmul _ _ _ _ wρ1 wδR) (hmono _ _ _ (by linarith) (hmul _ _ _ _ wρ2 hwR))).1
  have wX' := (hadd _ _ _ (hmul _ _ _ _ wρ1 wδR') (hmono _ _ _ (by linarith) (hmul _ _ _ _ wρ2 hwR'))).1
  have wv0 := wt_modByMonic_of_dvd h0 hA.monic hA.deg hA.wG hh dX wX
  have wv0' := wt_modByMonic_of_dvd h0 hA.monic hA.deg hA.wG hh dX' wX'
  by_cases hv : at2 R t0 s0 + at2 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, qt, R, R', hrep, And.intro (hmono _ _ _ (by linarith) hwR) (hmono _ _ _ (by linarith) hwR'), hv⟩
  by_cases hdv : at2 (d0 G R - derivative G * tp p * R') t0 s0 + at2 (d0 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, rδ, And.intro (hmono _ _ _ (by linarith) wδR) (hmono _ _ _ (by linarith) wδR'), hdv⟩
  refine ⟨_, _, _, _, _, r0, And.intro (hmono _ _ _ (by linarith) wv0) (hmono _ _ _ (by linarith) wv0'), ?_⟩
  rw [evalBivariate_modByMonic hG0, evalBivariate_modByMonic hG0]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [at2, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz hv hdv
  linear_combination hz + ((m1.eval (C s0)).eval t0) * hdv + ((m2.eval (C s0)).eval t0) * hv

end AbcNumberFields.D
