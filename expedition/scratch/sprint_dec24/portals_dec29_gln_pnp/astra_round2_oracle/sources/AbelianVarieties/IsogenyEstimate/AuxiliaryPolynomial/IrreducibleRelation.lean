import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.Elimination.AlgebraicRelation
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.FactorBound
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.CoprimeAtGenericPoint
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.MonomialNorms
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.PolynomialSizes

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.IntegralOfPrimeValuations

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E

theorem num_rel (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((kRel d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      RelationCoeffBound z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have hd2 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h1d : 1 ≤ d := by omega
  have hk : kRel d ≤ d ^ 14 := by
    unfold kRel rho
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have hkγ : kRel d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold kRel rho
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have h28 : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have h10 : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have hδγ : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have hNu : NuRel z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold NuRel
    have h1 : (kRel d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left hkγ z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : kRel d + 1 ≤ d ^ 14 := by
      unfold kRel rho
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδγ 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have h6 : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right h1d (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : RelationCoeffBound z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold RelationCoeffBound
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * kRel d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right h1d (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul hNu (Nat.add_le_add h1 hNu)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := pow_le_two_pow_mul₂ hd2 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (pow_le_two_pow_mul₂ (hδγ.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have hc2 : kRel d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := pow_le_two_pow_mul₂ hd2 14
    have : kRel d + 1 ≤ 2 ^ (d * 14) := by
      have h15 : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : kRel d < d ^ 14 := by
        unfold kRel rho
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact p2mono this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((kRel d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        RelationCoeffBound z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul hc2 (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right h1d (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right h1d (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right h1d (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem deg_rel (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + kRel d ≤ d ^ 43 := by
  have hk : kRel d ≤ d ^ 14 := by
    unfold kRel rho
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem tAt_eval {Kf : Type} [Field Kf] (lam : Fin 10 → IntPolynomialTenVariables) (η : Fin 10 → Kf) :
    aeval η (bind₁ lam tPoly) = tAt lam η := by
  rw [aeval_bind₁]
  simp [tPoly, qVar, yVar, tAt, genericQ, yAt]

theorem val_div_nonneg {Kf : Type} [Field Kf] (v : AddValuation Kf (WithTop ℤ)) (a b : Kf)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨kb, hkb⟩ := IsogenyEstimate.G.DerivationNonnegBound.val_coe v hb
  have hne : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := IsogenyEstimate.G.DerivationNonnegBound.val_coe v hne
  have ha : v a = ((m + kb : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, hkb]; rfl
  rw [hm] at h
  rw [hkb, ha] at hab
  have h1 : kb ≤ m + kb := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem exists_irred_factor {M Kf : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field Kf] (E : M →+* Kf) (x : M) (hx : x ≠ 0) (hEx : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx hEx
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, hEr⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, hEr⟩

theorem scale_term {Kf : Type} [Field Kf] (a u v : Kf) (hv : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end IsogenyEstimate.X.IntegralOfPrimeValuations

namespace IsogenyEstimate.X

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E IsogenyEstimate.X.IntegralOfPrimeValuations

theorem X2_holds : IsogenyEstimate.X.X2 := by
  intro F _ _ y q z δ ξ lam mu m hδ hS Kf _ _ η hG w hw N0 hLead hyp218 c hc ht hv hval
  classical
  obtain ⟨hz, hLP, -, hTri, -⟩ := hS
  obtain ⟨-, hAI, -, hmη, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mvNorm (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, hun, hvd, hvn⟩ := size_bind_tPoly_pow_vPoly_le δ c hδ hc lam hl
  obtain ⟨b, hbne, hb, A, -, hrel⟩ := IsogenyEstimate.E.E5a_holds z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (tPoly ^ muE δ)) (bind₁ lam (vPoly (muE δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) hTri hud hvd hun hvn
  have hrelη : ∑ i : Fin (kRel δ + 1), aeval η (b i) * (tAt lam η ^ muE δ) ^ (kRel δ - i.val) *
      (aeval η (bind₁ lam (vPoly (muE δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, tAt_eval] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hmη j (Finset.mem_filter.1 hj).2, mul_zero]
  have hbS : ∀ i, ∃ b' : MvPolynomial (Sv z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [sVars, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using hbS
  set uu := tAt lam η ^ muE δ with huu
  set vv := aeval η (bind₁ lam (vPoly (muE δ) c)) with hvv
  have hιKb : ∀ i, (evS z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evS, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (Sv z) ℤ := fun n =>
    if h : n ≤ kRel δ then b' ⟨kRel δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (Sv z) ℤ) :=
    ∑ n ∈ Finset.range (kRel δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have hχcoeff : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have hB'rev : ∀ i : Fin (kRel δ + 1), B' (kRel δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have hχ0 : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := hbne
    intro h
    have h1 := hχcoeff (kRel δ - i.val)
    rw [h, Polynomial.coeff_zero, hB'rev] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have hsum1 : vv ^ kRel δ * (χ.map (evS z η).toRingHom).eval (uu / vv) =
      ∑ n ∈ Finset.range (kRel δ + 1), (evS z η).toRingHom (B' n) * uu ^ n * vv ^ (kRel δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact scale_term _ uu vv hv n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hsum2 : ∑ n ∈ Finset.range (kRel δ + 1),
      (evS z η).toRingHom (B' n) * uu ^ n * vv ^ (kRel δ - n) =
      ∑ i : Fin (kRel δ + 1), aeval η (b i) * uu ^ (kRel δ - i.val) * vv ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show kRel δ + 1 - 1 - i.val = kRel δ - i.val by omega, hB'rev, hιKb,
      show kRel δ - (kRel δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (evS z η).toRingHom).eval (uu / vv) = 0 := by
    have h := hsum1.trans (hsum2.trans hrelη)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hv)
  obtain ⟨P, hPirr, hPχ, hPφ0⟩ := exists_irred_factor
    ((Polynomial.evalRingHom (uu / vv)).comp (Polynomial.mapRingHom (evS z η).toRingHom)) χ hχ0
    (by simpa using hχφ)
  have hPφ : (P.map (evS z η).toRingHom).eval (uu / vv) = 0 := by simpa using hPφ0
  have hinjS := freeVariableEval_injective z η hAI
  have hdegP : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at hPφ
    have h2 : P.coeff 0 = 0 := hinjS (by rw [map_zero (evS z η)]; exact hPφ)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let ρR : MvPolynomial (Sv z) ℤ →+* IntPolynomialTenVariables := (rename (Subtype.val : Sv z → Fin 10)).toRingHom
  have hρinj : Function.Injective ρR := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, ρR p = rename Subtype.val p := fun p => rfl
  set Pp := P.map ρR with hPpdef
  have hPpcoeff : ∀ n, Pp.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [hPpdef, Polynomial.coeff_map]; rfl
  have hPpdeg : Pp.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hρinj P
  set f := (finSuccEquiv ℤ 10).symm Pp with hfdef
  set fχ := (finSuccEquiv ℤ 10).symm (χ.map ρR) with hfχdef
  have hff : finSuccEquiv ℤ 10 f = Pp := AlgEquiv.apply_symm_apply _ _
  have hfχ' : finSuccEquiv ℤ 10 fχ = χ.map ρR := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ fχ := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd ρR hPχ)
  have hfχ0 : fχ ≠ 0 := by
    intro h
    apply hχ0
    apply Polynomial.map_injective ρR hρinj
    rw [Polynomial.map_zero, ← hfχ', h, map_zero]
  have hcoefχ : ∀ n, (χ.map ρR).coeff n =
      if h : n ≤ kRel δ then b ⟨kRel δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, hχcoeff]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero ρR
  have hdegχ : fχ.totalDegree ≤ δ ^ 43 := by
    apply totalDegree_le_of_finSuccEquiv fχ
    intro i hi
    rw [hfχ', hcoefχ] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨kRel δ - i, by omega⟩).2.1
      have := deg_rel δ hδ
      omega
    · exact absurd rfl hi
  have hG6 := IsogenyEstimate.G.mvPolynomial_factor_bound (δ ^ 43) f fχ hfχ0 hdvd hdegχ
  have hcoefnorm : ∀ n, mvNorm ((χ.map ρR).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * RelationCoeffBound z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [hcoefχ]
    split_ifs with h
    · refine (mvNorm_le_card_mul _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact card_support_le _ _ (hb _).2.1
    · simp [mvNorm]
  have hnatχ : (χ.map ρR).natDegree ≤ kRel δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hcoefχ, dif_neg (by omega)]
  have hnormχ : mvNorm fχ ≤ (kRel δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * RelationCoeffBound z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [mvNorm_eq_sum_range_finSuccEquiv fχ, hfχ']
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map ρR).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * RelationCoeffBound z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => hcoefnorm n
      _ = ((χ.map ρR).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * RelationCoeffBound z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hf0 : f ≠ 0 := fun h => hfχ0 (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have hftot : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => hfχ0 (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain hf0 hg0
    rw [← hg] at this
    omega
  obtain ⟨N0', hN0'⟩ := exists_rename_eq_of_vars_subset_range N0 (Subtype.val : Sv z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := hLead.1.1 hj
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation Kf (WithTop ℤ)) (π : Kf),
      IsogenyEstimate.G.IsPrimeVal (κ := initialCoordinateField z η) (η w) v π → 0 < v (evS z η N0') → 0 ≤ v (uu / vv) := by
    intro v π hvp hpos
    have e : evS z η N0' = aeval η N0 := by rw [← hN0', evS, aeval_rename]; rfl
    rw [e] at hpos
    exact val_div_nonneg v uu vv hv (hval v π hvp hpos)
  have hcop := coprimeS_of_irreducible z η w hw hAI hfin P hPirr hdegP (uu / vv) hPφ N0' hN'
  refine ⟨Pp, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [hPpcoeff] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [sVars, j.2]
  · intro n hn
    by_cases hc0 : Pp.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : Pp.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← mvNorm_eq_sum_range_finSuccEquiv f]
    refine hG6.trans ((Nat.mul_le_mul_left _ hnormχ).trans (num_rel δ z hδ hz))
  · unfold homEval
    rw [hPpdeg]
    have h1 : vv ^ P.natDegree * (P.map (evS z η).toRingHom).eval (uu / vv) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (Pp.coeff n) * uu ^ n * vv ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [scale_term _ uu vv hv n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), hPpcoeff]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evS, aeval_rename]
      rfl
    rw [← h1, hPφ, mul_zero]
  · rw [← hN0', hPpdef, Polynomial.leadingCoeff_map_of_injective hρinj]
    exact hcop

end IsogenyEstimate.X
