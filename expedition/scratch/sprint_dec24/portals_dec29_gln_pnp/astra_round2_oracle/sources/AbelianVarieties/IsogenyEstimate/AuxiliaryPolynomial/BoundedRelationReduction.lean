import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.SmallRelation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.BoundedRelationReduction

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

abbrev RatPolyTenVars : Type := MvPolynomial (Fin 10) ℚ

abbrev qm : IntPolynomialTenVariables →+* RatPolyTenVars := map (Int.castRingHom ℚ)

theorem cast_inj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem mapToRat_injective : Function.Injective qm := map_injective _ cast_inj

theorem totalDegree_mapToRat (p : IntPolynomialTenVariables) : (qm p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ cast_inj]

theorem vars_mapToRat (p : IntPolynomialTenVariables) : (qm p).vars = p.vars := vars_map_of_injective _ cast_inj

theorem lead_mapToRat {w : Fin 10} {N : IntPolynomialTenVariables} (h : Lead w N) : Lead w (qm N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_mapToRat]; exact h.1.1
  · rw [totalDegree_mapToRat, coeff_map]; exact fun h' => h.1.2 (cast_inj (by simpa using h'))
  · rw [totalDegree_mapToRat]; exact h.2

theorem deg_le_mul (p q : RatPolyTenVars) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem unit_of_dvd (w : Fin 10) (N R d : RatPolyTenVars) (hN : Lead w N) (hR : R ≠ 0)
    (hRv : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have hN0 : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact hN0 he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hN0 he
  have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have hRdeg : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (hRv m hm).le)
  have hdw : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd hf0] at hRdeg; omega
  have hNw : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have hdeg := totalDegree_mul_of_isDomain hd he0
  rw [← he] at hdeg
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, hdw, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have hd0 : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hd0
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hd0; exact hd hd0
  rw [hd0]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem isRelPrime_of_lead_coprime (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (N0 b0 : IntPolynomialTenVariables) (hN : Lead w N0)
    (hc : CoprimeS z N0 b0) : IsRelPrime (qm N0) (qm b0) := by
  obtain ⟨A, B, -, -, hne, hv⟩ := hc
  intro d h1 h2
  refine unit_of_dvd w (qm N0) (qm (A * N0 + B * b0)) d (lead_mapToRat hN) ?_ ?_ h1 ?_
  · exact fun h => hne (mapToRat_injective (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ cast_inj] at hm
    by_contra hmw
    have hw : w ∈ (A * N0 + B * b0).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := hv hw
    simp [sVars] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def psi (w : Fin 10) : RatPolyTenVars →ₐ[ℚ] RatPolyTenVars := bind₁ (fun i => if i ≤ w then (X i : RatPolyTenVars) else 0)

theorem psi_fix (w : Fin 10) (p : RatPolyTenVars) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : psi w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (psi w).toRingHom) (f₂ := RingHom.id RatPolyTenVars)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [psi]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [psi, this]

theorem psi_supp (w : Fin 10) (p : RatPolyTenVars) : psi w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : RatPolyTenVars) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with hjw
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact hjw
  · simp at hj

theorem setOf_lt_subset_setOf_le (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem ratRel (hE4a : E4a) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (N0 b0 : IntPolynomialTenVariables) (hN : Lead w N0)
    (hNd : N0.totalDegree ≤ δ ^ 14) (hbs : qm b0 ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (hbd : b0.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (qm N0) (qm b0)) :
    ∃ α β P : RatPolyTenVars, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * qm N0 + β * qm b0 := by
  classical
  obtain ⟨hNL, hNpos⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, N0.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ hNpos
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have ha1 : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hw9 : w.val ≤ 9 := by have := w.isLt; omega
  have hNs : qm N0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_mapToRat]; intro i hi
    have := hNL.1 (Finset.mem_coe.mp hi); simpa [below] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have he_inj : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → RatPolyTenVars := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have hMd : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → RatPolyTenVars := fun ι => M ι.2 * qm b0 ^ (ι.1 : ℕ)
  have hΨd : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := hMd ι.2
    have h2 : (qm b0 ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_mapToRat]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) hbd).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial RatPolyTenVars := fun j => Polynomial.C (if j = w then qm N0 else X j)
  have hLead : ∀ j : Fin 10, w.val ≤ j.val → Lead j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with hjw
    · subst hjw; exact lead_mapToRat ⟨hNL, hNpos⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [below]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have hdeg0 : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ upSet (n := 10) w.val := by simp [upSet]
  have hprod : ∏ j ∈ upSet (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, totalDegree_mapToRat, hD]
    · intro j _ hjw; simp [Rel, hjw, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have hcount : 1 * (∏ j ∈ upSet (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [hprod, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hw9)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, hv0, A, -, hA⟩ := hE4a 10 w.val 1 0 (11 * a) Rel I Ψ hLead hdeg0 hΨd hcount
  have hA0 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at hA0
  have hSs : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (setOf_lt_subset_setOf_le w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = psi w ((A w).coeff 0) * qm N0 := by
    have h1 := congrArg (psi w) (sub_eq_zero.mp hA0)
    rw [psi_fix w _ hSs, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [psi_fix w _ hNs]
    · intro j hj hjw
      have hj' : ¬ j ≤ w := by
        intro hle; apply hjw; simp [upSet] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [hjw, psi, hj']
    · intro h; exact absurd hwu h
  let Pol : Polynomial RatPolyTenVars := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have hPolE : Pol.eval (qm b0) = ∑ ι, v ι • Ψ ι := by
    simp only [Pol, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have hPolC : ∀ j, Pol.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [Pol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hPolCs : ∀ j, Pol.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [hPolC]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have hPolCd : ∀ j, (Pol.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [hPolC]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (hMd _)
    · simp
  have hPol0 : Pol ≠ 0 := by
    obtain ⟨ι0, hι0⟩ := Function.ne_iff.mp hv0
    intro hP
    have h1 : (Pol.coeff (ι0.1 : ℕ)).coeff (e ι0.2) = v ι0 := by
      rw [hPolC, coeff_sum, Finset.sum_eq_single ι0]
      · simp [M, coeff_monomial]
      · intro ι _ hne
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro he2; exact hne (Prod.ext (Fin.ext h) (he_inj he2))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact hι0 h1.symm
  obtain ⟨Q, hQ, hQX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Pol hPol0 0
  simp only [map_zero, sub_zero] at hQ hQX
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 Pol = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have hQc : ∀ j, Q.coeff j = Pol.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => hQX (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [hQc]; exact hPolCs _
  have hPd : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [hQc]; exact hPolCd _
  have hYE : Q.eval (qm b0) = Q.divX.eval (qm b0) * qm b0 + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (qm b0)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have hSY : (∑ ι, v ι • Ψ ι) = qm b0 ^ r * Q.eval (qm b0) := by
    rw [← hPolE, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hN0q : qm N0 ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [totalDegree_mapToRat, totalDegree_zero] at this; omega
  have hb0q : qm b0 ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain hN0q hu0
    rw [hu', totalDegree_one, totalDegree_mapToRat] at this
    omega
  have hdvd : qm N0 ∣ qm b0 ^ r * Q.eval (qm b0) := ⟨psi w ((A w).coeff 0), by rw [← hSY, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [hQc]; exact supported_mono (setOf_lt_subset_setOf_le w) (hPolCs _)
  have hYs : Q.eval (qm b0) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have hEs : Q.divX.eval (qm b0) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have hα0s : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : qm N0 * psi w α0 = qm N0 * α0 := by
      have := congrArg (psi w) hα0
      rw [map_mul, psi_fix w _ hNs, psi_fix w _ hYs] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ hN0q h1]; exact psi_supp w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (hΨd ι))
  have hYd : (Q.eval (qm b0)).totalDegree ≤ 11 * a := by
    have := deg_le_mul (qm b0 ^ r) (Q.eval (qm b0)) (pow_ne_zero _ hb0q); rw [← hSY] at this; omega
  have hα0d : α0.totalDegree ≤ 11 * a := by
    have := deg_le_mul (qm N0) α0 hN0q; rw [← hα0] at this; omega
  have hEd : (Q.divX.eval (qm b0)).totalDegree ≤ 11 * a := by
    have h1 := deg_le_mul (qm b0) (Q.divX.eval (qm b0)) hb0q
    have h2 : qm b0 * Q.divX.eval (qm b0) = Q.eval (qm b0) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le hYd (by omega)))
  have h61 : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have hDd : D ≤ δ ^ 14 := hD ▸ hNd
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ hDd)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (qm b0), Q.coeff 0, hP0, hPs, hα0s, neg_mem hEs, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def vec (f : IntPolynomialTenVariables) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem vec_apply (f : IntPolynomialTenVariables) (m : Fin 10 →₀ ℕ) : vec f m = f.coeff m := rfl

theorem vecNorm_vec (f : IntPolynomialTenVariables) : vecNorm (vec f) = mvNorm f := by
  classical
  unfold vecNorm mvNorm
  have : (vec f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, vec_apply, mem_support_iff]
  rw [this]; rfl

theorem g5poly {T : Type} [Fintype T] (Φ : T → IntPolynomialTenVariables) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, mvNorm (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • qm (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, hv0, hvb, hvrel⟩ := IsogenyEstimate.G.exists_small_int_relation (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => vec (Φ (e i))) (e.symm t₀) (fun i => by rw [vecNorm_vec]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : RatPolyTenVars => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [vec_apply] using this⟩
  refine ⟨fun t => v (e.symm t), hv0, fun t => hvb _, ?_⟩
  ext x
  have := hvrel x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [vec_apply] using this

theorem support_sum_monomial_subset (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : IntPolynomialTenVariables).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem mvNorm_sum_monomial_le (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    mvNorm (∑ m : s, monomial m.1 (g m) : IntPolynomialTenVariables) ≤ s.card * B := by
  refine (PolynomialNormAndLatticeGenerators.mvNorm_sum_le _ _).trans ?_
  simp only [PolynomialNormAndLatticeGenerators.mvNorm_monomial]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem coeff_sum_monomial_of_mem (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : IntPolynomialTenVariables).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem deg_of_supp (p : IntPolynomialTenVariables) (q : RatPolyTenVars) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem vars_of_supp (p : IntPolynomialTenVariables) (q : RatPolyTenVars) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, hid⟩ := hi
  exact ⟨d, h hd, hid⟩

theorem card_support_le (p : RatPolyTenVars) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
  classical
  have := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin 10 => Finset.range (Dg + 1))
    (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ)) ?_ ?_
  · simpa [Fintype.card_piFinset] using this
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (monomial_le_degreeOf i (Finset.mem_coe.mp hm)).trans (degreeOf_le_totalDegree p i)
    show m i < Dg + 1
    omega
  · intro m _ m' _ h; exact DFunLike.coe_injective h

theorem sum_supp (p : RatPolyTenVars) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem intRel (α β P : RatPolyTenVars) (N0 b0 : IntPolynomialTenVariables) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * qm N0 + β * qm b0) (hN : mvNorm N0 ≤ 2 ^ h) (hb : mvNorm b0 ≤ 2 ^ h) :
    ∃ αi βi Pi : IntPolynomialTenVariables, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * N0 + βi * b0 ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        mvNorm αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ mvNorm βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        mvNorm Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨μ0, hμ0⟩ := ne_zero_iff.mp hP0
  have hμ0s : μ0 ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → IntPolynomialTenVariables := Sum.elim (fun m => monomial m.1 1 * N0)
    (Sum.elim (fun m => monomial m.1 1 * b0) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, mvNorm (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _).trans (by rw [PolynomialNormAndLatticeGenerators.mvNorm_monomial]; simpa using hN)
    · exact (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _).trans (by rw [PolynomialNormAndLatticeGenerators.mvNorm_monomial]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, PolynomialNormAndLatticeGenerators.mvNorm_monomial]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : RatPolyTenVars) (f : IntPolynomialTenVariables), ∑ m : p.support, p.coeff m.1 • qm (monomial m.1 1 * f) = p * qm f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, sum_supp]
  have e3 : ∑ m : P.support, P.coeff m.1 • qm (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [sum_supp]
  have hrel' : ∑ t, c t • qm (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, e3, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨μ0, hμ0s⟩)
  obtain ⟨d, hd0, hdb, hdrel⟩ := g5poly Φ c t₀ h hΦ hμ0 hrel'
  let αi : IntPolynomialTenVariables := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : IntPolynomialTenVariables := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : IntPolynomialTenVariables := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : IntPolynomialTenVariables),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have f3 : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : IntPolynomialTenVariables) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have hreli : Pi = αi * N0 + βi * b0 := by
    have := hdrel
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, f3] at this
    linear_combination -this
  have hPi0 : Pi ≠ 0 := by
    intro h0
    have := coeff_sum_monomial_of_mem P.support (fun m => d (Sum.inr (Sum.inr m))) μ0 hμ0s
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : IntPolynomialTenVariables) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact hd0 this.symm
  refine ⟨αi, βi, Pi, hPi0, support_sum_monomial_subset _ _, support_sum_monomial_subset _ _, support_sum_monomial_subset _ _, hreli, ?_⟩
  intro n hn
  have hcT : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have hdb' : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [hcT]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (mvNorm_sum_monomial_le _ _ _ fun m => hdb' _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (mvNorm_sum_monomial_le _ _ _ fun m => hdb' _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (mvNorm_sum_monomial_le _ _ _ fun m => hdb' _).trans (Nat.mul_le_mul_right _ (by omega))

theorem numeric (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
    n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ (δ ^ 1530) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hN : n ≤ δ ^ 612 := by
    have h1 : δ ^ 61 + 1 ≤ 2 * δ ^ 61 := by have := Nat.one_le_pow 61 δ hδ1; omega
    have h2 : 3 * 2 ^ 10 ≤ δ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 2)
    calc n ≤ 3 * (2 * δ ^ 61) ^ 10 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 3 * 2 ^ 10 * δ ^ 610 := by ring
      _ ≤ δ ^ 2 * δ ^ 610 := Nat.mul_le_mul_right _ h2
      _ = δ ^ 612 := by ring
  have h3 : 2 * δ ^ 892 + n + 1 ≤ δ ^ 893 := by
    have a1 : δ ^ 612 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 := Nat.one_le_pow 892 δ hδ1
    have a3 : δ ^ 892 * 4 ≤ δ ^ 893 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 1530 :=
    calc n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 612 * δ ^ 893 := Nat.mul_le_mul hN h3
      _ = δ ^ 1505 := by ring
      _ ≤ δ ^ 1530 := Nat.pow_le_pow_right hδ1 (by norm_num)
  calc n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ n * 2 ^ (n * (2 * δ ^ 892 + n)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    _ = 2 ^ (n * (2 * δ ^ 892 + n + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (δ ^ 1530) := Nat.pow_le_pow_right (by norm_num) h4

theorem normN0 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    x ≤ 2 ^ (δ ^ 892) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have h1 : δ ^ 14 + 2 ≤ 2 ^ (δ ^ 15) := by
    have a : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have := Nat.one_le_pow 14 δ hδ1
      have b : δ ^ 14 * 1024 ≤ δ ^ 15 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ
      omega
    exact a.trans (Nat.lt_two_pow_self (n := δ ^ 15)).le
  have h2 : (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ (δ ^ 29) := by
    calc (δ ^ 14 + 2) ^ (δ ^ 14) ≤ (2 ^ (δ ^ 15)) ^ (δ ^ 14) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (δ ^ 29) := by rw [← pow_mul, ← pow_add]
  have h3 : δ ^ 312 + δ ^ 29 ≤ δ ^ 892 := by
    have a1 : δ ^ 29 ≤ δ ^ 312 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 : δ ^ 313 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a3 : δ ^ 312 * 2 ≤ δ ^ 313 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc x ≤ 2 ^ (δ ^ 312) * 2 ^ (δ ^ 29) := hx.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (δ ^ 312 + δ ^ 29) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (δ ^ 892) := Nat.pow_le_pow_right (by norm_num) h3

end

end IsogenyEstimate.X.BoundedRelationReduction

namespace IsogenyEstimate.X

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E IsogenyEstimate.X.BoundedRelationReduction

theorem boundedRelation_of_rational_count (hE4a : E4a) : X3 := by
  intro z δ w hz hδ N0 b0 hN hNd hNn hbv hbd hbn hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : qm b0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_mapToRat]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [sVars] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, hαs, hβs, hαd, hβd, hPd, hrel⟩ :=
    ratRel hE4a w δ hδ N0 b0 hN hNd hbs hbd (isRelPrime_of_lead_coprime w z hz N0 b0 hN hc)
  obtain ⟨αi, βi, Pi, hPi0, hαsub, hβsub, hPsub, hreli, hnorm⟩ :=
    intRel α β P N0 b0 (δ ^ 892) hP0 hrel (normN0 δ hδ _ hNn) hbn
  have c1 := card_support_le α _ hαd
  have c2 := card_support_le β _ hβd
  have c3 := card_support_le P _ hPd
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := numeric δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have h62 : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have hv2 : ∀ (p : IntPolynomialTenVariables) (q : RatPolyTenVars), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ sVars z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (vars_of_supp p q hpq hi))
    have := Fin.le_def.mp this
    simp [sVars]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← hreli]
  refine ⟨hv2 αi α hαsub hαs, hv2 βi β hβsub hβs, hPi0, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (vars_of_supp Pi P hPsub hi))
    have := Fin.lt_def.mp this
    simp [sVars]; omega
  · exact (deg_of_supp αi α hαsub).trans (hαd.trans h62)
  · exact (deg_of_supp βi β hβsub).trans (hβd.trans h62)
  · exact (deg_of_supp Pi P hPsub).trans (hPd.trans h62)

end IsogenyEstimate.X
