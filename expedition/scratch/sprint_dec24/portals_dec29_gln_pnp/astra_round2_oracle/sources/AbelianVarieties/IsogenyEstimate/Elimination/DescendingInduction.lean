import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

namespace GenericState

open MvPolynomial IsogenyEstimate.G

section Deriv

variable {n : ℕ}

theorem mem_support_of_pderiv {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem vars_pderiv_sub (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, hid⟩ := hi
  refine ⟨d + Finsupp.single j 1, mem_support_of_pderiv hd, ?_⟩
  rw [Finsupp.mem_support_iff] at hid ⊢
  rw [Finsupp.add_apply]
  omega

theorem sum_add_single (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem totalDegree_pderiv_le (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (mem_support_of_pderiv hd)
  rw [sum_add_single] at h
  omega

theorem hasPurePowerLeadingTerm_pderiv {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : HasPurePowerLeadingTerm j g)
    (h1 : 1 ≤ g.totalDegree) :
    HasPurePowerLeadingTerm j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨hv, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have hdeg : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (totalDegree_pderiv_le j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(vars_pderiv_sub j g).trans hv, ?_⟩, hdeg⟩
  rw [hdeg]
  exact hc'

theorem hasPurePowerLeadingTerm_iterate_pderiv {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : HasPurePowerLeadingTerm j g) :
    ∀ k, k ≤ g.totalDegree →
      HasPurePowerLeadingTerm j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := hasPurePowerLeadingTerm_iterate_pderiv hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := hasPurePowerLeadingTerm_pderiv h1 (by omega)
    exact ⟨h3, by omega⟩

theorem norm_iter (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    mvNorm ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * mvNorm g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := norm_iter j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := G4pderiv_holds (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * mvNorm ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * mvNorm g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * mvNorm g := by ring

end Deriv

theorem two_le (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem big_le (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem pow_self_mul_two_pow_mul_le_two_pow (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := big_le δ hδ
  have h2 := two_le (δ ^ 20000) (by omega)
  have hTTe : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_pow_mul_pow_le_two_pow_pow (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := big_le δ hδ
  have h2 := two_le (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem two_pow_mul_pow_add_two_le_two_pow (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := big_le δ hδ
  have h2 := two_le (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aeval_shear {F : Type} [Field F] (h1b : E1b) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (shearInv j c i)) (bind₁ (shear j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (shearInv j c i)) (shear j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (shearInv j c) (shear j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem hom_bind {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem shear_hom (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (shear j c i).IsHomogeneous 1 := by
  unfold shear
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem shearInv_hom (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (shearInv j c i).IsHomogeneous 1 := by
  unfold shearInv
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem mvNorm_X' (i : Fin 10) : mvNorm (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, PolynomialNormAndLatticeGenerators.mvNorm_monomial]
  rfl

theorem generic_zero {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    Generic 0 δ ξ := by
  intro G hG hv _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := hv hi
      simp [sVars] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem step (h1a : E1a) (h1b : E1b) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : IsState x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → mvNorm (m j) ≤ 2 ^ δ)
    (hl : ∀ i, mvNorm (lam i) ≤ 2 ^ δ ∧ mvNorm (mu i) ≤ 2 ^ δ) (hng : ¬ Generic (z + 1) δ ξ) :
    ∃ (ξ' : Fin 10 → F) (lam' mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      IsState x z (δ ^ 50000) ξ' lam' mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → mvNorm (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, mvNorm (lam' i) ≤ 2 ^ (δ ^ 50000) ∧ mvNorm (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, hmh, hlm, hml⟩, hx, htri, hvan⟩ := hS
  unfold Generic at hng
  push_neg at hng
  obtain ⟨G, hG0, hGv, ⟨hGd, hGn⟩, hGξ⟩ := hng
  have hT : Theta δ = δ ^ 20000 := by unfold Theta; rfl
  rw [hT] at hGd hGn
  have hyp294 := big_le δ hδ
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 10, j0.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have hGb : G.vars ⊆ below j0 := by
    intro i hi
    have h := hGv hi
    simp only [sVars, below, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := h1a 10 j0 G hG0 hGb ℚ 1 0 (Or.inl one_ne_zero)
  have hcb' : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 j0 c (δ ^ 20000 + 1) hcb'
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : Fin 10 → F, ξ' = fun i => aeval ξ (shearInv j0 c i) := ⟨_, rfl⟩
  have hval : ∀ P, aeval ξ' (bind₁ (shear j0 c) P) = aeval ξ P := by
    intro P
    rw [hξ']
    exact aeval_shear h1b j0 c _ hcb' ξ P
  set H := bind₁ (shear j0 c) G with hHdef
  have hHdeg : H.totalDegree = G.totalDegree := (E G).1
  have hHn : mvNorm H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul hGn (Nat.pow_le_pow_right (by omega) hGd))
  have hH0 : aeval ξ' H = 0 := by rw [hval]; exact hGξ
  have hPD : aeval ξ' ((⇑(pderiv j0))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := hasPurePowerLeadingTerm_iterate_pderiv hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval ξ' ((⇑(pderiv j0))^[k] H) ≠ 0 := ⟨_, hPD⟩
  have hk1P := Nat.find_spec hex
  have hk1D : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex hPD
  have hfindNeZero : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hk1P
    exact hk1P hH0
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hkP : ¬ (aeval ξ' ((⇑(pderiv j0))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at hkP
  rw [hk, Function.iterate_succ_apply'] at hk1P
  obtain ⟨hLk, hdk⟩ := hasPurePowerLeadingTerm_iterate_pderiv hlead k (by omega)
  have hmn_new : mvNorm ((⇑(pderiv j0))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((norm_iter j0 H k).1.trans ?_).trans (pow_self_mul_two_pow_mul_le_two_pow δ hδ)
    refine Nat.mul_le_mul ?_ hHn
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = j0 then (⇑(pderiv j0))^[k] H else bind₁ (shear j0 c) (m j) :=
    ⟨_, rfl⟩
  have hm'0 : m' j0 = (⇑(pderiv j0))^[k] H := by rw [hm']; simp
  have hm'1 : ∀ j, j ≠ j0 → m' j = bind₁ (shear j0 c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ j0 → j0 < j ∧ z + 1 ≤ j.val := by
    intro j hj hne
    have : j.val ≠ z := fun h => hne (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have hδle : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have hTle : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → mvNorm (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases hne : j = j0
    · rw [hne, hm'0]
      exact hmn_new
    · rw [hm'1 j hne]
      obtain ⟨-, hdj, -⟩ := htri j (hlt j hj hne).2
      refine ((E (m j)).2.2.1.trans ?_).trans (two_pow_mul_pow_le_two_pow_pow δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj hne).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, mvNorm (bind₁ (shear j0 c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      mvNorm (bind₁ mu (shearInv j0 c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (two_pow_mul_pow_add_two_le_two_pow δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (shearInv j0 c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : mvNorm (shearInv j0 c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, mvNorm_X', one_mul, pow_one] at h
      have hsub := (G4subst_holds (Fin 10) (Fin 10) (shearInv j0 c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (two_pow_mul_pow_add_two_le_two_pow δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨ξ', fun i => bind₁ (shear j0 c) (lam i), fun i => bind₁ mu (shearInv j0 c i), m', ?_,
    hmn, hln⟩
  unfold IsState LinPair Tri
  refine ⟨by omega, ⟨fun i => ⟨hom_bind _ _ (hlh i).1 (shear_hom j0 c), (hln i).1.trans hsq⟩,
    fun i => ⟨hom_bind _ _ (shearInv_hom j0 c i) (fun k => (hmh k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (shear j0 c) (lam k)) (mu k')) = shear j0 c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (shearInv j0 c k)) (shear j0 c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [hval]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases hne : j = j0
      · rw [hne, hm'0]
        exact ⟨hLk, by omega⟩
      · rw [hm'1 j hne]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := htri j (hlt j hj hne).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj hne).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases hne : j = j0
      · rw [hne, hm'0, hdk]
        omega
      · rw [hm'1 j hne, (E (m j)).1]
        exact (htri j (hlt j hj hne).2).2.1.trans hδle
  · intro j hj
    by_cases hne : j = j0
    · rw [hne, hm'0]
      exact ⟨hkP, hk1P⟩
    · rw [hm'1 j hne, ((E (m j)).2.2.2.2.2.2 j (hlt j hj hne).1).2, hval, hval]
      exact hvan j (hlt j hj hne).2

theorem descend (h1a : E1a) (h1b : E1b) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        IsState x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → mvNorm (m j) ≤ 2 ^ δ) →
        (∀ i, mvNorm (lam i) ≤ 2 ^ δ ∧ mvNorm (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            IsState x z δ ξ lam mu m ∧ Generic z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → mvNorm (m j) ≤ 2 ^ δ) ∧
              ∀ i, mvNorm (lam i) ≤ 2 ^ δ ∧ mvNorm (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ hKδ hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, hKδ, hδ, ξ, lam, mu, m, hS, generic_zero δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ hKδ hδ ξ lam mu m hS hm hl
    by_cases hg : Generic (z + 1) δ ξ
    · exact ⟨z + 1, δ, hKδ, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨ξ', lam', mu', m', hS', hm', hl'⟩ :=
        step h1a h1b x z δ hz (hK.trans hKδ) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (hKδ.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        ξ' lam' mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end GenericState

open MvPolynomial IsogenyEstimate.G

theorem E2_of_E1 (h1a : E1a) (h1b : E1b) : E2 := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine GenericState.descend h1a h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold IsState LinPair Tri
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [GenericState.mvNorm_X']; exact hsq
    · rw [GenericState.mvNorm_X']; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [GenericState.mvNorm_X']
    exact ⟨hK1, hK1⟩

end IsogenyEstimate.E
