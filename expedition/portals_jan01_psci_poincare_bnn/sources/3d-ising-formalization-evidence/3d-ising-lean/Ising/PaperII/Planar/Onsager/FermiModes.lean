import Ising.PaperII.Planar.TransferMatrices.SpinOperators
import Ising.PaperII.Planar.Onsager.FermiAlg
import Ising.PaperII.Planar.Onsager.FermiTrig

set_option autoImplicit false

/-!
# Onsager's formula: fermion modes of the antiperiodic row (stage P2U)

* `p2U_ferm_cr u`, `p2U_ferm_an u`: the creator and the annihilator of the mode `u`, and their
  anticommutators.
* `p2U_ferm_vac`: the projector `|∅⟩⟨∅|` on the vacuum; states are matrices `M |∅⟩⟨∅|`.
* `p2U_ferm_bond`: on even states the bond `X_j X_{j+1}` of the periodic row is `∓χ_j α_{j+1}`, with
  the opposite sign for the closing bond.
* `p2U_ferm_H_eq`: the sum over the pairs of momenta of the quadratic forms `p2U_ferm_hp` is the
  sum of these bilinears; hence `p2U_ferm_sum_J`, the sum of the bonds on even states.
-/

open Finset Matrix

namespace Ising3D

noncomputable section

/-! ### Creators and annihilators of modes -/

/-- The creator `Σ_j u_j d_j` of the mode `u`. -/
def p2U_ferm_cr (n : ℕ) (u : Fin n → ℂ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  ∑ j, u j • cubAU_d ℂ n j

/-- The annihilator `Σ_j u_j f_j` of the mode `u`. -/
def p2U_ferm_an (n : ℕ) (u : Fin n → ℂ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  ∑ j, u j • cubAU_f ℂ n j

/-- The projector `|∅⟩⟨∅|` on the vacuum. -/
def p2U_ferm_vac (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ := Matrix.single ∅ ∅ 1

/-- Anticommutators of linear combinations: if `a_j b_k + b_k a_j = δ_{jk} z` then
`(Σ u_j a_j)(Σ w_k b_k) + (Σ w_k b_k)(Σ u_j a_j) = (Σ u_j w_j) z`. -/
theorem p2U_ferm_lin_anticomm {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (a b : Fin n → A) (z : A)
    (h : ∀ j k, a j * b k + b k * a j = if j = k then z else 0) (u w : Fin n → ℂ) :
    (∑ j, u j • a j) * (∑ k, w k • b k) + (∑ k, w k • b k) * (∑ j, u j • a j) =
      (∑ j, u j * w j) • z := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun k j ↦ w k • b k * u j • a j),
    ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  have e : ∀ k, u j • a j * w k • b k + w k • b k * u j • a j =
      if j = k then (u j * w k) • z else 0 := by
    intro k
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (w k), ← smul_add, h]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable {n : ℕ}

/-- Two creators anticommute. -/
theorem p2U_ferm_cr_cr (u w : Fin n → ℂ) :
    p2U_ferm_cr n u * p2U_ferm_cr n w + p2U_ferm_cr n w * p2U_ferm_cr n u = 0 := by
  have h := p2U_ferm_lin_anticomm (cubAU_d ℂ n) (cubAU_d ℂ n) 0
    (fun j k ↦ by rw [cubAU_d_anticomm]; simp) u w
  rw [smul_zero] at h
  exact h

/-- Creators square to zero. -/
theorem p2U_ferm_cr_self (u : Fin n → ℂ) : p2U_ferm_cr n u * p2U_ferm_cr n u = 0 := by
  have h := p2U_ferm_cr_cr u u
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The canonical anticommutator `{ψ(u), ψ†(w)} = Σ_j u_j w_j`. -/
theorem p2U_ferm_an_cr (u w : Fin n → ℂ) :
    p2U_ferm_an n u * p2U_ferm_cr n w + p2U_ferm_cr n w * p2U_ferm_an n u =
      (∑ j, u j * w j) • 1 :=
  p2U_ferm_lin_anticomm (cubAU_f ℂ n) (cubAU_d ℂ n) 1 (fun j k ↦ cubAU_f_d_anticomm j k) u w

/-- Annihilators kill the vacuum. -/
theorem p2U_ferm_an_vac (u : Fin n → ℂ) : p2U_ferm_an n u * p2U_ferm_vac n = 0 := by
  have h : ∀ j, cubAU_f ℂ n j * p2U_ferm_vac n = 0 := by
    intro j
    ext S T
    by_cases hT : T = ∅
    · subst hT
      rw [p2U_ferm_vac, Matrix.mul_single_apply_same, cubAU_f_apply]
      simp
    · rw [p2U_ferm_vac, Matrix.mul_single_apply_of_ne _ _ _ _ _ hT]
      rfl
  simp [p2U_ferm_an, Finset.sum_mul, h]

/-- `c^N ψ†(u) = c ψ†(u) c^N`. -/
theorem p2U_ferm_cPowN_cr (c : ℂ) (u : Fin n → ℂ) :
    cubAT_cPowN n c * p2U_ferm_cr n u = c • (p2U_ferm_cr n u * cubAT_cPowN n c) := by
  simp only [p2U_ferm_cr, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    cubAU_cPowN_mul_d, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- `c^N` fixes the vacuum. -/
theorem p2U_ferm_cPowN_vac (c : ℂ) : cubAT_cPowN n c * p2U_ferm_vac n = p2U_ferm_vac n := by
  ext S T
  rw [cubAT_cPowN, Matrix.diagonal_mul, p2U_ferm_vac, Matrix.single_apply]
  split_ifs with h
  · rw [← h.1]; simp
  · simp

/-- The parity operator is `(-1)^N`. -/
theorem p2U_ferm_Pi_eq : cubAT_Pi ℂ n = cubAT_cPowN n (-1 : ℂ) := rfl

/-- A creator has no component on the vacuum row: `⟨∅| ψ†(u) M = 0`. -/
theorem p2U_ferm_cr_row (u : Fin n → ℂ) (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (T : Finset (Fin n)) : (p2U_ferm_cr n u * M) ∅ T = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have h : p2U_ferm_cr n u ∅ S = 0 := by
    rw [p2U_ferm_cr, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.smul_apply, cubAU_d_apply]
    simp [(Finset.insert_nonempty j S).ne_empty.symm]
  rw [h, zero_mul]

/-- `ψ(u) + ψ†(u) = Σ_j u_j α_j`. -/
theorem p2U_ferm_an_add_cr (u : Fin n → ℂ) :
    p2U_ferm_an n u + p2U_ferm_cr n u = ∑ j, u j • cubAU_alpha ℂ n j := by
  rw [p2U_ferm_an, p2U_ferm_cr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cubAU_alpha_eq_f_add_d, smul_add]

/-- `ψ(u) - ψ†(u) = Σ_j u_j χ_j`. -/
theorem p2U_ferm_an_sub_cr (u : Fin n → ℂ) :
    p2U_ferm_an n u - p2U_ferm_cr n u = ∑ j, u j • cubAU_chi ℂ n j := by
  rw [p2U_ferm_an, p2U_ferm_cr, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [cubAU_chi_eq_f_sub_d, smul_sub]

/-! ### The bonds on even states -/

/-- The closing bond: `Π X_l X_0 = χ_l α_0` for the last site `l`. -/
theorem p2U_ferm_closing (l z : Fin n) (hl : (l : ℕ) + 1 = n) (hz : (z : ℕ) = 0) :
    cubAT_Pi ℂ n * (cubAT_X ℂ n l * cubAT_X ℂ n z) = cubAU_chi ℂ n l * cubAU_alpha ℂ n z := by
  have h0 : cubAU_alpha ℂ n z = cubAT_X ℂ n z := by
    ext S T
    rw [cubAU_alpha_apply, cubAT_d_X_apply]
    have : T.filter (fun k ↦ k < z) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ ↦ by rw [Fin.lt_def]; omega
    rw [this]
    simp
  have h1 : cubAU_chi ℂ n l = cubAT_Pi ℂ n * cubAT_X ℂ n l := by
    ext S T
    rw [cubAU_chi_apply, cubAT_Pi, Matrix.diagonal_mul, cubAT_d_X_apply]
    by_cases hS : S = symmDiff T {l}
    · simp only [hS, ↓reduceIte, mul_one]
      rw [cubAU_cl_neg_one_pow_card_symmDiff]
      have hf : T.filter (fun k ↦ k < l) = T.erase l := by
        ext x
        rw [Finset.mem_filter, Finset.mem_erase, and_comm]
        refine and_congr_left fun _ ↦ ?_
        rw [Fin.lt_def, Ne, Fin.ext_iff]
        have := x.isLt
        omega
      rw [hf]
      by_cases hlT : l ∈ T
      · simp only [hlT, ↓reduceIte, mul_one]
        rw [← Finset.card_erase_add_one hlT, pow_succ]
        ring
      · simp only [hlT, ↓reduceIte]
        rw [Finset.erase_eq_of_notMem hlT]
        ring
    · simp [hS]
  rw [h0, h1, mul_assoc]

/-- An inner bond: `X_j X_k = -χ_j α_k` for `k = j + 1` in the open chain. -/
theorem p2U_ferm_inner (j k : Fin n) (hk : (k : ℕ) = j + 1) :
    cubAT_X ℂ n j * cubAT_X ℂ n k = -(cubAU_chi ℂ n j * cubAU_alpha ℂ n k) := by
  have hj : (j : ℕ) < n - 1 := by have := k.isLt; omega
  have hL : cubAT_edgeL (⟨j, hj⟩ : Fin (n - 1)) = j := rfl
  have hR : cubAT_edgeR (⟨j, hj⟩ : Fin (n - 1)) = k := Fin.ext hk.symm
  have h := cubAU_J_eq (R := ℂ) (W := n) ⟨j, hj⟩
  rw [cubAT_J, hL, hR] at h
  exact h

/-- The value of `j + 1` modulo `n`. -/
theorem p2U_ferm_succ_val [NeZero n] (hn : 2 ≤ n) (j : Fin n) :
    ((j + 1 : Fin n) : ℕ) = if (j : ℕ) + 1 = n then 0 else (j : ℕ) + 1 := by
  have hj := j.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- On an even state (`Π M = M`) the bond `X_j X_{j+1}` of the periodic row acts as
`-χ_j α_{j+1}`, and the closing bond as `+χ_{n-1} α_0`. -/
theorem p2U_ferm_bond [NeZero n] (hn : 2 ≤ n) (j : Fin n)
    (M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) (hM : cubAT_Pi ℂ n * M = M) :
    p2U_J n j * M = (if (j : ℕ) + 1 = n then (1 : ℂ) else -1) •
      (cubAU_chi ℂ n j * cubAU_alpha ℂ n (j + 1)) * M := by
  have hv := p2U_ferm_succ_val hn j
  by_cases h : (j : ℕ) + 1 = n
  · simp only [h, ↓reduceIte] at hv ⊢
    have hc : cubAT_Pi ℂ n * (cubAT_X ℂ n j * cubAT_X ℂ n (j + 1)) =
        cubAT_X ℂ n j * cubAT_X ℂ n (j + 1) * cubAT_Pi ℂ n := by
      rw [← mul_assoc, cubAT_d_Pi_mul_X, neg_mul, mul_assoc, cubAT_d_Pi_mul_X, mul_neg, neg_neg,
        mul_assoc]
    rw [one_smul, ← p2U_ferm_closing j (j + 1) h hv, hc, mul_assoc, hM, p2U_J]
  · simp only [h, ↓reduceIte] at hv ⊢
    rw [p2U_J, p2U_ferm_inner j (j + 1) hv, neg_one_smul]

/-! ### The quadratic forms of the pairs of momenta -/

/-- The quadratic form of the pair of momenta `±θ_p`. -/
def p2U_ferm_hp (q : ℕ) (p : Fin q) :
    Matrix (Finset (Fin (2 * q))) (Finset (Fin (2 * q))) ℂ :=
  p2U_ferm_h q (Real.cos (p2U_mode q p)) (Real.sin (p2U_mode q p))
    (p2U_ferm_cr _ (p2U_ferm_u q (Sum.inl p))) (p2U_ferm_cr _ (p2U_ferm_u q (Sum.inr p)))
    (p2U_ferm_an _ (p2U_ferm_u q (Sum.inl p))) (p2U_ferm_an _ (p2U_ferm_u q (Sum.inr p)))

/-- `h_p` in terms of the Clifford generators:
`h_p = -(1/q) Σ_{j,k} [cos(θj) cos(θ(k-1)) + sin(θj) sin(θ(k-1))] χ_j α_k`. -/
theorem p2U_ferm_hp_eq (q : ℕ) (p : Fin q) :
    p2U_ferm_hp q p = -((q : ℂ)⁻¹ • ∑ j, ∑ k,
      (p2U_ferm_u q (Sum.inl p) j * p2U_ferm_w q (Sum.inl p) k +
        p2U_ferm_u q (Sum.inr p) j * p2U_ferm_w q (Sum.inr p) k) •
          (cubAU_chi ℂ (2 * q) j * cubAU_alpha ℂ (2 * q) k)) := by
  rw [p2U_ferm_hp, p2U_ferm_h]
  congr 2
  simp only [p2U_ferm_an_add_cr, p2U_ferm_an_sub_cr]
  have h1 : (Real.cos (p2U_mode q p) : ℂ) • ∑ j, p2U_ferm_u q (Sum.inl p) j •
      cubAU_alpha ℂ (2 * q) j + (Real.sin (p2U_mode q p) : ℂ) • ∑ j, p2U_ferm_u q (Sum.inr p) j •
      cubAU_alpha ℂ (2 * q) j = ∑ k, p2U_ferm_w q (Sum.inl p) k • cubAU_alpha ℂ (2 * q) k := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [p2U_ferm_w_inl, add_smul, smul_smul, smul_smul]
  have h2 : (Real.cos (p2U_mode q p) : ℂ) • ∑ j, p2U_ferm_u q (Sum.inr p) j •
      cubAU_alpha ℂ (2 * q) j - (Real.sin (p2U_mode q p) : ℂ) • ∑ j, p2U_ferm_u q (Sum.inl p) j •
      cubAU_alpha ℂ (2 * q) j = ∑ k, p2U_ferm_w q (Sum.inr p) k • cubAU_alpha ℂ (2 * q) k := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [p2U_ferm_w_inr, sub_smul, smul_smul, smul_smul]
  rw [h1, h2, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, add_smul]

/-- `Σ_p h_p = Σ_j ∓χ_j α_{j+1}`, the sum of the bonds of the antiperiodic row. -/
theorem p2U_ferm_H_eq (q : ℕ) [NeZero (2 * q)] :
    ∑ p, p2U_ferm_hp q p = ∑ j : Fin (2 * q), (if (j : ℕ) + 1 = 2 * q then (1 : ℂ) else -1) •
      (cubAU_chi ℂ (2 * q) j * cubAU_alpha ℂ (2 * q) (j + 1)) := by
  have hq0 : q ≠ 0 := fun h ↦ NeZero.ne (2 * q) (by rw [h, mul_zero])
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq0
  simp only [p2U_ferm_hp_eq]
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hs : ∀ k, (∑ p, (p2U_ferm_u q (Sum.inl p) j * p2U_ferm_w q (Sum.inl p) k +
      p2U_ferm_u q (Sum.inr p) j * p2U_ferm_w q (Sum.inr p) k) •
        (cubAU_chi ℂ (2 * q) j * cubAU_alpha ℂ (2 * q) k)) =
      (if (j : ℕ) + 1 = k then (q : ℂ) else if (j : ℕ) + 1 = 2 * q ∧ (k : ℕ) = 0 then -q else 0) •
        (cubAU_chi ℂ (2 * q) j * cubAU_alpha ℂ (2 * q) k) := by
    intro k
    rw [← Finset.sum_smul, ← p2U_ferm_shift, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [hs]
  have hv := p2U_ferm_succ_val (n := 2 * q) (by omega) j
  rw [Finset.sum_eq_single (j + 1)]
  · by_cases h : (j : ℕ) + 1 = 2 * q
    · simp only [h, ↓reduceIte] at hv ⊢
      have h0 : ¬ (2 * q = 0) := by omega
      simp only [hv, h0, and_self, ↓reduceIte]
      rw [smul_smul, mul_neg, inv_mul_cancel₀ hqc, neg_smul, neg_neg]
    · simp only [h, ↓reduceIte] at hv ⊢
      simp only [hv, ↓reduceIte]
      rw [smul_smul, inv_mul_cancel₀ hqc, neg_smul]
  · intro k _ hk
    have hk' : (k : ℕ) ≠ ((j + 1 : Fin (2 * q)) : ℕ) := fun h ↦ hk (Fin.ext h)
    rw [hv] at hk'
    have hkl := k.isLt
    have h1 : ¬ ((j : ℕ) + 1 = k) := by
      intro h
      rw [← h] at hk' hkl
      simp [hkl.ne] at hk'
    have h2 : ¬ ((j : ℕ) + 1 = 2 * q ∧ (k : ℕ) = 0) := by
      rintro ⟨h, h'⟩
      simp [h, h'] at hk'
    simp only [h1, h2, ↓reduceIte, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sum of the bonds of the periodic row acts on even states as `Σ_p h_p`. -/
theorem p2U_ferm_sum_J (q : ℕ) [NeZero (2 * q)]
    (M : Matrix (Finset (Fin (2 * q))) (Finset (Fin (2 * q))) ℂ)
    (hM : cubAT_Pi ℂ (2 * q) * M = M) :
    ((List.finRange (2 * q)).map (p2U_J (2 * q))).sum * M = (∑ p, p2U_ferm_hp q p) * M := by
  have hq0 : 2 * q ≠ 0 := NeZero.ne (2 * q)
  have h1 : ((List.finRange (2 * q)).map (p2U_J (2 * q))).sum = ∑ j, p2U_J (2 * q) j := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [h1, p2U_ferm_H_eq, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ p2U_ferm_bond (by omega) j M hM

end

end Ising3D
