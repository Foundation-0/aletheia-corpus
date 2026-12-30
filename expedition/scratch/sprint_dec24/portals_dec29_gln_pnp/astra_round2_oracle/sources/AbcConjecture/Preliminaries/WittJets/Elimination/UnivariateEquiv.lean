module
public import AbcConjecture.Preliminaries.WittJets.WeightFiltration

@[expose] public section

noncomputable section
namespace WittJetsTheory
namespace Elim
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def eY (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def th (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (eY y).toRingEquiv.toRingHom

theorem th_apply (y : σ) (P : MvPolynomial σ k) :
    th y P = (eY y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem th_X_self (y : σ) : th y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [th_apply, eY]

theorem th_X_ne {y u : σ} (h : u ≠ y) : th y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [th_apply, eY, Equiv.optionSubtypeNe_symm_of_ne h]

theorem th_C (y : σ) (a : k) : th y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [th_apply, eY]

theorem coeff_th (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((th y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [th_apply, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with hd0
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [eY, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [hd0, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem mem_support_th {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((th y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff_th] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem weightedDegreeLe_coeff_univariate {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegreeLe w N P) (i : ℕ) :
    WeightedDegreeLe w (N - i * w y) ((th y P).coeff i) := by
  intro b hb
  have h1 := h _ (mem_support_th hb).2
  rw [weight_add_single] at h1
  omega

theorem weightGe_coeff_univariate {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightGe w s P) (i : ℕ) :
    WeightGe w (s - i * w y) ((th y P).coeff i) := by
  intro b hb
  have h1 := h _ (mem_support_th hb).2
  rw [weight_add_single] at h1
  omega

theorem natDegree_th_mul_le {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegreeLe w N P) :
    (th y P).natDegree * w y ≤ N := by
  by_cases h0 : th y P = 0
  · simp [h0]
  have hl : (th y P).coeff (th y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (mem_support_th hb).2
  rw [weight_add_single] at h1
  omega

theorem th_coeff_supported {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (th y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, hub⟩ := hu
  obtain ⟨hby, hb2⟩ := mem_support_th hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp hub) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at hub ⊢
    simp [Ne.symm huy, hub]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem th_of_supported {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : th y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (th y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [th_C]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [th_X_ne hu]
  exact congrArg (fun f => f c') this

theorem natDegree_th (y : σ) (P : MvPolynomial σ k) :
    (th y P).natDegree = (eY y P).natDegree := by
  rw [th_apply]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end Elim
end WittJetsTheory
