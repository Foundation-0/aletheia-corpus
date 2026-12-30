module
public import AbcConjecture.Preliminaries.WittJets.WeightFiltration
public import AbcConjecture.Preliminaries.WittJets.Elimination.UnivariateEquiv
public import AbcConjecture.Preliminaries.WittJets.Elimination.Resultant
public import AbcConjecture.Preliminaries.WittJets.Elimination.DegreeInequality

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

namespace Elim

theorem le_natDegree_th {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (th y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [coeff_th, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem th_tri {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : Tri rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    th y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((th y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have hyn : y ∉ {v | rk v < l} := by simp [hy]
  have hτC : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((th y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (th y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hτC, th_C]
    · intro u
      by_cases huy : (u : σ) = y
      · have hτy : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, hτy, th_X_self, th_of_supported hyn hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have hτu : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (hv : rk v < rk (u : σ)) => (lt_trans hv hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [th_X_ne huy, th_of_supported hyn hτu]
  have := congrArg (fun f => f P') this
  simpa using this

end Elim

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : WeightedDegreeLe w N P) (hQN : WeightedDegreeLe w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ WeightedDegreeLe w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, Tri rk τ → WeightGe w s (τ P) → WeightGe w s (τ Q) → WeightGe w s' (τ R) := by
  classical
  have trivial_case : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        WeightedDegreeLe w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, Tri rk τ → WeightGe w s (τ P) → WeightGe w s (τ Q) → WeightGe w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply trivial_case
    refine supported_mono ?_ hPl
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (Elim.th y P).natDegree = 0
  · apply trivial_case
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := Elim.le_natDegree_th u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := Elim.natDegree_th_mul_le (y := y) hPN
  have hdQ := Elim.natDegree_th_mul_le (y := y) hQN
  set F := Elim.th y P with hF
  set G := Elim.th y Q with hG
  have hsum := Elim.num_aux (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (Elim.eY (k := k) y P) (Elim.eY y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (Elim.eY y).symm h1)
        (by simpa using map_dvd (Elim.eY y).symm h2)
      simpa using hu.map (Elim.eY y)
    have hP' : Elim.eY (k := k) y P ≠ 0 :=
      fun h => hP ((Elim.eY y).injective (h.trans (map_zero _).symm))
    have hne := Elim.res_ne_zero hP' hrel
    have hRe : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (Elim.eY y P) (Elim.eY y Q)) := by
      rw [hF, hG, Elim.natDegree_th, Elim.natDegree_th, Elim.th_apply, Elim.th_apply,
        Polynomial.resultant_map_map]
      rfl
    rw [hRe]
    intro h0
    apply hne
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact Elim.res_mem (supported k {v | rk v < l}).toSubring
      (fun i => Elim.th_coeff_supported hrk hy hPl i) (fun i => Elim.th_coeff_supported hrk hy hQl i) _ _
  ·
    exact Elim.weightedDegreeLe_resultant (fun i => (Elim.weightedDegreeLe_coeff_univariate hPN i).mono (Nat.sub_le _ _))
      (fun i => (Elim.weightedDegreeLe_coeff_univariate hQN i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ hτP hτQ
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (Elim.th y (τ P)) (Elim.th y (τ Q)) F.natDegree G.natDegree := by
      rw [Elim.th_tri hrk hy hτ hPl, Elim.th_tri hrk hy hτ hQl, Elim.res_taylor _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact Elim.weightGe_resultant (fun i => Elim.weightGe_coeff_univariate hτP i) (fun i => Elim.weightGe_coeff_univariate hτQ i) _ _

end WittJetsTheory
