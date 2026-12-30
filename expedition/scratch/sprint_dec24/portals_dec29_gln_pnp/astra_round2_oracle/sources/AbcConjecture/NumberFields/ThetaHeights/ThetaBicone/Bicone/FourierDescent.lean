module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private def finsetPolynomial {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem coeff_finsetPolynomial {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (finsetPolynomial S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem coeff_finsetPolynomial_mem {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (finsetPolynomial S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem support_finsetPolynomial {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (finsetPolynomial S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem finsetPolynomial_coeff {X : Type*} (Q : MvPolynomial X ℂ) :
    finsetPolynomial Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem biconeComponent_eq_self_or_zero
    {Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, constantDegree m = d ∧ functionDegree m = e) (d' e' : ℕ) :
    biconeComponent d' e' Q = Q ∨ biconeComponent d' e' Q = 0 := by
  unfold biconeComponent
  by_cases hde : d' = d ∧ e' = e
  · left
    obtain ⟨rfl, rfl⟩ := hde
    rw [Finset.filter_true_of_mem hQ]
    exact support_sum_monomial_coeff Q
  · right
    rw [Finset.filter_false_of_mem]
    · simp
    · rintro m hm ⟨h1, h2⟩
      exact hde ⟨h1.symm.trans (hQ m hm).1, h2.symm.trans (hQ m hm).2⟩

private theorem mem_thetaBiconeIdeal_of_fourierCoeff
    (hcomp : BiconeComponentsVanish g M) (hexp : BiconeFourierExpansion g M) (hM : 0 < M)
    {Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, constantDegree m = d ∧ functionDegree m = e)
    (hF : ∀ A v, biconeFourierCoeff Q A v = 0) : Q ∈ thetaBiconeIdeal g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have hv : eval (biconeThetaPoint M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := hexp hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases biconeComponent_eq_self_or_zero hQ d' e' with h | h
  · rw [h]; exact hv
  · rw [h]; exact map_zero _

private theorem fourierCoeff_eq_zero_of_vanish
    (hfin : MonomialFourierFinite g M) (hexp : BiconeFourierExpansion g M)
    (huniq : FourierUniquenessSiegel g) (hlat : MonomialFourierLattice g M) (hM : 0 < M)
    {Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
      eval (biconeThetaPoint M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : biconeFourierCoeff Q A v = 0 := by
  have h := huniq (M ^ 2) (fun Av => biconeFourierCoeff Q Av.1 Av.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro Av hne
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hlat hfin hM m Av.1 Av.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := hexp hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem mem_span_of_fourierCoeff
    (hcomp : BiconeComponentsVanish g M) (hfin : MonomialFourierFinite g M)
    (hexp : BiconeFourierExpansion g M) (hlat : MonomialFourierLattice g M)
    (hker : KernelSpanSubfield) (hM : 0 < M)
    {Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, constantDegree m = d ∧ functionDegree m = e)
    (hF : ∀ A v, biconeFourierCoeff Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ |
      P ∈ thetaBiconeIdeal g M ∧ ∀ m, P.coeff m ∈ levelCyclotomicField M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun Av m =>
      monomialFourierCoeff (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) Av.1 Av.2
  have ha : ∀ j s, a j s ∈ levelCyclotomicField M := fun j s => (hlat hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ Av, biconeFourierCoeff (finsetPolynomial S q) Av.1 Av.2 =
      ∑ s, q s * a Av s := by
    intro q Av
    unfold biconeFourierCoeff
    rw [Finset.sum_subset (support_finsetPolynomial S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeff_finsetPolynomial]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, finsetPolynomial_coeff]
    exact hF j.1 j.2
  have hspan := hker (levelCyclotomicField M) S _ a ha _ hp
  have hmap := Submodule.mem_map_of_mem (f := finsetPolynomial S) hspan
  rw [Submodule.map_span, finsetPolynomial_coeff] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨q, ⟨hqK, hq0⟩, rfl⟩
  refine ⟨mem_thetaBiconeIdeal_of_fourierCoeff hcomp hexp hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (support_finsetPolynomial S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact hq0 (A, v)
  · exact coeff_finsetPolynomial_mem S q hqK

theorem biconeFourierDescentOf_holds : BiconeFourierDescentOf := by
  intro g M hcomp hfin hexp huniq hlat hker hM P hP
  classical
  set B := P.support.image fun m => (constantDegree m, functionDegree m)
  have hsum : ∑ de ∈ B, biconeComponent de.1 de.2 P = P := by
    unfold biconeComponent
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => constantDegree m = de.1 ∧ functionDegree m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (constantDegree m, functionDegree m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine mem_span_of_fourierCoeff hcomp hfin hexp hlat hker hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact fourierCoeff_eq_zero_of_vanish hfin hexp huniq hlat hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end AbcNumberFields.ThetaHeights
