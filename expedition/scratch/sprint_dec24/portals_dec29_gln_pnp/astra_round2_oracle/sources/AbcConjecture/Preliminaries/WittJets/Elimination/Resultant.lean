module
public import AbcConjecture.Preliminaries.WittJets.WeightFiltration

@[expose] public section

noncomputable section
namespace WittJetsTheory
namespace Elim
open Polynomial

theorem coeff_taylor_of_le {R : Type*} [CommRing R] (f : R[X]) (r : R) {j : ℕ}
    (hj : f.natDegree ≤ j) : (taylor r f).coeff j = f.coeff j := by
  rcases hj.lt_or_eq with h | rfl
  · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  · rw [coeff_taylor_natDegree, coeff_natDegree]

theorem res_taylor {R : Type*} [CommRing R] (f g : R[X]) (r : R) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    resultant (taylor r f) (taylor r g) m n = resultant f g m n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hg
  have hf' : (taylor r f).natDegree ≤ f.natDegree := (natDegree_taylor f r).le
  have hg' : (taylor r g).natDegree ≤ g.natDegree := (natDegree_taylor g r).le
  rw [resultant_add_right_deg (hg := hg'), resultant_add_left_deg (hf := hf'),
    resultant_add_right_deg (hg := le_rfl), resultant_add_left_deg (hf := le_rfl),
    coeff_taylor_of_le _ _ (by omega), coeff_taylor_of_le _ _ le_rfl]
  have := resultant_taylor f g r
  rw [natDegree_taylor, natDegree_taylor] at this
  rw [this]

variable {σ k : Type*} [CommRing k] {w : σ → ℕ}

theorem sylvester_entry {s W : ℕ} {F G : (MvPolynomial σ k)[X]}
    (hF : ∀ i, WeightGe w (s - i * W) (F.coeff i)) (hG : ∀ i, WeightGe w (s - i * W) (G.coeff i))
    (m n : ℕ) (i j : Fin (m + n)) : WeightGe w (s - (i : ℕ) * W) (sylvester F G m n i j) := by
  have key : ∀ (H : (MvPolynomial σ k)[X]), (∀ i, WeightGe w (s - i * W) (H.coeff i)) →
      ∀ j' : ℕ, WeightGe w (s - (i : ℕ) * W) (H.coeff ((i : ℕ) - j')) := fun H hH j' =>
    (hH _).mono (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact key G hG _
    · exact WeightGe.zero _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact key F hF _
    · exact WeightGe.zero _

theorem weightGe_resultant {s W : ℕ} {F G : (MvPolynomial σ k)[X]}
    (hF : ∀ i, WeightGe w (s - i * W) (F.coeff i)) (hG : ∀ i, WeightGe w (s - i * W) (G.coeff i))
    (m n : ℕ) :
    WeightGe w (∑ i ∈ Finset.range (m + n), (s - i * W)) (resultant F G m n) := by
  rw [resultant, Matrix.det_apply]
  apply WeightGe.sum
  intro p _
  have h1 : WeightGe w (∑ i, (s - ((p i : Fin (m + n)) : ℕ) * W)) (∏ i, sylvester F G m n (p i) i) :=
    WeightGe.prod fun i _ => sylvester_entry hF hG m n _ _
  rw [Equiv.sum_comp p (fun i : Fin (m + n) => s - (i : ℕ) * W),
    Fin.sum_univ_eq_sum_range (fun i => s - i * W) (m + n)] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using h1
  · simpa using h1.neg

theorem weightedDegreeLe_resultant {N : ℕ} {F G : (MvPolynomial σ k)[X]}
    (hF : ∀ i, WeightedDegreeLe w N (F.coeff i)) (hG : ∀ i, WeightedDegreeLe w N (G.coeff i)) (m n : ℕ) :
    WeightedDegreeLe w ((m + n) * N) (resultant F G m n) := by
  have entry : ∀ i j : Fin (m + n), WeightedDegreeLe w N (sylvester F G m n i j) := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hG _
      · exact WeightedDegreeLe.zero _
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hF _
      · exact WeightedDegreeLe.zero _
  rw [resultant, Matrix.det_apply]
  apply WeightedDegreeLe.sum
  intro p _
  have h1 : WeightedDegreeLe w (∑ _i : Fin (m + n), N) (∏ i, sylvester F G m n (p i) i) :=
    WeightedDegreeLe.prod fun i _ => entry _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using h1
  · simpa using h1.neg

theorem res_mem {S : Type*} [CommRing S] (A : Subring S) {F G : S[X]}
    (hF : ∀ i, F.coeff i ∈ A) (hG : ∀ i, G.coeff i ∈ A) (m n : ℕ) :
    resultant F G m n ∈ A := by
  have hl : ∀ H : S[X], (∀ i, H.coeff i ∈ A) → H ∈ lifts A.subtype := by
    intro H hH
    rw [lifts_iff_coeff_lifts]
    intro i; exact ⟨⟨_, hH i⟩, rfl⟩
  obtain ⟨F', rfl⟩ := (mem_lifts _).mp (hl F hF)
  obtain ⟨G', rfl⟩ := (mem_lifts _).mp (hl G hG)
  rw [resultant_map_map]
  exact (resultant F' G' m n).2

theorem res_ne_zero {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : IsRelPrime f g) : resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hd0 : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hdeg : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hd0
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have hdegf : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hd0 ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, ea⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hc2, eb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set b0 := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hc1' : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hc2' : c2 ≠ 0 := nonZeroDivisors.ne_zero hc2
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [ea]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb' : map ι b0 = C (ι c2) * b' := by
    rw [eb]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key : g * (C c2 * a0) = f * (C c1 * b0) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have hι1 : ι c1 ≠ 0 := fun h => hc1' (inj (h.trans (map_zero ι).symm))
  have ha00 : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hι1) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc2') ha00
  have hdvd : f ∣ C c2 * a0 := hfg.dvd_of_dvd_mul_right ⟨C c1 * b0, by rw [mul_comm, key]⟩
  have hle := natDegree_le_of_dvd hdvd hα
  rw [natDegree_C_mul hc2', ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hι1] at hle
  omega

end Elim
end WittJetsTheory
