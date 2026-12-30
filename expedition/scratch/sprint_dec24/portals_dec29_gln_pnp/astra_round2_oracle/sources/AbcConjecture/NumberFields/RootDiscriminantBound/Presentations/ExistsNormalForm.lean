import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.IdealCovering

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial

section Jets
variable {R : Type} [CommRing R] {r : ℕ}

private lemma coeff_add_apply (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma coeff_zero_apply (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma jetEq_aeval_zero {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : JetEq m p 0) :
    JetEq m (aeval f p) 0 := by
  intro ν hν
  simp only [coeff_zero_apply]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hdeg : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [coeff_zero_apply] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma isHomogeneous_sub (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma isHomogeneous_add (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma aeval_sub_aeval_add (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def lowTerms (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma coeff_lowTerms (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (lowTerms g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [lowTerms, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma totalDegree_lowTerms (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (lowTerms g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end Jets

section Places
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma coverRadius_pos : 0 < coverRadius F := by
  unfold coverRadius
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma house_le_of_places (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma exists_near (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ coverRadius F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hv, hclose⟩ :=
    idealCovering F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hv
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := hclose w
  rwa [he] at h

private lemma place_bound {γ : 𝓞 F} {β : ℝ} (hβ : coverRadius F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : coverRadius F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (place_le_house w _) coverRadius_pos.le).trans hβ

private lemma exists_reduce (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : coverRadius F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := exists_near γ hγ c 0
  refine ⟨t, house_le_of_places _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (place_bound hβ w)

private lemma exists_balanced (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : coverRadius F * house (γ : F) ≤ Real.exp β) (hβA : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := exists_near γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have hclose : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((place_bound hβ w).trans (Real.exp_le_exp.mpr hβA))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end Places

theorem existsNormalForm : ExistsNormalForm := by
  intro F _ _ r m s i₁ i₂ γ β A hm hne hγ hjet hlin hβ hβA
  choose a₀ P₀ hP₀ using hlin
  choose τ hτ using exists_reduce γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := exists_balanced γ hγ hβ hβA (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    taylorAt s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else lowTerms (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => lowTerms (g i) m (fun c => -τ c)
  have hq2 : ∀ i, JetEq 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, coeff_zero_apply]
  have hg2 : ∀ i, JetEq 2 (g i) 0 := fun i => jetEq_aeval_zero L' (isHomogeneous_add i₁ a) (hq2 i)
  have hLg : ∀ i, aeval L (g i) = q i := fun i => aeval_sub_aeval_add i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → JetEq m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, coeff_lowTerms,
      coeff_zero_apply]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have hfirst : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := hfirst
            a_le := ?_
            a_two := ?_
            h_low := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i hi2
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, hi2, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ hne.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, totalDegree_lowTerms _ (by omega) _⟩
      rw [coeff_lowTerms]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, coeff_lowTerms]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := hjet (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := jetEq_aeval_zero L (isHomogeneous_sub i₁ a) (hD i hi)
    have hkey : normalJet i₁ a h i = taylorAt s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : normalJet i₁ a h i = L i + aeval L (h i) := by
        simp [normalJet, L]
      rw [e1, map_sub, map_sub, hLg, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : taylorAt s (P₀ i + P') = taylorAt s (P₀ i) + taylorAt s P' := by
      simp [taylorAt, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [coeff_zero_apply] at h0
    rw [e2, hkey, coeff_sub, coeff_add_apply, coeff_add_apply, hP' ν hν, h0, sub_zero]

theorem existsNormalForm_holds : ExistsNormalForm := existsNormalForm

end AbcNumberFields.DegreeFree
