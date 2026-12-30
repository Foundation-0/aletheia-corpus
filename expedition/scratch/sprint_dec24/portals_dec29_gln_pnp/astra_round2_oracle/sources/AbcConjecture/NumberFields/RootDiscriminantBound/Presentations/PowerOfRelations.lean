import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField MvPolynomial

private def Near {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem Near.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : Near m d x y) (h' : Near m e x' y') : Near m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem Near.one {R : Type} [CommRing R] (m : Ideal R) : Near m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem Near.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : Near m d x y) (k : ℕ) : Near m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using Near.one m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem Near.prod {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, Near m (d i) (x i) (y i)) :
    Near m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Near.one m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem degree_lt_two {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have hk1 : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [hk1]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra hne
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem coeff_single_mul {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def taylorF : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def evalInField : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def linPart (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((taylorF s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem taylorF_eq (P : MvPolynomial (Fin r) ℤ) :
    taylorF s P = map (algebraMap (𝓞 F) F) (taylorAt s P) := by
  rw [taylorAt, map_aeval_int (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [taylorF, Function.comp_def]

omit [NumberField F] in
private theorem coeff_zero_taylorF (P : MvPolynomial (Fin r) ℤ) :
    (taylorF s P).coeff 0 = evalInField s P := by
  rw [← constantCoeff_eq]
  simp only [taylorF, evalInField, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from map_aeval_int _ _ P]
  simp [Function.comp_def]

private theorem mem_relations_iff (P : MvPolynomial (Fin r) ℤ) :
    P ∈ relations s ↔ evalInField s P = 0 := by
  rw [relations, RingHom.mem_ker]
  simp only [evalInField, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (map_aeval_int (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem taylorF_mem_of_jetEq {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : JetEq a (taylorAt s P) 0) : taylorF s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [taylorF_eq, coeff_map, hP x hx]
  simp

private theorem taylorF_mem_pow {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ relations s ^ k) :
    taylorF s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (taylorF s) (relations s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, coeff_zero_taylorF, ← mem_relations_iff]
    exact hQ
  have := Ideal.mem_map_of_mem (taylorF s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem near_linPart {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ relations s) :
    Near (idealOfVars (Fin r) F) 1 (taylorF s g) (linPart s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases degree_lt_two x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, coeff_zero_taylorF, (mem_relations_iff s g).1 hg]
      simp [linPart, coeff_C_mul, coeff_X]
    · simp [linPart, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem near_value (c : MvPolynomial (Fin r) ℤ) :
    Near (idealOfVars (Fin r) F) 0 (taylorF s c) (C (evalInField s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, coeff_zero_taylorF, coeff_zero_C, sub_self]


private theorem exists_inverse {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ relations s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ relations s)
    (htf : ∀ P ∈ relations s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (linPart s (f j)) = X j := by
  classical
  set c : F := evalInField s t * ((δ : 𝓞 F) : F) with hc_def
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mem_relations_iff s t).2 h)) (by simpa using hδ)
  have hrow : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, evalInField s (g j) * (taylorF s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (taylorF s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [taylorF_eq, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have hPI : P ∈ relations s := by
      rw [mem_relations_iff, ← coeff_zero_taylorF, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P hPI)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (taylorF s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeff_single_mul, coeff_zero_taylorF,
      (mem_relations_iff s _).1 (hf _), (mem_relations_iff s P).1 hPI, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [hc_def, mul_comm]
    · have hne : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, hne]
  choose g hg using hrow
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (taylorF s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * evalInField s (g i j)
  have hHB : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have hBH : B * H = 1 := mul_eq_one_comm.1 hHB
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have hrowBH : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun hBH j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [linPart, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [hrowBH]

private theorem aeval_mem_pow_succ {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ relations s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ relations s)
    (htf : ∀ P ∈ relations s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (hWt : taylorF s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ relations s ^ (n + 1) := by
  classical
  obtain ⟨σ, hσX, hσL⟩ := exists_inverse s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (evalInField s) W with hV_def
  have hnear : taylorF s (aeval f W) - aeval (linPart s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : taylorF s (aeval f W) =
        ∑ d ∈ W.support, taylorF s (W.coeff d) * ∏ i, taylorF s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (linPart s ∘ f) V =
        ∑ d ∈ W.support, C (evalInField s (W.coeff d)) * ∏ i, linPart s (f i) ^ d i := by
      rw [hV_def, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdeg := hW d (mem_support_iff.1 hd)
    have h := (near_value s (W.coeff d)).mul (Near.prod Finset.univ d
      (fun i => taylorF s (f i) ^ d i) (fun i => linPart s (f i) ^ d i)
      fun i _ => by simpa using (near_linPart s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, hdeg] at h
    exact h.2
  have hV : aeval (linPart s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ hWt hnear
    rwa [sub_sub_cancel] at this
  have hσV : σ (aeval (linPart s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, hσL]
    exact aeval_X_left_apply V
  have hσm : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hσX i
  have hVm : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, hσV] at this
    exact Ideal.pow_right_mono hσm _ this
  have hcoeff : ∀ d, W.coeff d ∈ relations s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mem_relations_iff]
    have := (mem_pow_idealOfVars_iff' _ _).1 hVm d (by rw [hW d h0]; omega)
    rwa [hV_def, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem mul_mem_pow_succ {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, JetEq 2 (taylorAt s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ relations s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ relations s)
    (htf : ∀ P ∈ relations s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ relations s ^ n)
    (hPt : taylorF s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ relations s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ relations s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have htn : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * relations s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * relations s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at htn
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, hWP⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 htn
  set W' := homogeneousComponent n W with hW'_def
  have hrest : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, hW'_def, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have hrestI : ψ (W - W') ∈ relations s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ hrest
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have hW'deg : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [hW'_def, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have hW't : taylorF s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← hWP, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hPt) (taylorF_mem_pow s hrestI)
  rw [← hWP, hsplit]
  exact Ideal.add_mem _ (aeval_mem_pow_succ s hδ hdiff hf ht htf n W' hW'deg hW't) hrestI

end Expansion

theorem powerOfRelationsOf : PowerOfRelationsOf := by
  intro hLG F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have hPn : P ∈ relations s ^ n := ih P fun μ hμ => hP μ (by omega)
    have hPt := taylorF_mem_of_jetEq s hP
    by_contra hnot
    have hJ : (relations s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (relations s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hJ
    by_cases hIM : relations s ≤ M
    · obtain ⟨f, hf, t, htM, htf⟩ := hLG F r s M hsurj hM hIM
      have hmem := mul_mem_pow_succ s hδ hdiff hf (fun h => htM (hIM h)) htf n hPn hPt
      have : t ^ n ∈ M := hJM (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact htM (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, huM⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (relations s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact huM (hM.isPrime.mem_of_pow_mem _ (hJM this))

end AbcNumberFields.DegreeFree
