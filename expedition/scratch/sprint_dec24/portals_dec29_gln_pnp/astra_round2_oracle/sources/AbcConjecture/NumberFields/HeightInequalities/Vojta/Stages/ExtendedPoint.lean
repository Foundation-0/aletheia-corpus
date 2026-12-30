module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.StagesOfExtendedPoint

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open MvPolynomial NumberField Module AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)
open AbcNumberFields.V (evalAt)

namespace ExtendedPoint

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_zero₅ : lh (0 : 𝓞 F) = 0 := by
  simp [lh, NumberField.house]

theorem logHouse_natCast_eq (laws : HouseLaws) (n : ℕ) : lh (n : 𝓞 F) = lp n := by
  simpa using ((laws F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem logHouse_one_eq_zero (laws : HouseLaws) : lh (1 : 𝓞 F) = 0 := by
  simpa [lp] using logHouse_natCast_eq (F := F) laws 1

theorem logHouse_prod_le₂ (laws : HouseLaws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    lh (∏ i ∈ s, g i) ≤ ∑ i ∈ s, lh (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_one_eq_zero laws]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((laws F).2 (g a) (∏ i ∈ s, g i)).1]

theorem logHouse_pow_le₄ (laws : HouseLaws) (x : 𝓞 F) (n : ℕ) : lh (x ^ n) ≤ n * lh x := by
  simpa using logHouse_prod_le₂ laws (Finset.range n) (fun _ => x)

theorem logHouse_monomial_le (laws : HouseLaws) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, lh (y j) ≤ B) : lh (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (logHouse_prod_le₂ laws _ _).trans (Finset.sum_le_sum fun j _ =>
    (logHouse_pow_le₄ laws _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem logHouse_sum_le₄ (laws : HouseLaws) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, lh (g i) ≤ B) : lh (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logHouse_zero₅, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((laws F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (lh (g a)) (lh (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem logHouse_det_le (laws : HouseLaws) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, lh (A i j) ≤ B) :
    lh A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have hterm : ∀ π : Equiv.Perm μ, lh (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : lh (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (logHouse_prod_le₂ laws _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((laws F).2 _ 0).2.2.1]
  refine (logHouse_sum_le₄ laws _ _ (by positivity) fun π _ => hterm π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem coeff_sub_le (laws : HouseLaws) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, lh (P.coeff m) ≤ A) (hQ : ∀ m, lh (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    lh ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((laws F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((laws F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem coeff_add_le (laws : HouseLaws) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, lh (P.coeff m) ≤ A) (hQ : ∀ m, lh (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    lh ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((laws F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem coeff_X_mul_le {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, lh (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : lh ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [logHouse_zero₅]

theorem coeff_rename_le {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, lh (P.coeff m) ≤ A) (m : κ →₀ ℕ) : lh ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, logHouse_zero₅]
    exact hA

theorem coeff_monomial_one_le (laws : HouseLaws) {ι : Type} (s m : ι →₀ ℕ) :
    lh ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [logHouse_one_eq_zero laws]
  · rw [logHouse_zero₅]

theorem coeff_X_le (laws : HouseLaws) {ι : Type} (s : ι) (m : ι →₀ ℕ) : lh ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact coeff_monomial_one_le laws _ m


theorem coeff_extendedRel_le (laws : HouseLaws) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, lh (den.coeff m) ≤ B) (hnum : ∀ l m, lh ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : Extended α β μ →₀ ℕ) : lh ((extendedRel den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → Extended α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := coeff_sub_le laws (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact coeff_X_mul_le hB (coeff_rename_le hinj hB hden) _ m)
      (coeff_rename_le hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [extendedRel]
    linarith
  · cases s
    · have h := coeff_sub_le laws (coeff_X_le (F := F) laws (Sum.inr (Sum.inl 1)))
        (coeff_X_mul_le hB (coeff_rename_le hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [extendedRel]
      linarith
    · have h := coeff_sub_le laws (coeff_X_le (F := F) laws (Sum.inr (Sum.inl 2)))
        (coeff_monomial_one_le (F := F) laws
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [extendedRel, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := coeff_sub_le laws (coeff_X_le (F := F) laws (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (coeff_add_le laws (coeff_X_mul_le le_rfl (coeff_monomial_one_le (F := F) laws
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (coeff_X_mul_le le_rfl (coeff_X_le (F := F) laws (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [extendedRel, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem totalDegree_extendedRel_le {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (hmon : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (extendedRel den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [extendedRel]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → Extended α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → Extended α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [extendedRel]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → Extended α β μ) den).trans hden
      omega
    · simp only [extendedRel]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [extendedRel]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → Extended α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := hmon i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end ExtendedPoint

open ExtendedPoint in
theorem extendedPointExistsOf : ExtendedPointExistsOf := by
  intro laws short bound balanced evalSpec γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨Cs, hCs⟩ := short d μ
  obtain ⟨CB, hCB⟩ := balanced d
  obtain ⟨Nd, hNd⟩ := bound γ α den
  choose Nn hNn using fun l => bound γ α (num l)
  set N : ℕ := Nd + ∑ l, Nn l
  have hNdN : Nd ≤ N := Nat.le_add_right _ _
  have hNnN : ∀ l, Nn l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set Dm : ℕ := ∑ i, Finsupp.degree (mon i)
  have hmonDm : ∀ i, Finsupp.degree (mon i) ≤ Dm := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + Dm * k + |Cs| + 1 with hW
  set cG : ℝ := N * K + |CB| with hcG
  set cm : ℝ := W + |Cs| with hcm
  set cdet : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with hcdet
  set C : ℝ := k + N * K + (d * (N * K) + |CB|) + cG + (a * k + E * cG) + 2 * W + cm + cdet + (d + 1) * |CB| +
    (N + 2) + ((N + a + E + Dm + 2 : ℕ) : ℝ) + |Cs| with hC
  have hCB0 := abs_nonneg CB
  have hCs0 := abs_nonneg Cs
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have n2 : 0 ≤ (N : ℝ) * K := by positivity
  have n3 : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have n4 : 0 ≤ cG := by rw [hcG]; positivity
  have n5 : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have n6 : 0 ≤ W := by
    have : 0 ≤ (Dm : ℝ) * k := by positivity
    linarith
  have n7 : 0 ≤ cm := by linarith
  have n8 : 0 ≤ cdet := by rw [hcdet]; positivity
  have n9 : 0 ≤ ((d : ℝ) + 1) * |CB| := by positivity
  have n10 : 0 ≤ ((N + a + E + Dm + 2 : ℕ) : ℝ) := by positivity
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC0, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ hρ1 hP hrel
  have hlD1 : 1 ≤ lD F := (laws F).1
  have hρJ : 1 ≤ ρ * J := hlD1.trans hP.discr
  have hJ0 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hρJJ : ρ * J ≤ J := mul_le_of_le_one_left hJ0.le hρ1
  have hJ1 : 1 ≤ J := by linarith
  have hlDJ : lD F ≤ J := hP.discr.trans hρJJ
  have hCJ : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h hJ0.le
  have hkJ : 0 ≤ (k : ℝ) * J := by positivity
  have hKJ : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, lh (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJ0.le)
  have hcK : ∀ g, lh (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have hzK : ∀ l, lh (z l) ≤ K * J := fun l => by linarith [hz l]
  have hCBl : CB * lD F ≤ |CB| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self CB) (by linarith)).trans (mul_le_mul_of_nonneg_left hlDJ hCB0)
  have hCsl : Cs * lD F ≤ |Cs| * lD F := mul_le_mul_of_nonneg_right (le_abs_self Cs) (by linarith)
  have hCsJ : |Cs| * lD F ≤ |Cs| * J := mul_le_mul_of_nonneg_left hlDJ hCs0
  set D := evalAt c (z ∘ Sum.inl) den with hDdef
  have hDle : lh D ≤ N * K * J := by
    have h := (hNd.2 F c (K * J) (by linarith) hcK).2 (z ∘ Sum.inl) fun l => hzK _
    have : (Nd : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hNdN) (by linarith)
    linarith
  obtain ⟨ζ, hζ0, hζ, hG, hnorm⟩ := hCB F hd D (lh D) hP.den_ne le_rfl
  have hGle : lh (ζ * D) ≤ cG * J := by rw [hcG]; linarith
  have hζle : lh ζ ≤ (d * (N * K) + |CB|) * J := by
    have := mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, lh (y i) ≤ Dm * k * J := fun i =>
    (logHouse_monomial_le laws (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmonDm i) (by positivity))
  set Xw : ℝ := r * J + Dm * k * J + |Cs| * lD F with hXw
  have hrJ : 0 < r * J := mul_pos hr hJ0
  have hXw0 : 0 ≤ Xw := by
    have : 0 ≤ (Dm : ℝ) * k * J := by positivity
    have : 0 ≤ |Cs| * lD F := mul_nonneg hCs0 (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp Xw⌉₊
  have hexp1 : 1 ≤ Real.exp Xw := Real.one_le_exp hXw0
  have hwge : Real.exp Xw ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hexp1.trans hwge
  have hw0 : 0 < w := hw1
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw0
  have hlogw_ge : Xw ≤ Real.log w := (Real.log_exp Xw).symm.le.trans (Real.log_le_log (Real.exp_pos _) hwge)
  have hlogw_le : Real.log w ≤ Xw + 1 := by
    have hwlt : (w : ℝ) < Real.exp Xw + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (Xw + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos Xw).le
      linarith
    exact (Real.log_le_log hwpos h2).trans (Real.log_exp _).le
  have hlogW : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have hlhw : lh (w : 𝓞 F) = Real.log w := by
    rw [logHouse_natCast_eq laws]
    unfold lp
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdet, hbd⟩ := hCs F hd y w (r * J) (Dm * k * J) hrJ.le hy (by linarith) hrel
  have hmle : ∀ b i, lh (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [hcm]
    linarith [(hbd b i).1]
  have htle : ∀ b, lh (t b) ≤ 2 * W * J := fun b => by linarith [(hbd b b).2.1]
  have hvle : ∀ b i, lh (v b i) ≤ 2 * W * J := fun b i => by linarith [(hbd b i).2.2]
  set x : Extended α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have hev : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = evalAt c (z ∘ Sum.inl) g := fun g =>
    evalSpec γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, lh ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((hNd.2 F c (ρ * J) hρJ hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hNdN) (by linarith))
  have hnum : ∀ l m, lh ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((hNn l).2 F c (ρ * J) hρJ hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hNnN l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, hζ0, hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [hev, hev, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [hev, ← hDdef, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 2)) - X (Sum.inl (Sum.inl u)) ^ a * X (Sum.inr (Sum.inl 1)) ^ E) = 0
        rw [map_sub, map_mul, map_pow, map_pow, eval_X, eval_X, eval_X]
        exact sub_self _
    · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
        rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) + X (Sum.inr (Sum.inl 3)) *
          X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
      rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
      exact sub_self (t b * y i + (w : 𝓞 F) * v b i)
  ·
    rintro (l | i | b | ⟨b, i, s⟩)
    · exact (hz l).trans (hCJ _ (by linarith))
    · fin_cases i
      · exact hζle.trans (hCJ _ (by linarith))
      · exact hGle.trans (hCJ _ (by linarith))
      · show lh (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((laws F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (logHouse_pow_le₄ laws (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (logHouse_pow_le₄ laws (ζ * D) E).trans (mul_le_mul_of_nonneg_left hGle (Nat.cast_nonneg E))
        have h4 := hCJ (a * k + E * cG) (by linarith)
        linarith
      · show lh (w : 𝓞 F) ≤ C * J
        have := hCJ (2 * W) (by linarith)
        linarith
    · show lh (t b) ≤ C * J
      have := hCJ (2 * W) (by linarith)
      linarith [htle b]
    · cases s
      · show lh (v b i) ≤ C * J
        have := hCJ (2 * W) (by linarith)
        linarith [hvle b i]
      · exact (hmle b i).trans (hCJ _ (by linarith))
  ·
    have := hCJ W (by linarith)
    linarith
  ·
    intro b j
    show lh (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * lD F
    have := mul_le_mul_of_nonneg_right (show |Cs| ≤ C by linarith) (show 0 ≤ lD F by linarith)
    linarith [(hbd b j).1]
  ·
    show (d : ℝ) * lh (ζ * D) ≤ lp (Algebra.norm ℤ (ζ * D)) + C * lD F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * CB * lD F ≤ ((d : ℝ) + 1) * |CB| * lD F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self CB) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |CB| ≤ C by linarith) (show 0 ≤ lD F by linarith)
    linarith
  ·
    show lh (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((laws F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((laws F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((laws F).2 (ζ * D) D).1
    have h4 := logHouse_det_le laws (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg n7 hJ0.le) fun b j => hmle b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ cdet * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [hcdet]
      linarith
    have h6 := hCJ (cG + N * K + W + cdet) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := totalDegree_extendedRel_le (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((hNd.1 _ c).trans hNdN) (fun l => ((hNn l).1 _ c).trans (hNnN l)) hmonDm q
      have h' : ((extendedRel (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + Dm + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := coeff_extendedRel_le laws (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end AbcNumberFields.Extra.Vojta.Stages
