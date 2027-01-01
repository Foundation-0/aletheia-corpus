import Ising.Shared.HighField.Operator.LimitPer

/-!
# AOO construction, stage S9: local interactions and their periodisation

An interaction `v ∈ X` is `D`-local (`aooLimitLocal D v`) if its coefficients vanish off the
rooted sets whose coordinate differences are at most `D`. The truncation `aooLimitTrunc D u` of
an interaction to these sets is `D`-local, has norm at most `‖u‖`, and converges to `u` in `X`
as `D → ∞` (`tendsto_norm_sub_aooLimitTrunc`).

For a translation-invariant family, sums over rooted sets can be re-indexed over the rooted
translates (`aooLimit_rooted_reindex`). Consequently, for a `D`-local interaction and `D < L`
(no collisions), the periodisation at a set `A' ∋ i'` of the torus is the sum of the
coefficients of the rooted sets `A` with `π_L(A) + i' = A'` (`aooLimitPer_eq_tsum_lift`).
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-! ### Local interactions and truncation -/

/-- An interaction is `D`-local if its coefficients vanish off the `D`-small rooted sets. -/
def aooLimitLocal (D : ℕ) (v : AooX) : Prop :=
  ∀ A : AooRooted, ¬ aooLimitSmall D A.1 → (v : lp (fun _ : AooRooted ↦ ℂ) 1) A = 0

/-- Scalar multiples of local interactions are local. -/
theorem aooLimitLocal_smul (c : ℂ) {D : ℕ} {v : AooX} (hv : aooLimitLocal D v) :
    aooLimitLocal D (c • v) := by
  intro A hA
  rw [aooX_smul_apply, hv A hA, mul_zero]

open scoped Classical in
/-- The coefficients of an interaction restricted to the `D`-small rooted sets form an `ℓ¹`
family. -/
theorem aooLimitTrunc_memℓp (D : ℕ) (u : AooX) :
    Memℓp (fun A : AooRooted ↦
      if aooLimitSmall D A.1 then (u : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun A ↦ ?_) (aooX_summable u)
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

open scoped Classical in
/-- The truncation of an interaction to the `D`-small rooted sets. -/
def aooLimitTrunc (D : ℕ) (u : AooX) : AooX :=
  ⟨⟨fun A ↦ if aooLimitSmall D A.1 then (u : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0,
    aooLimitTrunc_memℓp D u⟩, by
    intro A B x h
    have hiff : aooLimitSmall D B.1 ↔ aooLimitSmall D A.1 := by
      rw [h]
      exact aooLimitSmall_aooShiftSet x
    show (if aooLimitSmall D B.1 then (u : lp (fun _ : AooRooted ↦ ℂ) 1) B else 0) =
      if aooLimitSmall D A.1 then (u : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0
    rw [aooX_apply_eq_of_shift u h]
    simp only [hiff]⟩

open scoped Classical in
/-- Coefficients of the truncation. -/
theorem aooLimitTrunc_apply (D : ℕ) (u : AooX) (A : AooRooted) :
    (aooLimitTrunc D u : lp (fun _ : AooRooted ↦ ℂ) 1) A =
      if aooLimitSmall D A.1 then (u : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0 := rfl

/-- The truncation is local. -/
theorem aooLimitLocal_aooLimitTrunc (D : ℕ) (u : AooX) : aooLimitLocal D (aooLimitTrunc D u) := by
  intro A hA
  rw [aooLimitTrunc_apply]
  simp only [hA, ↓reduceIte]

/-- The truncation does not increase the norm. -/
theorem norm_aooLimitTrunc_le (D : ℕ) (u : AooX) : ‖aooLimitTrunc D u‖ ≤ ‖u‖ := by
  rw [aooX_norm_eq, aooX_norm_eq]
  refine (aooX_summable _).tsum_le_tsum (fun A ↦ ?_) (aooX_summable u)
  rw [aooLimitTrunc_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- **The truncations converge**: `‖u - T_D u‖ → 0` as `D → ∞`. -/
theorem tendsto_norm_sub_aooLimitTrunc (u : AooX) :
    Tendsto (fun D : ℕ ↦ ‖u - aooLimitTrunc D u‖) atTop (𝓝 0) := by
  have h1 : ∀ D : ℕ, ‖u - aooLimitTrunc D u‖ = ∑' A : AooRooted,
      ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A -
        (aooLimitTrunc D u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ := by
    intro D
    rw [aooX_norm_eq]
    rfl
  simp only [h1]
  have h2 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (D : ℕ) (A : AooRooted) ↦ ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A -
        (aooLimitTrunc D u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖)
    (g := fun _ ↦ (0 : ℝ)) (bound := fun A ↦ ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖)
    (aooX_summable u) (fun A ↦ ?_) (Eventually.of_forall fun D A ↦ ?_)
  · rwa [tsum_zero] at h2
  · obtain ⟨D₀, hD₀⟩ := aooLimitSmall_exists A.1
    refine tendsto_atTop_of_eventually_const (i₀ := D₀) fun D hD ↦ ?_
    rw [aooLimitTrunc_apply]
    simp only [aooLimitSmall_mono hD hD₀, ↓reduceIte, sub_self, norm_zero]
  · rw [norm_norm, aooLimitTrunc_apply]
    split_ifs
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
    · rw [sub_zero]

/-! ### Re-indexing over rooted translates -/

/-- **Re-indexing over rooted translates.** For an interaction `u` (a translation-invariant
family) and a bounded function `f` of finite sets,
`Σ_{A ∋ 0} u_A f(A) = Σ_{A ∋ 0} (u_A / |A|) Σ_{a ∈ A} f(A - a)`. -/
theorem aooLimit_rooted_reindex (u : AooX) (f : Finset AooL2 → ℂ) {M : ℝ}
    (hf : ∀ A, ‖f A‖ ≤ M) :
    ∑' A : AooRooted, (u : lp (fun _ : AooRooted ↦ ℂ) 1) A * f A.1 =
      ∑' A : AooRooted, aooLimitW u A * ∑ a ∈ A.1, f (aooShiftSet (-a) A.1) := by
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf ∅)
  -- the involution `(A, a) ↦ (A - a, -a)` on the pairs with `a ∈ A`
  set j : AooRooted × AooL2 → AooRooted × AooL2 := fun p ↦
    if h : p.2 ∈ p.1.1 then (⟨aooShiftSet (-p.2) p.1.1, aooShiftSet_neg_mem h⟩, -p.2) else p
    with hj
  have hj1 : ∀ (A : AooRooted) (a : AooL2) (h : a ∈ A.1),
      j (A, a) = (⟨aooShiftSet (-a) A.1, aooShiftSet_neg_mem h⟩, -a) := by
    intro A a h
    simp only [hj, h, ↓reduceDIte]
  have hj0 : ∀ (A : AooRooted) (a : AooL2), a ∉ A.1 → j (A, a) = (A, a) := by
    intro A a h
    simp only [hj, h, ↓reduceDIte]
  have hmem : ∀ (A : AooRooted) (a : AooL2), -a ∈ aooShiftSet (-a) A.1 := fun A a ↦
    mem_aooShiftSet.2 (by simpa using A.2)
  have hjj : Function.Involutive j := by
    rintro ⟨A, a⟩
    by_cases h : a ∈ A.1
    · rw [hj1 A a h, hj1 _ _ (hmem A a)]
      refine Prod.ext (Subtype.ext ?_) (neg_neg a)
      show aooShiftSet (- -a) (aooShiftSet (-a) A.1) = A.1
      rw [aooShiftSet_aooShiftSet, neg_neg, neg_add_cancel, aooShiftSet_zero]
    · rw [hj0 A a h, hj0 A a h]
  set G₁ : AooRooted × AooL2 → ℂ := fun p ↦
    if p.2 ∈ p.1.1 then aooLimitW u p.1 * f (aooShiftSet (-p.2) p.1.1) else 0 with hG₁
  set G₂ : AooRooted × AooL2 → ℂ := fun p ↦
    if p.2 ∈ p.1.1 then aooLimitW u p.1 * f p.1.1 else 0 with hG₂
  have hG : ∀ p, G₂ (j p) = G₁ p := by
    rintro ⟨A, a⟩
    by_cases h : a ∈ A.1
    · rw [hj1 A a h]
      have hW : aooLimitW u ⟨aooShiftSet (-a) A.1, aooShiftSet_neg_mem h⟩ = aooLimitW u A := by
        unfold aooLimitW
        rw [aooX_apply_eq_of_shift u (A := A) (x := -a) rfl, aooShiftSet_card]
      simp only [hG₁, hG₂, hmem A a, h, ↓reduceIte, hW]
    · rw [hj0 A a h]
      simp only [hG₁, hG₂, h, ↓reduceIte]
  -- summability
  set H : AooRooted × AooL2 → ℝ := fun p ↦
    if p.2 ∈ p.1.1 then ‖aooLimitW u p.1‖ * M else 0 with hH
  have hH0 : 0 ≤ H := by
    intro p
    simp only [hH, Pi.zero_apply]
    split_ifs
    · exact mul_nonneg (norm_nonneg _) hM
    · exact le_rfl
  have hWcard : ∀ A : AooRooted, (A.1.card : ℂ) * aooLimitW u A =
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) A := by
    intro A
    unfold aooLimitW
    rw [mul_div_cancel₀ _ (aooLimit_card_ne_zero A)]
  have hHfib : ∀ A : AooRooted, ∑' a, H (A, a) =
      ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ * M := by
    intro A
    rw [tsum_eq_sum (s := A.1) (fun a ha ↦ by simp [hH, ha]),
      Finset.sum_congr rfl (fun a ha ↦ by simp [hH, ha] :
        ∀ a ∈ A.1, H (A, a) = ‖aooLimitW u A‖ * M),
      Finset.sum_const, nsmul_eq_mul, ← hWcard A, norm_mul, Complex.norm_natCast]
    ring
  have hHs : Summable H := by
    refine (summable_prod_of_nonneg hH0).2 ⟨fun A ↦ ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := A.1) (fun a ha ↦ by simp [hH, ha])
    · exact ((aooX_summable u).mul_right M).congr fun A ↦ (hHfib A).symm
  have hG1s : Summable G₁ := by
    refine Summable.of_norm_bounded hHs fun p ↦ ?_
    simp only [hG₁, hH]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    · rw [norm_zero]
  have hG2s : Summable G₂ := by
    refine Summable.of_norm_bounded hHs fun p ↦ ?_
    simp only [hG₂, hH]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    · rw [norm_zero]
  -- fibre sums
  have hfib1 : ∀ A : AooRooted, ∑' a, G₁ (A, a) =
      aooLimitW u A * ∑ a ∈ A.1, f (aooShiftSet (-a) A.1) := by
    intro A
    rw [tsum_eq_sum (s := A.1) (fun a ha ↦ by simp [hG₁, ha]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [hG₁, ha]
  have hfib2 : ∀ A : AooRooted, ∑' a, G₂ (A, a) =
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) A * f A.1 := by
    intro A
    rw [tsum_eq_sum (s := A.1) (fun a ha ↦ by simp [hG₂, ha]),
      Finset.sum_congr rfl (fun a ha ↦ by simp [hG₂, ha] :
        ∀ a ∈ A.1, G₂ (A, a) = aooLimitW u A * f A.1),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hWcard A]
  calc ∑' A : AooRooted, (u : lp (fun _ : AooRooted ↦ ℂ) 1) A * f A.1
      = ∑' A : AooRooted, ∑' a, G₂ (A, a) := tsum_congr fun A ↦ (hfib2 A).symm
    _ = ∑' p, G₂ p := hG2s.tsum_prod.symm
    _ = ∑' p, G₂ (j p) := (Equiv.tsum_eq hjj.toPerm G₂).symm
    _ = ∑' p, G₁ p := tsum_congr hG
    _ = ∑' A : AooRooted, ∑' a, G₁ (A, a) := hG1s.tsum_prod
    _ = _ := tsum_congr hfib1

/-! ### The periodisation of a local interaction -/

/-- **Periodisation without collisions.** For a `D`-local interaction `v`, `D < L`, and a set
`A'` of the torus containing the site `i'`, the coefficient `(P_L v)(A')` is the sum of the
coefficients `v_A` of the rooted sets `A` with `π_L(A) + i' = A'`. -/
theorem aooLimitPer_eq_tsum_lift {D L : ℕ} [NeZero L] (hDL : D < L) {v : AooX}
    (hv : aooLimitLocal D v) {A' : Finset (AooTL L)} {i' : AooTL L} (hi : i' ∈ A') :
    aooLimitPer L v A' = ∑' A : AooRooted,
      if (aooLimitImg L A.1).image (· + i') = A' then
        (v : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0 := by
  classical
  set f : Finset AooL2 → ℂ :=
    fun A ↦ if (aooLimitImg L A).image (· + i') = A' then 1 else 0 with hf
  have hfb : ∀ A, ‖f A‖ ≤ (1 : ℝ) := by
    intro A
    simp only [hf]
    split_ifs <;> simp
  have h2 : ∀ A : AooRooted, (if (aooLimitImg L A.1).image (· + i') = A' then
      (v : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0) =
      (v : lp (fun _ : AooRooted ↦ ℂ) 1) A * f A.1 := by
    intro A
    simp only [hf]
    split_ifs <;> simp
  rw [tsum_congr h2, aooLimit_rooted_reindex v f hfb, aooLimitPer]
  refine tsum_congr fun A ↦ ?_
  by_cases hA : aooLimitSmall D A.1
  · congr 1
    have hinj := aooLimitProj_injOn hDL hA
    have key : ∀ a : AooL2, (aooLimitImg L (aooShiftSet (-a) A.1)).image (· + i') =
        (aooLimitImg L A.1).image (· + (i' - aooLimitProj L a)) := by
      intro a
      rw [aooLimitImg_aooShiftSet, Finset.image_image]
      refine Finset.image_congr fun y _ ↦ ?_
      simp only [Function.comp_apply, map_neg]
      abel
    simp only [hf, Finset.sum_boole]
    congr 1
    unfold aooLimitCnt
    symm
    refine Finset.card_bij (fun a _ ↦ i' - aooLimitProj L a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, (key a).symm.trans ha.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      exact hinj ha.1 hb.1 (sub_right_injective hab)
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hi' : i' ∈ (aooLimitImg L A.1).image (· + x) := hx.2 ▸ hi
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hi'
      obtain ⟨a, ha, rfl⟩ := mem_aooLimitImg.1 hy
      have hx' : i' - aooLimitProj L a = x := by
        rw [← hyx]
        abel
      refine ⟨a, ?_, hx'⟩
      rw [Finset.mem_filter]
      refine ⟨ha, ?_⟩
      rw [key a, hx']
      exact hx.2
  · unfold aooLimitW
    rw [hv A hA, zero_div, zero_mul, zero_mul]

end

end Ising3D
