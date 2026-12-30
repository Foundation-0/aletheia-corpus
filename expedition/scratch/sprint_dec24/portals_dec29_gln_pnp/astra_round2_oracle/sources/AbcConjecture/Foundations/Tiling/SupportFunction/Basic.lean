module

public import AbcConjecture.Foundations.Tiling.SupportFunction.Defs

@[expose] public section

open Bornology Real
noncomputable section
namespace AbcFoundations.Tiling.SupportFunction

theorem dirForm_add (θ : ℝ) (p q : E2) : dirForm θ (p + q) = dirForm θ p + dirForm θ q := by
  simp only [dirForm, PiLp.add_apply]; ring

theorem dirForm_sub (θ : ℝ) (p q : E2) : dirForm θ (p - q) = dirForm θ p - dirForm θ q := by
  simp only [dirForm, PiLp.sub_apply]; ring

theorem dirForm_smul (θ t : ℝ) (p : E2) : dirForm θ (t • p) = t * dirForm θ p := by
  simp only [dirForm, PiLp.smul_apply, smul_eq_mul]; ring

theorem dirForm_zero (θ : ℝ) : dirForm θ 0 = 0 := by simp [dirForm]

theorem dirForm_mk (θ a b : ℝ) : dirForm θ !₂[a, b] = a * cos θ + b * sin θ := by simp [dirForm]

theorem dirForm_add_pi (θ : ℝ) (p : E2) : dirForm (θ + π) p = -dirForm θ p := by
  simp only [dirForm, cos_add_pi, sin_add_pi]; ring

theorem norm_sq_eq (p : E2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_eq_sqrt (p : E2) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← norm_sq_eq, sqrt_sq (norm_nonneg p)]

theorem abs_dirForm_le (θ : ℝ) (p : E2) : |dirForm θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [norm_sq_eq, dirForm]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem dirForm_le_add_dist (θ : ℝ) (p q : E2) : dirForm θ p ≤ dirForm θ q + dist p q := by
  have h := (le_abs_self _).trans (abs_dirForm_le θ (p - q))
  rw [dirForm_sub, ← dist_eq_norm] at h
  linarith

theorem continuous_dirForm (p : E2) : Continuous fun θ => dirForm θ p := by
  unfold dirForm; fun_prop

theorem continuous_dirForm_pt (θ : ℝ) : Continuous (dirForm θ) := by
  unfold dirForm; fun_prop

theorem dirForm_le_add_angle (θ θ' : ℝ) (p : E2) : dirForm θ p ≤ dirForm θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, dirForm, dirForm]
  linarith

section sets
variable {K K' : Set E2} {θ : ℝ}

theorem bddAbove_image (hK : IsBounded K) (θ : ℝ) : BddAbove (dirForm θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((abs_dirForm_le θ p).trans (hR p hp))

theorem le_supp (hK : IsBounded K) {p : E2} (hp : p ∈ K) (θ : ℝ) : dirForm θ p ≤ supp K θ :=
  le_csSup (bddAbove_image hK θ) ⟨p, hp, rfl⟩

theorem supp_le (hne : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, dirForm θ p ≤ c) : supp K θ ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem supp_empty : supp ∅ = fun _ => 0 := by
  funext θ; simp [supp]

theorem supp_mono (h : K ⊆ K') (hne : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : supp K θ ≤ supp K' θ :=
  supp_le hne fun _ hp => le_supp hK' (h hp) θ

theorem supp_singleton (p : E2) (θ : ℝ) : supp {p} θ = dirForm θ p := by simp [supp]

theorem supp_periodic (K : Set E2) : Function.Periodic (supp K) (2 * π) := fun θ => by
  have : dirForm (θ + 2 * π) = dirForm θ := by
    funext p; simp only [dirForm, cos_add_two_pi, sin_add_two_pi]
  rw [supp, supp, this]

theorem continuous_supp (hK : IsBounded K) : Continuous (supp K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [supp_empty]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => supp_le hne fun p hp => ?_).continuous
  have h1 := dirForm_le_add_angle θ θ' p
  have h2 := le_supp hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem supp_add (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    supp (K + K') θ = supp K θ + supp K' θ := by
  have himage : dirForm θ '' (K + K') = dirForm θ '' K + dirForm θ '' K' :=
    Set.image_image2_distrib (dirForm_add θ)
  rw [supp, himage, csSup_add (h.image _) (bddAbove_image hK θ) (h'.image _) (bddAbove_image hK' θ)]
  rfl

open Pointwise in
theorem supp_smul (K : Set E2) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : supp (t • K) θ = t * supp K θ := by
  have himage : dirForm θ '' (t • K) = t • dirForm θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => dirForm_smul θ t p
  rw [supp, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem supp_convexHull (hK : IsBounded K) : supp (convexHull ℝ K) = supp K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (supp_le hne.convexHull fun p hp => ?_)
    (supp_mono (subset_convexHull ℝ K) hne (isBounded_convexHull.2 hK) θ)
  have hlin : IsLinearMap ℝ (dirForm θ) := ⟨dirForm_add θ, dirForm_smul θ⟩
  exact convexHull_min (fun q hq => le_supp hK hq θ) (convex_halfSpace_le hlin (supp K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem isBounded_range (y : V → E2) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem le_supp_range (y : V → E2) (v : V) (θ : ℝ) : dirForm θ (y v) ≤ supp (Set.range y) θ :=
  le_supp (isBounded_range y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem supp_range_le [Nonempty V] {y : V → E2} {c : ℝ} (h : ∀ v, dirForm θ (y v) ≤ c) :
    supp (Set.range y) θ ≤ c :=
  supp_le (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem continuous_supp_range (y : V → E2) : Continuous (supp (Set.range y)) :=
  continuous_supp (isBounded_range y)

omit [Fintype V] in
theorem supp_range_eq_iSup (y : V → E2) (θ : ℝ) :
    supp (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [supp, ← Set.range_comp]
  rfl

theorem supp_range_translate [Nonempty V] (y : V → E2) (c : E2) (θ : ℝ) :
    supp (Set.range fun v => y v + c) θ = supp (Set.range y) θ + dirForm θ c := by
  refine le_antisymm (supp_range_le fun v => ?_) (le_sub_iff_add_le.1 (supp_range_le fun v => ?_))
  · rw [dirForm_add]
    exact add_le_add_left (le_supp_range y v θ) _
  · rw [le_sub_iff_add_le, ← dirForm_add]
    exact le_supp_range (fun v => y v + c) v θ

theorem supp_range_option [Nonempty V] (y : V → E2) (b : E2) (θ : ℝ) :
    supp (Set.range fun o : Option V => o.elim b y) θ = max (dirForm θ b) (supp (Set.range y) θ) := by
  refine le_antisymm (supp_range_le ?_) (max_le ?_ (supp_range_le fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (le_supp_range y v θ).trans (le_max_right _ _)
  · exact le_supp_range (fun o : Option V => o.elim b y) none θ
  · exact le_supp_range (fun o : Option V => o.elim b y) (some v) θ

theorem supp_pair (p q : E2) (θ : ℝ) : supp (Set.range ![p, q]) θ = max (dirForm θ p) (dirForm θ q) := by
  refine le_antisymm (supp_range_le fun i => ?_)
    (max_le (le_supp_range ![p, q] 0 θ) (le_supp_range ![p, q] 1 θ))
  fin_cases i <;> simp

theorem supp_triple (p q r : E2) (θ : ℝ) :
    supp (Set.range ![p, q, r]) θ = max (dirForm θ p) (max (dirForm θ q) (dirForm θ r)) := by
  refine le_antisymm (supp_range_le fun i => ?_) (max_le (le_supp_range ![p, q, r] 0 θ)
    (max_le (le_supp_range ![p, q, r] 1 θ) (le_supp_range ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end AbcFoundations.Tiling.SupportFunction
