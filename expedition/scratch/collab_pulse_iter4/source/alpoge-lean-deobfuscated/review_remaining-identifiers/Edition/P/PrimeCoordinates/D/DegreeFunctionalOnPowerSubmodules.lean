/- Reading edition
Defines a degree integral of a filtration against submodules, relates it to Gram pairings
via rescaled power filtrations, and proves superadditivity, submodularity, linear bounds
and vanishing on generated closures.
-/

module

public import P.Auxiliary.G.GramPairingLayerCakeFormula
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension
public import P.Auxiliary.A.ApproximationClosureDimensionTheory

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone FiniteRankModel SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] {M : FiniteRankModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dim_pow (X : M.Sub Unit) : size2 (M := M) (X.pow ι) = Fintype.card ι * size2 X := by
  simpa [size2, pow_bot, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (M.toMeasuredSystem.rel_pow_eq_card_mul ι X ⊥)

theorem dim_inf_pow_le_ker_add_map (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    size2 (M := M) (A ⊓ X.pow ι) ≤
      size2 (M := M) (A ⊓ comap2 t ⊥ ⊓ X.pow ι) + size2 (M := M) (A.map t ⊓ X.pow κ) := by
  rw [inf_right_comm]
  have h := ValuedLattice.val_mono (le_inf (map_mono2 t (@inf_le_left _ _ A _))
    ((map_mono2 t inf_le_right).trans (map_pow_le t X)))
  rw [val_eq_dim, val_eq_dim] at h
  linarith [dim_eq_map_add_ker t (A ⊓ X.pow ι)]

theorem dim_add_dim_eq (t : Matrix κ ι R) (B : M.Sub κ) :
    size2 (M := M) (⊤ : M.Sub ι) + size2 (M := M) (B ⊓ map t ⊤) =
      size2 (M := M) (B.comap2 t) + size2 (M := M) (map t ⊤) := by
  have h₁ := dim_eq_map_add_ker t (⊤ : M.Sub ι)
  have h₂ := dim_eq_map_add_ker t (comap2 t B)
  rw [← top_inf_eq (comap2 t B), map_inf_comap, inf_assoc, ← comap_inf2, inf_bot_eq] at h₂
  simp only [top_inf_eq, inf_comm _ B] at h₁ h₂
  linarith

theorem dim_inf_pow_comap_inequality (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    size2 (M := M) (⊤ ⊓ X.pow ι) + size2 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      size2 (M := M) (B.comap2 t ⊓ X.pow ι) + size2 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have h₂ := dim_eq_map_add_ker t (X.pow ι ⊓ comap2 t B)
  rw [map_inf_comap, inf_assoc, ← comap_inf2, inf_bot_eq, inf_comm _ B] at h₂
  have h₃ := ValuedLattice.val_inf_sub_le_of_le B (le_inf (map_mono2 t le_top) (map_pow_le t X))
  simp only [val_eq_dim] at h₃
  rw [top_inf_eq, inf_comm (comap2 t B), inf_assoc B]
  linarith [dim_eq_map_add_ker t (X.pow ι)]

def weightedIndicatorSum (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  size2 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then size2 S else 0

def degree5 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, weightedIndicatorSum x S a

theorem degree_eq_gram_indicator (x : M.F) (S : M.Sub Unit) : degree5 x S = pairing2 (Filtration2.indicator2 S) x := by
  rw [Filtration2.inner_indicator_eq_integral, degree5]
  congr 1 with a
  rw [weightedIndicatorSum, pow_unit, val_eq_dim, val_eq_dim]

theorem degree_integrand_eq_zero_of_is_empty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : weightedIndicatorSum x S = 0 := by
  funext a
  simp [weightedIndicatorSum, eq_of_isEmpty S ⊥, dim_bot]

section Power

variable (M ι) [Nonempty ι]

theorem inv_card_ne_zero : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

abbrev RescaledSubmodule : Type := (M.rescale _ (inv_card_ne_zero ι)).Sub ι

variable {M ι}

def rescaleSubmodule (S : M.Sub ι) : RescaledSubmodule M ι := S

theorem val_rescale_submodule (S : M.Sub ι) : val (rescaleSubmodule S) = size2 S / Fintype.card ι :=
  (dimension_rescale M _ (inv_card_ne_zero ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

def rescaledPower : M.Sub Unit →o RescaledSubmodule M ι := ⟨fun U => U.pow ι, fun _ _ h => pow_mono h⟩

theorem val_rescaled_power (U : M.Sub Unit) : val (rescaledPower ι U) = val U := by
  change ValuedLattice.val (rescaleSubmodule (SubmoduleModel.Sub.pow ι U)) = _
  rw [val_rescale_submodule, dim_pow, FiniteRankModel.val_eq_dim, mul_div_cancel_left₀ _ (by positivity)]

theorem rescaled_power_top : rescaledPower ι (⊤ : M.Sub Unit) = ⊤ := SubmoduleModel.Sub.pow_top

def powFiltration (x : M.F) : Filtration2 (RescaledSubmodule M ι) := Filtration2.map2 (rescaledPower ι) (val_rescaled_power ι) (rescaled_power_top ι) x

theorem dist_pow_filtration (x y : M.F) : dist (powFiltration ι x) (powFiltration ι y) = dist x y :=
  Filtration2.dist_map_of_preserves_inf _ (val_rescaled_power ι) (rescaled_power_top ι) (fun U V => SubmoduleModel.Sub.pow_inf U V) x y

theorem norm_pow_filtration (x : M.F) : norm2 (powFiltration ι x) = norm2 x := by
  have h0 : powFiltration ι (0 : M.F) = 0 := Filtration2.map_zero3 _ (val_rescaled_power ι) (rescaled_power_top ι)
  rw [MetricCone.norm2, MetricCone.norm2, ← h0, dist_pow_filtration]

theorem pow_filtration_box (x y : M.F) : powFiltration ι (x ⊞₂ y) = powFiltration ι x ⊞₂ powFiltration ι y :=
  Filtration2.map_box _ (val_rescaled_power ι) (rescaled_power_top ι) (fun U V => SubmoduleModel.Sub.pow_inf U V) x y

variable {ι}

theorem degree_integrand_eq_card_mul (x : M.F) (S : M.Sub ι) (a : ℝ) : weightedIndicatorSum x S a = Fintype.card ι *
    (val (rescaleSubmodule S ⊓ (powFiltration ι x).step a) - if a ≤ 0 then val (rescaleSubmodule S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [show (powFiltration ι x).step a = SubmoduleModel.Sub.pow ι (x.step a) from
    Filtration2.step_map _ (val_rescaled_power ι) (rescaled_power_top ι) x a, weightedIndicatorSum]
  change _ = _ * (ValuedLattice.val (rescaleSubmodule (S ⊓ SubmoduleModel.Sub.pow ι (x.step a))) - _)
  rw [val_rescale_submodule, val_rescale_submodule, mul_sub, mul_div_cancel₀ _ hc]
  split_ifs <;> simp [mul_div_cancel₀ _ hc]

theorem degree_eq_card_mul_gram (x : M.F) (S : M.Sub ι) :
    degree5 x S = Fintype.card ι * pairing2 (Filtration2.indicator2 (rescaleSubmodule S)) (powFiltration ι x) := by
  rw [degree5, Filtration2.inner_indicator_eq_integral, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (degree_integrand_eq_card_mul x S))

end Power

theorem integrable_degree_integrand (x : M.F) (S : M.Sub ι) : Integrable (weightedIndicatorSum x S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact degree_integrand_eq_zero_of_is_empty x S ▸ integrable_zero _ _ _
  · exact funext (degree_integrand_eq_card_mul x S) ▸ (Filtration2.integrable_centered_val_inf_step (rescaleSubmodule S) (powFiltration ι x)).const_mul _

private theorem degree_eq_zero_of_is_empty [IsEmpty ι] (x : M.F) (S : M.Sub ι) : degree5 x S = 0 := by
  simp [degree5, degree_integrand_eq_zero_of_is_empty x S]

theorem add_degree_le_degree_box (x y : M.F) (S : M.Sub ι) : degree5 x S + degree5 y S ≤ degree5 (x ⊞₂ y) S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [degree_eq_zero_of_is_empty]
  · rw [degree_eq_card_mul_gram, degree_eq_card_mul_gram, degree_eq_card_mul_gram, pow_filtration_box, ← mul_add]
    exact mul_le_mul_of_nonneg_left (MetricCone.inner_box_left_of_compatible _ _ _) (Nat.cast_nonneg _)

theorem exists_degree_le_mul_norm (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, degree5 x S ≤ C * norm2 x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, le_rfl, fun x => by simp [degree_eq_zero_of_is_empty]⟩
  refine ⟨Fintype.card ι * MetricCone.norm2 (Filtration2.indicator2 (rescaleSubmodule S)),
    mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun x => ?_⟩
  rw [degree_eq_card_mul_gram, mul_assoc, ← norm_pow_filtration ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (MetricCone.abs_inner_le_norm_mul_norm _ _)) (by positivity)

theorem degree_translate_indicator (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    degree5 ((Filtration2.indicator2 U).translate2 c) S = size2 (M := M) (S ⊓ U.pow ι) + c * size2 S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [degree_eq_zero_of_is_empty, eq_of_isEmpty S ⊥, eq_of_isEmpty (S ⊓ U.pow ι) ⊥, FiniteRankModel.dim_bot]
  have hP : powFiltration ι ((Filtration2.indicator2 U).translate2 c) = (powFiltration ι (Filtration2.indicator2 U)).translate2 c := rfl
  have hV : val (rescaleSubmodule S ⊓ rescaledPower ι U) = FiniteRankModel.size2 (S ⊓ SubmoduleModel.Sub.pow ι U) / Fintype.card ι :=
    val_rescale_submodule (S ⊓ SubmoduleModel.Sub.pow ι U)
  rw [degree_eq_card_mul_gram, hP, Filtration2.inner_translate_right, show powFiltration ι (Filtration2.indicator2 U) = Filtration2.indicator2 (rescaledPower ι U)
    from Filtration2.map_indicator _ _ _ _, Filtration2.inner_indicator_indicator, Filtration2.degree_indicator, hV, val_rescale_submodule]
  field_simp

theorem degree_top2 (x : M.F) : degree5 x (⊤ : M.Sub ι) = Fintype.card ι * x.mean2 := by
  rw [← Filtration2.inner_indicator_top, ← degree_eq_gram_indicator, degree5, degree5, ← integral_const_mul]
  congr 1 with a
  simp only [weightedIndicatorSum, top_inf_eq, dim_pow, FiniteRankModel.dim_top]; split_ifs <;> simp [mul_sub]

theorem degree_bot2 (x : M.F) : degree5 x (⊥ : M.Sub ι) = 0 := by
  simp [degree5, weightedIndicatorSum, FiniteRankModel.dim_bot]

theorem degree_add_le_of_dim_inequality {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {x : M.F} {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, size2 (M := M) (A ⊓ X.pow _) + size2 (M := M) (B ⊓ X.pow _) ≤
      size2 (M := M) (C ⊓ X.pow _) + size2 (M := M) (D ⊓ X.pow _)) (e : size2 A + size2 B = size2 C + size2 D) :
    degree5 x A + degree5 x B ≤ degree5 x C + degree5 x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) := integrable_degree_integrand x T
  rw [degree5, degree5, degree5, degree5, ← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a => ?_
  simp only [weightedIndicatorSum]; split_ifs <;> linarith [h (x.step a)]

theorem degree_supermodular (x : M.F) (A B : M.Sub ι) :
    degree5 x A + degree5 x B ≤ degree5 x (A ⊔ B) + degree5 x (A ⊓ B) := by
  refine degree_add_le_of_dim_inequality (fun X => ?_) (by rw [FiniteRankModel.dim_sup_add_dim_inf])
  have h1 := FiniteRankModel.dim_sup_add_dim_inf (A ⊓ SubmoduleModel.Sub.pow ι X) (B ⊓ SubmoduleModel.Sub.pow ι X)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [FiniteRankModel.dim_mono (sup_le (inf_le_inf_right (SubmoduleModel.Sub.pow ι X) (le_sup_left (b := B)))
    (inf_le_inf_right (SubmoduleModel.Sub.pow ι X) (le_sup_right (a := A))))]

theorem degree_le_ker_add_map (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    degree5 x A ≤ degree5 x (A ⊓ comap2 t ⊥ : M.Sub ι) + degree5 x (A.map t : M.Sub κ) := by
  simpa [degree_bot2] using degree_add_le_of_dim_inequality (x := x) (B := (⊥ : M.Sub ι))
    (fun X => by simpa [FiniteRankModel.dim_bot] using dim_inf_pow_le_ker_add_map X t A)
    (by rw [FiniteRankModel.dim_bot, FiniteRankModel.dim_eq_map_add_ker t A]; ring)

theorem degree_comap_inequality (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) :
    degree5 x (⊤ : M.Sub ι) + degree5 x (B ⊓ map t ⊤ : M.Sub κ) ≤
      degree5 x (B.comap2 t : M.Sub ι) + degree5 x (map t ⊤ : M.Sub κ) :=
  degree_add_le_of_dim_inequality (fun X => dim_inf_pow_comap_inequality X t B) (dim_add_dim_eq t B)

theorem degree_zero_of_generated {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mean2 = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), Generated 𝒰 ι S → degree5 x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, degree5 x U = 0) {S : M.Sub ι} (hS : Generated 𝒰 ι S) : degree5 x S = 0 := by
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact degree_bot2 x
  | @inf ι _ A B hA hB ihx2 hIndRight | @sup ι _ A B hA hB ihx2 hIndRight =>
    linarith [degree_supermodular x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA ihx2 =>
    linarith [degree_le_ker_add_map x t A, le _ _ (SubmoduleModel.Generated.map t hA),
      le _ _ (hA.inf (SubmoduleModel.Generated.comap t (SubmoduleModel.Generated.bot _)))]
  | @comap ι κ _ _ t B hB hIndRight =>
    have htop := degree_top2 (ι := ι) x
    have hT : SubmoduleModel.Generated 𝒰 κ (SubmoduleModel.Sub.map t ⊤) := SubmoduleModel.Generated.map t (SubmoduleModel.Generated.top ι)
    rw [hm, mul_zero] at htop
    linarith [degree_comap_inequality x t B, degree_supermodular x B (SubmoduleModel.Sub.map t ⊤),
      le _ _ hT, le _ _ (hB.sup hT), le _ _ (SubmoduleModel.Generated.comap t hB)]

private theorem gram_indicator_eq_zero_of_mem_closure {𝒰 : Set (M.Sub Unit)} {x : M.F}
    (h : ∀ S, Generated 𝒰 Unit S → degree5 x S = 0) {T : M.Sub Unit} (hT : T ∈ M.approxClosure 𝒰 Unit) :
    pairing2 (Filtration2.indicator2 T) x = 0 := by
  by_contra hNonzero
  have hp : 0 < |pairing2 (Filtration2.indicator2 T) x| := abs_pos.2 hNonzero
  have hn : 0 ≤ norm2 x := dist_nonneg
  obtain ⟨B, hB, hd⟩ := hT ((|pairing2 (Filtration2.indicator2 T) x| / (norm2 x + 1)) ^ 2) (by positivity)
  have h1 := Filtration2.abs_inner_indicator_sub_le T B x
  rw [← degree_eq_gram_indicator x B, h B hB, sub_zero] at h1
  have hs : √(ValuedLattice.dist2 T B) < |pairing2 (Filtration2.indicator2 T) x| / (norm2 x + 1) :=
    (Real.sqrt_lt' (by positivity)).2 hd
  have h2 : norm2 x * (|pairing2 (Filtration2.indicator2 T) x| / (norm2 x + 1)) < |pairing2 (Filtration2.indicator2 T) x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs.le hn]

theorem gram_zero_of_steps_in_approx_closure {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.mean2 = 0)
    (h : ∀ S, Generated 𝒰 Unit S → degree5 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.approxClosure 𝒰 Unit) :
    pairing2 x y = 0 := by
  rw [MetricCone.inner_comm, Filtration2.inner_eq_integral_centered_step y x]
  simp [gram_indicator_eq_zero_of_mem_closure h (hy _), hm]

end AuxiliaryTheory.PrimeCoordinates
