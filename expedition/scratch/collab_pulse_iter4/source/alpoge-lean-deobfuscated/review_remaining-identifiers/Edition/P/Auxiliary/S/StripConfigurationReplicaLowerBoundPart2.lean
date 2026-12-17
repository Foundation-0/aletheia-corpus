/- Reading edition
Uses a strip configuration of shift vectors to estimate quotient values of a replicated
tensor, bounding the flat value of the replicated tensor below by trapezoid values plus
lower half support and log fiber terms.
-/

module

public import P.Auxiliary.T.TrapezoidFlatValueUpperBoundPart2
public import P.Auxiliary.S.ShiftedProductSetoidChainBoundsPart2

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Measure2
open Flat (halfSupportIntegral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A} {ϖ L : ℝ}

structure StripConfiguration (k : A → EuclideanPlane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem StripConfiguration.nonneg2 (h : StripConfiguration k q ϖ) : 0 ≤ ϖ := by
  obtain ⟨a, -⟩ := h.left
  linarith [(h.box a).1, (h.box a).2.1]

private def hat (k : A → EuclideanPlane) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlane := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem hat_half_support_difference (h : StripConfiguration k q ϖ) : halfSupportIntegral (hat k ϖ) - halfSupportIntegral k = ϖ / 2 - lowerHalfSupportIntegral k := by
  have hc := halfSupport_add_base k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using h.box i) h.left ⟨q, h.right⟩
  have e : (![!₂[-ϖ, -0], !₂[0, -0]] : Fin 2 → EuclideanPlane) = ![!₂[-ϖ, 0], 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e] at hc
  rw [hat, hc, ← upper_add_lower_eq]; ring

private def sumPosition (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlane :=
  trapezoidPositions ξ L p.1 + hat k ϖ p.2

private def distinguishedSection (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem selected_point_fst (v : Bool ⊕ E) : (distinguishedSection q v).1 = v := by
  rcases v with ((_ | _) | _) <;> rfl

private theorem stage_factor_selected_point (h : StripConfiguration k q ϖ) (v : Bool ⊕ E) :
    sumPosition ξ L k ϖ (distinguishedSection q v) = trapezoidPositions ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [sumPosition, distinguishedSection, hat, trapezoidPositions, h.right, add_comm]

private theorem stage_factor_left_endpoint : sumPosition ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [sumPosition, hat, trapezoidPositions]

private theorem stage_quotient_value_upper_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) (hk : StripConfiguration k q ϖ) :
    quotientValue G (supportRestriction T) (sumPosition ξ L k ϖ) (scaledGermValuation (coordinateSetoid T) {.inl true}ᶜ (coordinateSetoid T (.inl false))) ≤
      G.val (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) +
        (ϖ / 2 - lowerHalfSupportIntegral k) * logFiberCard T (.inl false) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := support_nonempty2 h.ne
  letI := supportMulAction h
  have hs := extension_value_le G (supportRestriction T) (trapezoidPositions ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (coordinate_setoid_invariant h) (fun v _ => coordinate_quotient_transitive h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro (b | e) hWitness (b' | e') hv' hle
      · obtain rfl : b = false := by simpa using hWitness
        obtain rfl : b' = false := by simpa using hv'
        exact le_rfl
      · obtain rfl : b = false := by simpa using hWitness
        exact left_setoid_le_edge_setoid h e'
      · linarith [(h.range e).1, show ξ e ≤ -1 from hle]
      · exact edge_setoid_mono h hle) (u := .inl false) (by simp)
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, hat_half_support_difference hk, ← log_support_size_eq_log_quotient] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  rw [replicated_val_eq_quotient_value]
  refine quotient_value_le_of_factorization G _ fun ⟨v, i⟩ => ?_
  rcases i with a | i
  · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
  · left; simp [scaledGermValuation]

private theorem left_endpoint_volume_gain (hξ : ∀ e, 0 ≤ ξ e) (hk : StripConfiguration k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ imageHalfSupportIntegral (sumPosition ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q)) -
      imageHalfSupportIntegral (sumPosition ξ L k ϖ) (univ.image (distinguishedSection q)) := by
  have hH : 0 ≤ L + k q 1 := by linarith [(hk.box q).2.2]
  have he := halfSupport_option_sub (trapezoidPositions ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [trapezoidPositions, hξ, hH]) !₂[-ϖ, 0] (by simp [hk.nonneg2, hH])
  rw [half_support_integral_right_triangle hH, abs_neg, abs_of_nonneg hk.nonneg2, neg_sq] at he
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  refine le_trans (by linarith) (sub_le_sub
    (half_support_le_volume_of_covered (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (trapezoidPositions ξ (L + k q 1))) fun
      | none => ⟨_, by simp, stage_factor_left_endpoint⟩
      | some v => ⟨distinguishedSection q v, by simp, stage_factor_selected_point hk v⟩)
    (volume_le_half_support_of_mem_hull (y' := trapezoidPositions ξ (L + k q 1)) fun p hp => ?_))
  obtain ⟨v, -, rfl⟩ := mem_image.1 hp
  exact subset_convexHull ℝ _ ⟨v, (stage_factor_selected_point hk v).symm⟩

private theorem translated_points_volume_gain (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : StripConfiguration k q ϖ) (hL : 0 < L) :
    upperHalfSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L) ≤
      imageHalfSupportIntegral (sumPosition ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q))) -
        imageHalfSupportIntegral (sumPosition ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q)) := by
  haveI : Nonempty A := ⟨q⟩
  have hϖ := hk.nonneg2
  have hV := halfSupport_nonneg k
  have hq := (hk.box q).2.2
  have hH : 0 < L + k q 1 := by linarith
  obtain ⟨base, hbase⟩ : ∃ b : Bool ⊕ E → EuclideanPlane,
      b = Function.update (trapezoidPositions ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] := ⟨_, rfl⟩
  have ht := halfSupport_lift_lower_bound base (fun a => k a + -k q) (δ := halfSupportIntegral k) hH hϖ hY (by
      rintro ((_ | _) | e) <;> simp [hbase, trapezoidPositions, hϖ, hY]
      · linarith
      · constructor <;> linarith [hξ e]) ⟨q, add_neg_cancel _⟩ fun a =>
    ⟨by simp [(hk.box a).2.1, hk.right], by
      rw [← sub_eq_add_neg, ← dist_eq_norm, halfSupport_eq_halfPerimeter]
      exact dist_le_halfPerimeter (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have g1 : halfSupportIntegral k * (Y / (L + k q 1)) ^ 2 ≤ halfSupportIntegral k * (Y / L) ^ 2 := by gcongr; linarith
  have g2 : halfSupportIntegral k * (ϖ / (L + k q 1)) ≤ halfSupportIntegral k * (ϖ / L) := by gcongr; linarith
  rw [upper_translate k (-k q), PiLp.neg_apply] at ht
  refine le_trans (by linarith) (sub_le_sub
    (half_support_le_volume_of_covered (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
    (volume_le_half_support_of_mem_hull (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
      subset_convexHull ℝ _ ?_))
  · rcases i with ((_ | _) | e) | a
    · exact ⟨distinguishedSection q (.inl false), by simp, by simp [stage_factor_selected_point hk, hbase]⟩
    · exact ⟨(.inl false, .inr 0), by simp, by simp [stage_factor_left_endpoint, hbase]⟩
    · exact ⟨distinguishedSection q (.inr e), by simp, by simp [stage_factor_selected_point hk, hbase]⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i; fin_cases i <;> simp [sumPosition, hat, trapezoidPositions, hk.right] <;> ring
  · rcases mem_union.1 hp with hp | hp
    · rw [mem_singleton.1 hp, stage_factor_left_endpoint]; exact ⟨some (.inl true), by simp [hbase]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [stage_factor_selected_point hk]
      rcases v with ((_ | _) | e)
      · exact ⟨some (.inl false), by simp [hbase]⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr e), by simp [hbase]⟩

private theorem stage_quotient_value_lower_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) (hk : StripConfiguration k q ϖ)
    (hL : 0 < L) :
    G.val (mkLabeled T (trapezoidPositions ξ (L + k q 1))) + ϖ / 2 * logFiberCard T (.inl false) +
        (upperHalfSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L)) * logFiberCard T (.inl true) ≤
      quotientValue G (supportRestriction T) (sumPosition ξ L k ϖ) (scaledGermValuation (coordinateSetoid T) {.inl true}ᶜ (coordinateSetoid T (.inl false))) := by
  haveI := support_nonempty2 h.ne
  letI := supportMulAction h
  obtain ⟨κ, hκ⟩ : ∃ κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (PartitionPathRenaming T), κ = fun p =>
      if p ∈ univ.image (distinguishedSection q) then scaledGermValuation (coordinateSetoid T) {.inl true}ᶜ (coordinateSetoid T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have hKappaTensor : ∀ v, κ (distinguishedSection q v) = coordinateSetoid T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [scaledGermValuation, distinguishedSection, left_setoid_le_edge_setoid h]
  have hKappaOffImage : ∀ p ∉ univ.image (distinguishedSection q), κ p = ⊤ := fun p hp => by simp only [hκ]; exact if_neg hp
  have hinv : ∀ p, IsInvariant2 Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (distinguishedSection q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; rw [hKappaTensor]; exact coordinate_setoid_invariant h v
    · rw [hKappaOffImage p hp]; exact invariant_top
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => eq_of_all_coordinate_relations fun v => by
    have := hx (distinguishedSection q v); rwa [hKappaTensor] at this
  have s0 : G.val (mkLabeled T (trapezoidPositions ξ (L + k q 1))) ≤ quotientValue G (supportRestriction T) (sumPosition ξ L k ϖ) κ := by
    rw [val_eq_support_quotient_value]
    exact quotient_value_le_of_factorization G _ fun v => Or.inr ⟨distinguishedSection q v, stage_factor_selected_point hk v, (hKappaTensor v).le⟩
  have s1 := le_refine_value G (sumPosition ξ L k ϖ) (support_weight_smul h) (support_weight_ne_zero h.ne) hinv hsep
    (coordinate_setoid_invariant h (.inl false)) (coordinate_quotient_transitive h (.inl false)) hKappaOffImage (u := distinguishedSection q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (hKappaTensor _).le {(.inl false, .inr 0)}
  have s2 := le_refine_value G (sumPosition ξ L k ϖ) (support_weight_smul h) (support_weight_ne_zero h.ne)
    (IsInvariant2.refineOn hinv (coordinate_setoid_invariant h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      refine_on_le κ {(.inl false, .inr 0)} (coordinateSetoid T (.inl false)) p (hx p))
    (coordinate_setoid_invariant h (.inl true)) (coordinate_quotient_transitive h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (distinguishedSection q))
    (fun p hp => by
      rw [refine_on_of_not_mem _ _ fun h' => hp (mem_union_left _ h')]
      exact hKappaOffImage p fun h' => hp (mem_union_right _ h'))
    (u := distinguishedSection q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [refine_on_of_not_mem _ _ (by simp [distinguishedSection])]; exact (hKappaTensor _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 := left_endpoint_volume_gain (fun e => (h.range e).1) hk hL.le
  have c2 := translated_points_volume_gain h.range h.hYNonneg3 hk hL
  rw [← log_support_size_eq_log_quotient] at s1 s2
  have m1 := mul_le_mul_of_nonneg_right c1 (log_support_card_nonneg T (.inl false))
  have hMulLe := mul_le_mul_of_nonneg_right c2 (log_support_card_nonneg T (.inl true))
  refine le_trans (by linarith)
    (s2.trans (quotient_value_antitone G _ _ fun p => le_refine_on (le_refine_on ?_ fun h' => ?_) fun h' => ?_))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [scaledGermValuation]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl

theorem translated_tensor_value_lower_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) (hk : StripConfiguration k q ϖ) (hL : 0 < L) :
    G.val (mkLabeled T (trapezoidPositions ξ (L + k q 1))) + lowerHalfSupportIntegral k * logFiberCard T (.inl false) +
        (upperHalfSupportIntegral k - k q 1 - halfSupportIntegral k * (Y / L) ^ 2 - halfSupportIntegral k * (ϖ / L)) * logFiberCard T (.inl true) ≤
      G.val (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) := by
  linarith [stage_quotient_value_upper_bound h G hk (L := L), stage_quotient_value_lower_bound h G hk hL]

end AuxiliaryTheory.PlanarValuation.Measure2
