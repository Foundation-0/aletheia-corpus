/- Reading edition
Recursively covers points by irreducible sets admitting no dominance witness, using
bounded component decompositions and separating polynomials, and bounds the resulting
recursion.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.AdditionalResults.I.IrreducibleComponentCoverInduction
import P.UniformPoints.I.IndependentCoefficientDecomposition
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.GeneralTypeSpecializationAndCovers.Y
open MvPolynomial IntermediateField Coordinates4 Set UniformBounds2.ComponentCoverInduction
open UniformBounds2.GeneralPosition2 (CutOutInWeight2 points2)
open UniformPoints2.W (ackIterate Control ack_iterate_mono)

theorem exists_vanishing_polynomial2 {k : Type} [Field k] [CharZero k] {N δ c : ℕ} (t : Set k)
    (H : ∀ X : Set (Fin N → k), (∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ ∧ ∀ α, A.coeff α ∈ (adjoin ℚ t : Set k)) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
      (∃ e, UniformBounds2.GeneralPosition2.Dominates2 e X) → UniformPoints2.PointsInBoundedHypersurface c (adjoin ℚ t : Set k) X) (Z : Set (Fin N → k)) (hCutOut3 : CutOutInWeight2 δ Z) (dom : ∃ e, UniformBounds2.GeneralPosition2.Dominates2 e Z) :
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ c ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧ ∀ x ∈ points2 (adjoin ℚ t : Set k) Z, eval x P = 0 := by
  obtain ⟨T, hT, hDataZ⟩ := hCutOut3
  obtain ⟨coeffSubalgebra, hCoeffDef⟩ : ∃ coeffSubalgebra : Set (MvPolynomial (Fin N) k), coeffSubalgebra = {B | (B.totalDegree ≤ δ ∧ ∀ α, B.coeff α ∈ (adjoin ℚ t : Set k)) ∧ ∀ x ∈ points2 (adjoin ℚ t : Set k) Z, eval x B = 0} := ⟨_, rfl⟩
  by_cases h : ∀ B ∈ coeffSubalgebra, ∀ x ∈ Z, eval x B = 0
  · have e : Z = {x | ∀ A ∈ coeffSubalgebra, eval x A = 0} := Subset.antisymm (fun x hx B hB => h B hB x hx) fun y hy => by
      rw [hDataZ]
      intro A hA
      obtain ⟨n, u, B, li, dg, eA⟩ := exists_independent_coeff_decomposition2 (Ω := adjoin ℚ t) A
      have hMapMem : ∀ i, map (algebraMap (adjoin ℚ t) k) (B i) ∈ coeffSubalgebra := fun i => by
        rw [hCoeffDef]
        refine ⟨⟨(Finset.sup_mono (support_map_subset _ _)).trans ((dg i).trans (hT A hA)), fun α => by rw [coeff_map]; exact Subtype.mem _⟩, fun x hx => ?_⟩
        have ex : x = algebraMap (adjoin ℚ t) k ∘ fun j => (⟨x j, hx.2 j⟩ : adjoin ℚ t) := rfl
        have z : eval x A = 0 := (hDataZ ▸ hx.1 : x ∈ {x | ∀ A ∈ T, eval x A = 0}) A hA
        rw [eA, ex] at z
        rw [ex, ← map_eval, (eval_sum_eq_zero_iff_forall_eval_zero li B _).1 z i, map_zero]
      rw [eA, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hy _ (hMapMem i), mul_zero]
    obtain ⟨P, p1, p2, dyadic_theta_dependence_of_components⟩ := H Z ⟨coeffSubalgebra, fun A hA => (hCoeffDef ▸ hA : A ∈ {B | _}).1, e⟩ dom
    exact ⟨P, p1.trans (le_max_right _ _), p2, dyadic_theta_dependence_of_components⟩
  · push_neg at h
    obtain ⟨B, hB, x, hx, n⟩ := h
    rw [hCoeffDef] at hB
    exact ⟨B, hB.1.1.trans (le_max_left _ _), ⟨x, hx, n⟩, hB.2⟩

def DegreeBound2 (c₁ c₂ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, δ => c₁ δ
  | n + 1, δ => max δ (c₁ δ) * (DegreeBound2 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))) + 1) + (max δ (c₁ δ) + DegreeBound2 c₁ c₂ n (max (max δ (c₁ δ)) (c₂ (max δ (c₁ δ)))))

theorem hIndep13 {k : Type} [Field k] {N : ℕ} (Ω : Set k) (c₁ c₂ : ℕ → ℕ)
    (comp : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight2 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ c₁ δ ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 (c₁ δ) Z)
    (wittVariables : ∀ δ, N ≤ δ → ∀ Z : Set (Fin N → k), CutOutInWeight2 δ Z → (∃ e, UniformBounds2.GeneralPosition2.Dominates2 e Z) → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ max δ (c₂ δ) ∧ (∃ x ∈ Z, eval x P ≠ 0) ∧
      ∀ x ∈ points2 Ω Z, eval x P = 0) (n : ℕ) : ∀ δ, N ≤ δ → ∀ X : Set (Fin N → k), CutOutInWeight2 δ X → (∀ Z, Irred2 X Z → (N : ℕ∞) < (vanishingIdeal3 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ DegreeBound2 c₁ c₂ n δ ∧ points2 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 (DegreeBound2 c₁ c₂ n δ) Z ∧ ∀ e, ¬ UniformBounds2.GeneralPosition2.Dominates2 e Z := by
  induction n with
  | zero =>
    intro δ hN X c h
    obtain ⟨𝒵, h1, h2, h3⟩ := comp δ hN X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z hDataZ => ((h Z (h3 Z hDataZ).1).not_ge ?_).elim⟩
    simpa using vanishingIdeal_height_le (h3 Z hDataZ).1
  | succ n ih =>
    intro δ hN X c h
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = DegreeBound2 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : DegreeBound2 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have l₁ : c₁ δ ≤ B₁ := e₁ ▸ le_max_right _ _
    have n₁ : N ≤ B₁ := hN.trans (e₁ ▸ le_max_left _ _)
    have l₂ : B₁ ≤ B₂ := e₂ ▸ le_max_left _ _
    rw [eB]
    obtain ⟨𝒵, hTraceBounds, hTopGram, hRatioBound⟩ := comp δ hN X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ points2 Ω Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred2 X Y ∧ CutOutInWeight2 (B₁ + B₃) Y ∧ ∀ e, ¬ UniformBounds2.GeneralPosition2.Dominates2 e Y := fun Z hDataZ => by
      obtain ⟨iZ, hCutOut3⟩ := hRatioBound Z hDataZ
      by_cases q : ∃ e, UniformBounds2.GeneralPosition2.Dominates2 e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, dyadic_theta_dependence_of_components⟩ := wittVariables B₁ n₁ Z (cutOutInWeight_mono3 l₁ hCutOut3) q
        rw [← e₂] at p1
        obtain ⟨𝒴, hYProp, y2, hCubeAux⟩ := ih B₂ (n₁.trans l₂) {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := hCutOut3
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans (l₁.trans l₂)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishingIdeal_isPrime_of_irred iZ
            have := vanishingIdeal_isPrime_of_irred iY
            have lt : vanishingIdeal3 Z < vanishingIdeal3 Y := ⟨fun A hA => mem_vanishingIdeal_iff8.2 fun y hy => mem_vanishingIdeal_iff8.1 hA y (subset_of_irred iY hy).1,
              fun le => p2 (mem_vanishingIdeal_iff8.1 (le (mem_vanishingIdeal_iff8.2 fun y hy => (subset_of_irred iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        rw [← e₃] at hYProp hCubeAux
        refine ⟨𝒴, hYProp.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, dyadic_theta_dependence_of_components y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, hIndexMem8, hiYSpec⟩ := hCubeAux Y hY
        refine ⟨⟨?_, iY.2⟩, cutOutInWeight_mono3 (Nat.le_add_left _ _) hIndexMem8, hiYSpec⟩
        obtain ⟨T, -, hT⟩ := hIndexMem8
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨subset_of_irred iZ (subset_of_irred iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, cutOutInWeight_mono3 (l₁.trans (Nat.le_add_right _ _)) hCutOut3, fun e d => q ⟨e, d⟩⟩
    choose! f f1 f2 hCombined3 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_biUnion_le_mul2 (finite_of_encard_le_coe hTraceBounds) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' (hTraceBounds.trans (Nat.cast_le.2 l₁)) le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, hDataZ, hXMemZ⟩ := hTopGram.ge hx.1
      obtain ⟨Y, hY, hXMemY⟩ := f2 Z hDataZ ⟨hXMemZ, hx.2⟩
      exact ⟨Y, mem_biUnion hDataZ hY, hXMemY⟩
    · obtain ⟨Z, hDataZ, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, hIndexMem8, q⟩ := hCombined3 Z hDataZ Y hY
      exact ⟨iY, cutOutInWeight_mono3 (Nat.le_add_left _ _) hIndexMem8, q⟩

theorem recursive_cover_bound_le {c₁ c₂ : ℕ → ℕ} (b₁ : ∀ s, c₁ s ≤ ackIterate 7 (100 ^ 3) s) (b₂ : ∀ s, c₂ s ≤ ackIterate 20 (100 ^ 1) s) (n : ℕ) : ∀ δ, DegreeBound2 c₁ c₂ n δ ≤ ackIterate 20 (1000200 * (n + 1)) δ := by
  induction n with
  | zero => exact fun δ => (b₁ δ).trans (ack_iterate_mono (by norm_num) (by norm_num) le_rfl)
  | succ n ih =>
    intro δ
    obtain ⟨B₁, e₁⟩ : ∃ B₁, B₁ = max δ (c₁ δ) := ⟨_, rfl⟩
    obtain ⟨B₂, e₂⟩ : ∃ B₂, B₂ = max B₁ (c₂ B₁) := ⟨_, rfl⟩
    obtain ⟨B₃, e₃⟩ : ∃ B₃, B₃ = DegreeBound2 c₁ c₂ n B₂ := ⟨_, rfl⟩
    have eB : DegreeBound2 c₁ c₂ (n + 1) δ = B₁ * (B₃ + 1) + (B₁ + B₃) := by rw [e₃, e₂, e₁]; rfl
    have h1 : Control 20 1000000 δ B₁ := e₁ ▸ Control.max (Control.pairSub le_rfl) ((b₁ δ).trans (ack_iterate_mono (by norm_num) (by norm_num) le_rfl))
    have h2 : Control 20 1000100 δ (c₂ B₁) := Control.mono (Control.map_mem2 (b₂ B₁) h1 le_rfl) (by norm_num)
    have h3 : Control 20 1000100 δ B₂ := e₂ ▸ Control.max (Control.mono h1 (by norm_num)) h2
    have h4 : Control 20 (1000200 * (n + 1) + 1000100) δ B₃ := e₃ ▸ Control.map_mem2 (ih B₂) h3 le_rfl
    have h5 : Control 20 (1000200 * (n + 1) + 1000100) δ B₁ := Control.mono h1 (by omega)
    rw [eB]
    exact Control.mono (Control.add (Control.mul (Control.mono h5 (Nat.le_succ _)) (Control.succ_of_scale_by_q h4 (by norm_num) (by norm_num)) (by norm_num)) (Control.mono (Control.add h5 h4 (by norm_num)) (Nat.le_succ _)) (by norm_num)) (by omega)

theorem bounded_nondominating_cover_of_ratio_generation (uniform_box_bound_of_inputs : UniformPoints2.Y.UniformBoxBoundFromDominance) (decomposition_projection_bounds : UniformPoints2.Y.ComponentAndLinearImageBounds) : UniformPoints2.Y.BoundedNondominatingIrreducibleCover := fun v w => by
  obtain ⟨c₂, b₂, h₂⟩ := uniform_box_bound_of_inputs v w
  obtain ⟨c₁, b₁, h₁⟩ := decomposition_projection_bounds
  refine ⟨fun s => DegreeBound2 c₁ c₂ (s + 1) s, fun s => ?_, fun s k _ _ _ N hN t ht X hX => ?_⟩
  · have n1 : Control 21 1 s 250 := Control.discriminant_estimates_le_bound (j := 0) (by norm_num) (by norm_num)
    have hLinearSq : Control 21 2 s (250 * 250) := Control.mul n1 n1 (by norm_num)
    have hLinearCube : Control 21 3 s (250 * 250 * 250) := Control.mul hLinearSq (Control.mono n1 (by norm_num)) (by norm_num)
    have s2 : Control 21 3 s (s + 1 + 1) := Control.mono (Control.succ_of_scale_by_q (Control.succ_of_scale_by_q (Control.pairSub (j := 0) le_rfl) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    have hb : Control 21 4 s (1000200 * (s + 1 + 1)) := (Nat.mul_le_mul_right _ (by norm_num)).trans (Control.mul hLinearCube s2 (by norm_num))
    exact Control.mono (Control.ultrafilterProd (recursive_cover_bound_le b₁ b₂ (s + 1) s) (Control.pairSub le_rfl) hb (by norm_num)) (by norm_num)
  · exact hIndep13 (adjoin ℚ t : Set k) c₁ c₂ (fun δ hδ X c => (h₁ δ k N hδ X c).1) (fun δ hδ => exists_vanishing_polynomial2 t (h₂ δ k N hδ t ht)) (s + 1) s hN X hX
      fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le hN)).trans_le le_add_self
end UniformPoints2.GeneralTypeSpecializationAndCovers.Y
