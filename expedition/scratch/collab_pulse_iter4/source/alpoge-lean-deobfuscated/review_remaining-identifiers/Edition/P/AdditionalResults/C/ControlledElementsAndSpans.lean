/- Reading edition
Proves closure properties of derivation-controlled elements under products, level changes,
and spans, and shows controlled elements at a fixed level form a finitely generated
subspace.
-/

import P.AdditionalResults.V.ValuationControlAssignments

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.TranscendenceDescentArguments
open Submodule Set
open Fintype (card)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {y : σ → K} {D : σ → Derivation k K K} (control_assignment_properties_proof : ControlAssignmentProperties) (hHomog19 : TranscendenceBasisWithDualDerivations y D)
  {μ : ValuationSubring K → ℕ} {m m' : ℕ} {g g' : K}
include control_assignment_properties_proof hHomog19
theorem mul35 (a : AdaptedHeightBound D μ m (fun _ => 1) g) (b : AdaptedHeightBound D μ m' (fun _ => 1) g') : AdaptedHeightBound D μ (m + m') (fun _ => 1) (g * g') := by
  simpa only [mul_one] using ((control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 μ m _).2.2 g a).1 m' _ g' b
theorem controlAssignment_mono_level {n n' : ℕ} (a : AdaptedHeightBound D (fun _ => max n 1) m (fun _ => 1) g) (h : n ≤ n') : AdaptedHeightBound D (fun _ => max n' 1) m (fun _ => 1) g :=
  ((control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 _ m _).2.2 g a).2.1 _ _ fun _ => ⟨le_rfl, .inr ⟨by omega, by omega⟩⟩
theorem up (controlStep : localJacobianBoundProperties) (h : ∀ β ∈ insert 1 (range y), AdaptedHeightBound D μ m (fun _ => 1) (g * β ^ (2 * card σ))) : AdaptedHeightBound D μ (m + 1) (fun _ => 1) g := by
  have h1 : AdaptedHeightBound D μ m (fun O => (ht y O ^ (2 * card σ))⁻¹) g := fun O o π u => by
    obtain ⟨β, b, prodB, e⟩ := exists_mem_valuation_eq_height (b := y) (O := O)
    have := (h β b O o π u).smul (g' := (β ^ (2 * card σ))⁻¹) (γ' := (ht y O ^ (2 * card σ))⁻¹) (by rw [map_inv₀, map_pow, e, mul_one])
    rwa [mul_comm g, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ prodB)] at this
  have h2 := ((control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 μ m _).2.2 g h1).1 1 _ 1 ((control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 μ 1 _).2.1 1 fun O o => (controlStep k K hHomog19.fg σ y D hHomog19 O o).1)
  rw [mul_one] at h2
  exact fun O o π u => (h2 O o π u).mono (inv_mul_cancel₀ (pow_ne_zero _ (height_pos y O).ne')).le
theorem powerScale (controlStep : localJacobianBoundProperties) (m0 : 0 < m) {n M c : ℕ} {s : Fin n → K} {x : Fin M → K} {θ : K} (hs : ∀ i, AdaptedHeightBound D μ m (fun _ => 1) (s i) ∧ UniformLevelControl D m (s i)) (hx : ∀ i, θ * x i ∈ toFamily2 k s ^ c)
    (yx : insert 1 (range y) ⊆ range x) : (∀ a, ∀ g ∈ span k {θ ^ a} * toFamily2 k s * toFamily2 k x ^ a, AdaptedHeightBound D μ (m * (c * a + 1)) (fun _ => 1) g ∧ UniformLevelControl D (m * (c * a + 1)) g) ∧
      ∀ l c' j w, 2 * card σ * j + c' ≤ l → w = c * m * l + j → 0 < w → ∀ g ∈ span k {θ ^ l} * toFamily2 k x ^ c', AdaptedHeightBound D μ w (fun _ => 1) g ∧ UniformLevelControl D w g := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Submodule k K, ∀ w g, g ∈ U w ↔ AdaptedHeightBound D μ w (fun _ => 1) g ∧ AdaptedHeightBound D (fun _ => max w 1) w (fun _ => 1) g := by
    choose A hA using fun μ w => (control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 μ w fun _ => 1).1
    exact ⟨fun w => A μ w ⊓ A (fun _ => max w 1) w, fun w g => mem_inf.trans (and_congr (hA _ _ _) (hA _ _ _))⟩
  have kl : ∀ w > 0, ∀ g, g ∈ U w ↔ AdaptedHeightBound D μ w (fun _ => 1) g ∧ UniformLevelControl D w g := fun w h g => by rw [hU, max_eq_left (show 1 ≤ w from h), UniformLevelControl]
  have zero_add_shift_eq_mixed_add_zero : ∀ {A B : Submodule k K} {w w'}, A ≤ U w → B ≤ U w' → A * B ≤ U (w + w') := fun p q => mul_le.2 fun a ha b hb =>
    (hU _ _).2 ⟨mul35 control_assignment_properties_proof hHomog19 ((hU _ _).1 (p ha)).1 ((hU _ _).1 (q hb)).1,
      mul35 control_assignment_properties_proof hHomog19 (controlAssignment_mono_level control_assignment_properties_proof hHomog19 ((hU _ _).1 (p ha)).2 (Nat.le_add_right _ _)) (controlAssignment_mono_level control_assignment_properties_proof hHomog19 ((hU _ _).1 (q hb)).2 (Nat.le_add_left _ _))⟩
  have scale2 : ∀ {A : Submodule k K} {w}, A ≤ U w → ∀ e, A ^ e ≤ U (e * w) := fun p e => by
    induction e with
    | zero =>
      have : ∀ μ, AdaptedHeightBound D μ 0 (fun _ => 1) 1 := fun μ => (control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 μ 0 _).2.1 1 fun O _ => heightConductorBound_zero_iff.2 (map_one _).le
      rw [pow_zero, zero_mul]
      exact one_le.2 ((hU _ _).2 ⟨this _, this _⟩)
    | succ e ih => rw [pow_succ, Nat.succ_mul]; exact zero_add_shift_eq_mixed_add_zero ih p
  have s1 : toFamily2 k s ≤ U m := span_le.2 (range_subset_iff.2 fun i => (kl m m0 _).2 (hs i))
  have x0 : ∀ β ∈ range x, θ * β ∈ U (c * m) := forall_mem_range.2 fun i => scale2 s1 c (hx i)
  have x1 : span k {θ} * toFamily2 k x ≤ U (c * m) := by
    rw [toFamily2, span_mul_span]
    exact span_le.2 (by rintro _ ⟨_, rfl, β, b, rfl⟩; exact x0 β b)
  have t1 : span k {θ} ≤ U (c * m) := (span_singleton_le_iff_mem _ _).2 (mul_one θ ▸ x0 1 (yx (.inl rfl)))
  have hSpanAux : ∀ e, span k {θ ^ e} = span k {θ} ^ e := fun e => by rw [span_pow, singleton_pow]
  have t2 : span k {θ} ^ (2 * card σ) ≤ U (2 * card σ * (c * m) + 1) := by
    have : ∀ β ∈ insert 1 (range y), θ ^ (2 * card σ) * β ^ (2 * card σ) ∈ U (2 * card σ * (c * m)) := fun β b => by
      rw [← mul_pow]
      exact scale2 le_rfl _ (pow_mem_pow _ (x0 β (yx b)) _)
    rw [← hSpanAux, span_singleton_le_iff_mem, hU]
    exact ⟨up control_assignment_properties_proof hHomog19 controlStep fun β b => ((hU _ _).1 (this β b)).1, up control_assignment_properties_proof hHomog19 controlStep fun β b => controlAssignment_mono_level control_assignment_properties_proof hHomog19 ((hU _ _).1 (this β b)).2 (Nat.le_succ _)⟩
  refine ⟨fun a g h => (kl _ (Nat.mul_pos m0 (Nat.succ_pos _)) g).1 ?_, fun l c' j w hl e w0 g h => (kl w w0 g).1 ?_⟩
  · rw [hSpanAux, show span k {θ} ^ a * toFamily2 k s * toFamily2 k x ^ a = toFamily2 k s * (span k {θ} * toFamily2 k x) ^ a by ring] at h
    exact (show m + a * (c * m) = m * (c * a + 1) by ring) ▸ zero_add_shift_eq_mixed_add_zero s1 (scale2 x1 a) h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [hSpanAux, show span k {θ} ^ (2 * card σ * j + c' + r) * toFamily2 k x ^ c' = span k {θ} ^ r * (span k {θ} ^ (2 * card σ)) ^ j * (span k {θ} * toFamily2 k x) ^ c' by ring] at h
    exact (show r * (c * m) + j * (2 * card σ * (c * m) + 1) + c' * (c * m) = w by rw [e]; ring) ▸ zero_add_shift_eq_mixed_add_zero (zero_add_shift_eq_mixed_add_zero (scale2 t1 r) (scale2 t2 j)) (scale2 x1 c') h
theorem form_homogeneous_quotient (h : HasAdaptedMultipliers D μ) : ∃ m > 0, ∃ (n : ℕ) (s : Fin n → K), s ≠ 0 ∧ (∀ i, AdaptedHeightBound D μ m (fun _ => 1) (s i) ∧ UniformLevelControl D m (s i)) ∧ RatiosGenerate k (range s) := by
  obtain ⟨S, hS⟩ := hHomog19.fg
  obtain ⟨n, x, -, hx⟩ := (S.finite_toSet.insert 1).fin_param
  obtain ⟨m, m0, g, hStepAux5, h⟩ := h n x
  obtain ⟨o, ho⟩ : 1 ∈ range x := hx.ge (.inl rfl)
  refine ⟨m, m0, n, fun i => g * x i, fun e => hStepAux5 (by simpa [ho] using congrFun e o), fun i => h _ (.inr ⟨i, rfl⟩), top_unique (hS.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a p => ?_))⟩
  obtain ⟨i, rfl⟩ : a ∈ range x := hx.ge (.inr p)
  exact ⟨_, ⟨i, rfl⟩, _, ⟨o, rfl⟩, by simp only [ho, mul_one, mul_div_cancel_left₀ _ hStepAux5]⟩
theorem exists_fg_submodule_of_control (fin : TaggedSpanBound) {n : ℕ} {x : Fin n → K} (hx : ∀ O, IsDiscreteValuationRingOver k O → (∀ i, x i ∈ O) → μ O = 1) (m : ℕ) : ∃ V : Submodule k K, V.FG ∧ ∀ g, g ∈ V ↔ AdaptedHeightBound D μ m (fun _ => 1) g := by
  obtain ⟨V, hV⟩ := (control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 μ m fun _ => 1).1
  obtain ⟨δ, d0, c, n, ν, h⟩ := fin k K hHomog19.fg σ y D hHomog19 _ x
  exact ⟨V, ((((fg_span ((finite_range y).insert 1)).pow (c * (m + m + 1))).mul (span_range_fg ν)).map (LinearMap.mulLeft k (δ ^ (m + m + 1))⁻¹)).of_le fun g p =>
    ⟨_, h m m g (by simpa only [one_mul] using ((control_assignment_properties_proof k K hHomog19.fg σ y D hHomog19 μ m _).2.2 g ((hV g).1 p)).2.2 _ x hx), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩, hV⟩
omit hHomog19
variable {Ω R κ τ I : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] {ν : MultiplicityFunction Ω R} {t : τ → Ω} {z : κ → R}
  [Algebra Ω K] [Fintype I] [DecidableEq I] {ι : I → R →ₐ[Ω] K} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω}
theorem weightBound_of_mem_span {S : Set K} (h : ∀ f ∈ S, IsControlledGrowthFunction k ν t z ι m c b f) (p : g ∈ span k S) : IsControlledGrowthFunction k ν t z ι m c b g := fun D a => by
  obtain ⟨U, hU⟩ := (control_assignment_properties_proof k K a.fg _ _ D a (ν I K ι) m fun O => ht (algebraMap Ω K ∘ b) O ^ c).1
  exact (hU g).1 (span_le.2 (fun f q => (hU f).2 (h f q D a)) p)
omit control_assignment_properties_proof [CharZero k] in
theorem mono34 (h : IsControlledGrowthFunction k ν t z ι m c b g) (p : c ≤ c') (q : range b ⊆ range b') : IsControlledGrowthFunction k ν t z ι m c' b' g := fun D a O o π u =>
  (h D a O o π u).mono ((pow_le_pow_left' (ht_mono_of_range_subset (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (one_le_height7 _ _) p))
end UniformBounds2.TranscendenceDescentArguments
