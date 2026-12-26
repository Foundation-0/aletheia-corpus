/- Reading edition
Establishes stability under rational translations and rescaling, then constructs a
semilinear Galois action on lattice sections at nonzero even square levels.
-/

import P.Periods.G.GaloisConjugatesOfThetaSections

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

variable {g k q r : ℕ} {F : V (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ : Γ}

namespace ArithmeticThetaSystem

variable (X σ q) in
def conjugateSectionSpace : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ∃ F', IsWeakLatticeSection X.Ω X.lattice q F' ∧ ConjugateOnRationalClasses σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, IsLatticeSection.to_weak (latticeSectionSpace _ _ _).zero_mem, fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem rational_translate_mem (h : F ∈ X.conjugateSectionSpace q σ) (t : RatCharSpace (Fin g)) : translateWitt q (withTensor t) F ∈ X.conjugateSectionSpace q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_nsmul_mem t
  obtain ⟨t', m⟩ := exists_labelSymmetry (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, weak_translate h t', conjugate_translate_of_weak N₀ e c n₀ ht m⟩

theorem rescale_mem {s : ℕ} (h : F ∈ X.conjugateSectionSpace (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.conjugateSectionSpace (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.scale_transfer_props r s₀ (by push_cast; field_simp), c.scale_transfer_props r s₀⟩

theorem coordTheta_mem (σ : Γ) (r : ℕ) (t : RatCharSpace (Fin g)) : scaledTranslatedTheta X.Ω r t ∈ X.conjugateSectionSpace (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := rescale_mem ⟨F', h'.to_weak, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ := exists_coord_expansion (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ holomorphic_of_scaled_argument h.1 _, fun l hl => by rw [e, translate_scaled_argument, ← withTensor_nsmul2, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : scaledTranslatedTheta X.Ω (2 * s) (hpq2 b) ∈ X.conjugateSectionSpace ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0), Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (rational_translate_mem m _)
  have m₂ := rational_translate_mem m₁ (((2 * s : ℕ) : ℚ)⁻¹ • (t - hpq2 b))
  rw [translate_scaled_theta, Submodule.smul_mem_iff _ (PiIExponential.ex_ne_zero _), nsmul_inv_smul s₁, sub_add_cancel] at m₂
  convert rescale_mem m₂ s₁ r using 2 with x
  rw [scaledTranslatedTheta, scaledTranslatedTheta, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem exists_conjugate_section (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : IsLatticeSection X.Ω X.lattice (r ^ 2) F) :
    ∃ F', IsLatticeSection X.Ω X.lattice (r ^ 2) F' ∧ ConjugateOnRationalClasses σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := exists_coord_expansion r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.conjugateSectionSpace (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (coordTheta_mem σ r _)
  exact ⟨F', section_of_conjugate h h' c, c⟩

variable (X) in
theorem exists_galois_action (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (latticeSectionSpace X.Ω X.lattice (r ^ 2)),
      (∀ σ F, ConjugateOnRationalClasses σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : latticeSectionSpace X.Ω X.lattice (r ^ 2)) : ∃ F' : latticeSectionSpace X.Ω X.lattice (r ^ 2),
      ConjugateOnRationalClasses σ.1 (X.action σ) F.1 F'.1 := (exists_conjugate_section σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : latticeSectionSpace X.Ω X.lattice (r ^ 2)) (c : ConjugateOnRationalClasses σ.1 (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (conjugate_unique_of_section (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (conjugate_one F.2)⟩, fun τ σ => AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (conjugate_comp2 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem exists_eigenvalue_of_fixing_torsion (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, IsScaledDualVector X.lattice r t →
      ConjugateOnRationalClasses σ.1 (X.action σ) (scaledTranslatedTheta X.Ω r t) (d • scaledTranslatedTheta X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := exists_conjugate_section σ r₀ hr
    (scaled_theta_is_lattice_section (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [hyPolar]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := conjugate_translate_of_section (t' := a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      nsmul_inv_smul (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := eq_smul_theta_of_translation_law X.siegelProof r₀ h.1 fun a ha => by
    have c' := move a (nsmul_mem_of_dvd2 (m := k * r) (by rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := mem_intLattice_iff.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [hl, ofIntPair2, dotProduct]
    rw [translate_theta_of_integral_multiple X.siegelProof ha, show hyPolar 0 (r • a) = 0 by simp [hyPolar], mul_zero, add_zero, e, PiIExponential.ex_intCast] at c'
    rw [e, PiIExponential.ex_intCast]
    exact conjugate_unique_of_weak (weak_translate h.to_weak a) (h.to_weak.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => scaled_theta_translate_ne_zero X.siegelProof r₀ 0 (eq_zero_of_vanish_on_rational_points X.siegelProof
    (scaled_theta_is_lattice_section (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [hyPolar]⟩).1 fun a => ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := exists_labelSymmetry (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ intLattice _ := mem_intLattice_of_ratSymp_int fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [ratSymp_antisymm2, ratSymp_nsmul_left, Int.cast_neg, ← hz, ratSymp_nsmul_right, Nat.cast_mul, mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, nsmul_inv_smul r₀, mul_smul]
      exact X.exponent _ mem)
    have e : translateWitt (r ^ 2 : ℕ) (withTensor ((r : ℚ)⁻¹ • t)) (scaledTranslatedTheta X.Ω r 0) = scaledTranslatedTheta X.Ω r t := by
      rw [translate_scaled_theta, nsmul_inv_smul r₀, add_zero, show hyPolar 0 t = 0 by simp [hyPolar], Rat.cast_zero, PiIExponential.ex_zero,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [translateWitt, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end ArithmeticThetaSystem

end PeriodLatticeRealization
