/- Reading edition
Introduces sections periodic up to a finite-index sublattice, and proves Galois
conjugation of such sections respects sums, scalars, products, translations and
composition, with conjugates unique and again lattice sections.
-/

import P.Periods.T.ThetaSectionExpansionAndVanishing

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (RatCharSpace (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ τ : Γ} {a a' t t' : RatCharSpace (Fin g)}

def IsWeakLatticeSection (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (RatCharSpace (Fin g))) (q : ℕ) (F : V (Fin g) → ℂ) : Prop :=
  IsHolomorphicAtIdentity Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L, translateWitt q (withTensor (N • l)) F = F

theorem IsLatticeSection.to_weak (h : IsLatticeSection Ω L q F) : IsWeakLatticeSection Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem IsWeakLatticeSection.smul (h : IsWeakLatticeSection Ω L q F) (c : ℂ) : IsWeakLatticeSection Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [translateWitt, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem IsWeakLatticeSection.add (h : IsWeakLatticeSection Ω L q F) (h' : IsWeakLatticeSection Ω L q G) : IsWeakLatticeSection Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [translateWitt, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem IsWeakLatticeSection.scale_transfer_props (h : IsWeakLatticeSection Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : IsWeakLatticeSection Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ holomorphic_of_scaled_argument h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, translate_scaled_argument, mul_smul, withTensor_nsmul2, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← withTensor_nsmul2, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (RatCharSpace (Fin g) ⧸ L)}

theorem ConjugateOnRationalClasses.both (c : ConjugateOnRationalClasses s u F F') (c' : ConjugateOnRationalClasses s u G G') (a : RatCharSpace (Fin g)) :
    ∃ n ≠ 0, ∀ a', HasLabelSymmetry u n a a' → s (F (withTensor a)) = F' (withTensor a') ∧ s (G (withTensor a)) = G' (withTensor a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h => ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem ConjugateOnRationalClasses.add (c : ConjugateOnRationalClasses s u F F') (c' : ConjugateOnRationalClasses s u G G') :
    ConjugateOnRationalClasses s u (F + G) (F' + G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem ConjugateOnRationalClasses.smul (c : ConjugateOnRationalClasses s u F F') (z : ℂ) : ConjugateOnRationalClasses s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem ConjugateOnRationalClasses.scale_transfer_props (h : ConjugateOnRationalClasses s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    ConjugateOnRationalClasses s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [withTensor_nsmul2, withTensor_smul, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.inv_smul_of_mul.nsmul5 c)

end

namespace ArithmeticThetaSystem

theorem conjugate_mul (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses σ.1 (X.action σ) G G') :
    ConjugateOnRationalClasses σ.1 (X.action σ) (F * G) (F' * G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem translate_shift_period (hN : ∀ l ∈ X.lattice, translateWitt q (withTensor (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) : translateWitt q (withTensor (t + (2 * n * N) • l)) F = translateWitt q (withTensor t) F ∧
      ex ((q : ℝ) * sym (withTensor t) (withTensor ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := exists_int_symp ht hl
  have e : sym (withTensor t) (withTensor ((2 * n * N) • l)) = 2 * N * z := by
    rw [ratSymp_nsmul_left] at hz
    rw [sym_withTensor_eq_ratSymp, ratSymp_nsmul_right]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (PiIExponential.ex_eq_of_sub_even (q * N * z) (by rw [e]; push_cast; ring)).trans PiIExponential.ex_zero⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), translate_translate2, smul_smul, mul_comm N, PiIExponential.sym_antisymm, e]
  rw [PiIExponential.ex_eq_of_sub_even (t := 0) (-(q * N * z)) (by push_cast; ring), PiIExponential.ex_zero, one_smul, withTensor_add2]

theorem weak_translate (h : IsWeakLatticeSection X.Ω X.lattice q F) (t : RatCharSpace (Fin g)) :
    IsWeakLatticeSection X.Ω X.lattice q (translateWitt q (withTensor t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_nsmul_mem t
  refine ⟨h.1.translateWitt X.siegelProof _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [translate_translate2, (translate_shift_period e ht hl).2, one_smul, add_comm, ← withTensor_add2, (translate_shift_period e ht hl).1]

theorem conj_eval_of_weak_period (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, translateWitt q (withTensor (N • l)) F' = F')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : HasLabelSymmetry (X.action σ) (2 * n * N) a a') : σ.1 (F (withTensor a)) = F' (withTensor a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_labelSymmetry (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.exists_eq_add_nsmul (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [translateWitt, sym, PiIExponential.ex_zero] using congrFun (translate_shift_period hN (h.smul_mem_of_mem_integral_lattice n₁ ha) hl).1 0

theorem conj_eval_of_section (h' : IsLatticeSection X.Ω X.lattice q F') (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : HasLabelSymmetry (X.action σ) (2 * n) a a') : σ.1 (F (withTensor a)) = F' (withTensor a') :=
  conj_eval_of_weak_period one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem conjugate_translate_of_weak (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, translateWitt q (withTensor (N • l)) F' = F')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : HasLabelSymmetry (X.action σ) (2 * n * N) t t') : ConjugateOnRationalClasses σ.1 (X.action σ) (translateWitt q (withTensor t) F) (translateWitt q (withTensor t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.exists_nsmul_mem a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_labelSymmetry (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.exists_eq_add_nsmul (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := nsmul_mem_of_dvd2 ha (dvd_mul_left m n)
  have ht' := nsmul_mem_of_dvd2 ht (dvd_mul_right n m)
  have p := galois_exp_symp (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).nsmul5 q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (translate_shift_period hN (h.smul_mem_of_mem_integral_lattice n₁ ht) hl).1, ← e, translateWitt, translateWitt, map_mul, ← withTensor_add2, ← withTensor_add2,
    conj_eval_of_weak_period N₀ hN c (mul_ne_zero n₀ m₀) (by rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [sym_withTensor_eq_ratSymp, ratSymp_nsmul_left, -nsmul_eq_mul] using Or.inl p

theorem conjugate_translate_of_section (h' : IsLatticeSection X.Ω X.lattice q F') (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : HasLabelSymmetry (X.action σ) (2 * n) t t') :
    ConjugateOnRationalClasses σ.1 (X.action σ) (translateWitt q (withTensor t) F) (translateWitt q (withTensor t') F') :=
  conjugate_translate_of_weak one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem conjugate_unique_of_weak (h' : IsWeakLatticeSection X.Ω X.lattice q F') (h'' : IsWeakLatticeSection X.Ω X.lattice q F'')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses σ.1 (X.action σ) F F'') : F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine eq_zero_of_vanish_on_rational_points X.siegelProof (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.exists_nsmul_mem a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := exists_labelSymmetry_preimage (X := X) σ n₁ a'
  simp [← conj_eval_of_weak_period N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← conj_eval_of_weak_period M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem conjugate_unique_of_section (h' : IsLatticeSection X.Ω X.lattice q F') (h'' : IsLatticeSection X.Ω X.lattice q F'')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses σ.1 (X.action σ) F F'') : F' = F'' :=
  conjugate_unique_of_weak h'.to_weak h''.to_weak c c'

theorem section_of_conjugate (h : IsLatticeSection X.Ω X.lattice q F) (h' : IsWeakLatticeSection X.Ω X.lattice q F')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') : IsLatticeSection X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := exists_labelSymmetry_preimage (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := conjugate_translate_of_weak N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact conjugate_unique_of_weak (weak_translate h' l') h' c' c

theorem conjugate_one (h : IsLatticeSection X.Ω X.lattice q F) : ConjugateOnRationalClasses (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.exists_nsmul_mem a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := HasLabelSymmetry.exists_eq_add_nsmul (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [translateWitt, sym, PiIExponential.ex_zero] using congrFun (translate_shift_period (N := 1) (by simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem conjugate_comp2 (h' : IsLatticeSection X.Ω X.lattice q F') (h'' : IsLatticeSection X.Ω X.lattice q F'')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (c' : ConjugateOnRationalClasses τ.1 (X.action τ) F' F'') :
    ConjugateOnRationalClasses (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.exists_nsmul_mem a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := exists_labelSymmetry (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← conj_eval_of_section h'' c' n₀ (h.smul_mem_of_mem_integral_lattice n₁ ha) (e.of_mul2 h), ← conj_eval_of_section h' c n₀ ha h]
  rfl

end ArithmeticThetaSystem

end PeriodLatticeRealization
