/- Reading edition
Establishes periodicity and torsion uniqueness for lattice theta functions and constructs
lattice theta functions realizing Galois transforms of translated theta values on torsion
points.
-/

import P.Periods.T.ThetaCoversAndHeightBoundedValues
import P.Periods.T.ThetaSectionGridNonvanishing

namespace PeriodLatticeRealization

open Transcendence.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : ThetaCoverData g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem sym_nsmul_left (n : ℕ) (a b : V (Fin g)) : sym (n • a) b = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, PiIExponential.sym_smul_left]

theorem sym_nsmul_right (n : ℕ) (a b : V (Fin g)) : sym a (n • b) = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, PiIExponential.sym_smul_right]

theorem nsmul_inv_cast_smul {n : ℕ} (h : n ≠ 0) (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace ThetaCoverData

theorem sym_integral_of_map_eq_zero {a b : V (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) : ∃ z : ℤ, sym a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, PiIExponential.sym_latticePoint l l'⟩

theorem map_nsmul_eq_zero_of_dvd {m n : ℕ} {a : V (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) : X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem map_nsmul_eq_zero_iff_of_action {a a' : V (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem exists_action_map_preimage (σ : Γ) (a' : V (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by simp [e, ← Module.End.mul_apply, ← map_mul]

theorem IsThetaForm2.smul (h : X.IsThetaForm2 F) (c : ℂ) : X.IsThetaForm2 (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [PiIExponential.translate_smul, h.2 l hl]⟩

theorem IsThetaForm2.translateWitt (h : X.IsThetaForm2 F) {b : V (Fin g)} (hb : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym b l = z) :
    X.IsThetaForm2 (translateWitt 1 b F) := by
  refine ⟨h.1.translateWitt X.siegelProof b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [translate_translate2, translate_translate2, add_comm, PiIExponential.sym_antisymm _ b, sym_nsmul_right, Nat.cast_ofNat, hz, PiIExponential.ex_eq_of_sub_even z]
  push_cast
  ring

theorem IsThetaForm2.add_sixteen_nsmul_eq_of_integral (h : X.IsThetaForm2 F) {l y : V (Fin g)} (hl : X.map l = 0) {z : ℤ} (hz : 8 * sym l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [Transcendence.K.translateWitt, sym_nsmul_left, PiIExponential.ex_eq_of_sub_even (t := 0) z (by norm_cast; push_cast; linarith), PiIExponential.ex_zero, one_mul] at e

theorem is_lattice_theta_char : X.IsThetaForm2 (thetaChar X.Ω) := by
  refine ⟨X.siegelProof.holomorphic, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← PiIExponential.latticePoint_zsmul, X.siegelProof.translate_lattice_thetaChar, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem IsThetaForm2.isSection2 (h : X.IsThetaForm2 F) : IsWeightedAutomorphic (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem is_lattice_theta_translate_value (b) : X.IsThetaForm2 (X.val_translate b) := by
  unfold val_translate
  split_ifs with h
  · exact is_lattice_theta_char.translateWitt fun l hl => PiIExponential.sym_smul_left _ l 16 ▸ h l hl
  · simpa using (is_lattice_theta_char (X := X)).smul 0

theorem section_eq_zero_of_torsion_vanishing {r : ℕ} (h : IsWeightedAutomorphic (16 * k) X.Ω r F) (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.exists_torsion_representation X.siegelProof (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (map_nsmul_eq_zero_of_dvd ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, scaledShiftPoint, nsmul_inv_cast_smul h₀, X.exponent]

theorem exists_preimage_galois_value (σ : Γ) (M₀ : M ≠ 0) {x' : V (Fin g)} (h : X.map (M • x') = 0) : ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.IntertwinesGalois σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.exists_action_map_preimage σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by rw [← map_nsmul_eq_zero_iff_of_action ha, e, mul_smul, nsmul_inv_cast_smul h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, nsmul_inv_cast_smul h₀]

theorem IntertwinesGalois.eval_eq_of_fixed_torsion (h : X.IntertwinesGalois σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) : F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, nsmul_inv_cast_smul h₀, hx]
  simpa only [nsmul_inv_cast_smul h₀] using (h _ _ _ (by omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem IntertwinesGalois.trans (h : X.IntertwinesGalois σ F F') (h' : X.IntertwinesGalois τ F' F'') : X.IntertwinesGalois (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((map_nsmul_eq_zero_iff_of_action ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem transport_duality_and_theta_translate (hF : X.IsThetaForm2 F) {n : ℕ} (n₀ : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] V (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧ σ.1 (thetaChar X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)))
    {β β' : V (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n → X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (Transcendence.K.translateWitt 1 (32 • β) (thetaChar X.Ω) ((16 * m) • a)) = d * Transcendence.K.translateWitt 1 (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have hIntegral (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.exists_action_map_preimage σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← map_nsmul_eq_zero_iff_of_action hy, nsmul_inv_cast_smul n₀, hl]
    obtain ⟨ν, hPowNeZero4, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [sym_nsmul_left, PiIExponential.ex_eq_of_sub_even (t := 0) z (by norm_cast; push_cast; linarith), PiIExponential.ex_zero, map_one] at h₁
    obtain ⟨z₁, h₂⟩ := exists_int_of_ex_two_mul (r := 8 * sym (U (2 • 32 • β)) (U (n • y))) (by rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := sym_integral_of_map_eq_zero ((map_nsmul_eq_zero_iff_of_action e n).2 hβ) hPowNeZero4
    obtain ⟨z₃, h₄⟩ := sym_integral_of_map_eq_zero μ₀ hl
    obtain ⟨hDecomp, h₅⟩ := sym_integral_of_map_eq_zero μ₀ hPowNeZero4
    simp only [map_nsmul, hμ, hν, smul_add, nsmul_inv_cast_smul n₀, PiIExponential.sym_add_left, PiIExponential.sym_add_right, sym_nsmul_left,
      sym_nsmul_right, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * hDecomp), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨hIntegral, fun m a a' hm ha e' => ?_⟩
  have a₀ := map_nsmul_eq_zero_of_dvd ha hm
  obtain ⟨ν, hPowNeZero4, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := hIntegral μ μ₀
  obtain ⟨w, hw⟩ := sym_integral_of_map_eq_zero hPowNeZero4 ((map_nsmul_eq_zero_iff_of_action e' _).2 ha)
  have h₁ : Transcendence.K.translateWitt 1 (32 • β') F = Transcendence.K.translateWitt 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [translate_translate2, PiIExponential.sym_antisymm, sym_nsmul_right, sym_nsmul_right, PiIExponential.ex_eq_of_sub_even (t := 0) (-z) (by norm_cast; push_cast; linarith),
      PiIExponential.ex_zero, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.translateWitt hIntegral).add_sixteen_nsmul_eq_of_integral (l := m • ν) (z := 128 * w) (by rw [map_nsmul, hPowNeZero4, smul_zero])
    (by rw [sym_nsmul_right] at hw ⊢; rw [sym_nsmul_left]; push_cast at hw ⊢; linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [Transcendence.K.translateWitt, map_mul, mul_smul 16 m, sym_nsmul_right 16, Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem exists_galois_theta_translate (σ : Γ) (b) : ∃ F', X.IsThetaForm2 F' ∧ X.IntertwinesGalois σ (X.val_translate b) F' := by
  unfold val_translate
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (is_lattice_theta_char (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [IsDualLatticeVector, PiIExponential.sym_smul_left] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero X.siegelProof even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : LayeredIndex (Fin g) N) (N₀ : N ≠ 0) : X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • point2 b) = 0 := by
    rw [mul_smul, nsmul_inv_cast_smul (by omega), mul_smul, PiIExponential.torsionPoint_eq_inv_smul, nsmul_inv_cast_smul N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (point2 c) l = z := by
    simpa only [PiIExponential.sym_smul_left] using sixteen_smul_half_point_mem_dual (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • point2 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • point2 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) ∧ ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' → σ.1 (Transcendence.K.translateWitt 1 (point2 b) (thetaChar X.Ω) ((16 * m) • a)) =
        σ.1 (trivialAbelianVariety 2 X.Ω 0 c) / Transcendence.K.translateWitt 1 (32 • γ) F 0 * Transcendence.K.translateWitt 1 (32 • β) F ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := transport_duality_and_theta_translate ⟨h₁, h₂⟩ n₀ hU (map_nsmul_eq_zero_of_dvd (order b (by omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [nsmul_inv_cast_smul (by omega)])
    have v := (transport_duality_and_theta_translate ⟨h₁, h₂⟩ n₀ hU (map_nsmul_eq_zero_of_dvd (order c two_ne_zero) ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [nsmul_inv_cast_smul (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [nsmul_inv_cast_smul (by omega)] at u v
    rw [smul_zero, ← theta_const_eq_translate X.siegelProof] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (IsThetaForm2.translateWitt ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ => (key m m₀).2 a a'⟩

end ThetaCoverData

end PeriodLatticeRealization
