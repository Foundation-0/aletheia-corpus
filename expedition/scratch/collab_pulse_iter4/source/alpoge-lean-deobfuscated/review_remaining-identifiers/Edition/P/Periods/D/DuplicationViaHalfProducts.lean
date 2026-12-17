/- Reading edition
Defines the product F(x/2)·G(x/2)³ and shows that translated thetas lie in the span of
such products. Concludes that periodic holomorphic functions at doubled arguments are
homogeneous polynomials of degree 4^j in the generators.
-/

import P.Periods.P.ProjectiveCoordinatesAndTorsionIndices
import P.Periods.T.ThetaSpanningProof
import P.Periods.P.PeriodRescalingAndTorsionValues

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : ThetaCoverData g q C ⊥} {ψ : Fin m → V (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def halfCubeProduct (F G : V (Fin g) → ℂ) (x : V (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem translate_halfCubeProduct (F G : V (Fin g) → ℂ) (w : V (Fin g)) :
    translateWitt 1 ((2 : ℝ) • w) (halfCubeProduct F G) = halfCubeProduct (translateWitt 1 w F) (translateWitt 1 w G) := by
  funext x
  have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w) x) = ex ((1 : ℝ) * sym w ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [ex, ex, ← Complex.exp_nat_mul, sym_smul_left, sym_smul_right]
    congr 1
    push_cast
    ring
  simp only [translateWitt, halfCubeProduct, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem halfCubeProduct_smul (a b : ℂ) (F G : V (Fin g) → ℂ) :
    halfCubeProduct (a • F) (b • G) = (a * b ^ 3) • halfCubeProduct F G := by
  funext x
  simp only [halfCubeProduct, Pi.smul_apply, smul_eq_mul]
  ring

private theorem holomorphic_half_scaling {F : V (Fin g) → ℂ} (hF : IsHolomorphicAtIdentity Ω 1 F) :
    IsHolomorphicAtIdentity Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, complexify_smul, periodMap_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem mul29 {k k' : ℝ} {F G : V (Fin g) → ℂ} (hF : IsHolomorphicAtIdentity Ω k F) (hG : IsHolomorphicAtIdentity Ω k' G) :
    IsHolomorphicAtIdentity Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, ex_add]
  ring

private theorem halfCubeProduct_holomorphic_ne_zero (h : CellAssignment Ω) (p u : V (Fin g)) : IsHolomorphicAtIdentity Ω 1 (halfCubeProduct (translateWitt 1 p (thetaChar Ω)) (translateWitt 1 u (thetaChar Ω))) ∧
    halfCubeProduct (translateWitt 1 p (thetaChar Ω)) (translateWitt 1 u (thetaChar Ω)) ≠ 0 := by
  have holomorphic (t) := holomorphic_half_scaling (h.holomorphic.translateWitt h t)
  have ne (t) : (fun x => translateWitt 1 t (thetaChar Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 := fun z => h.thetaChar_ne_zero (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, translateWitt, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (ex_ne_zero _))
  have h₂ := mul29 (holomorphic u) (holomorphic u)
  have h₃ := mul29 h₂ (holomorphic u)
  have e : halfCubeProduct (translateWitt 1 p (thetaChar Ω)) (translateWitt 1 u (thetaChar Ω)) = _ * (_ * _ * _) := funext fun x =>
    congrArg (translateWitt 1 p (thetaChar Ω) ((2 : ℝ)⁻¹ • x) * ·) (pow_three' (translateWitt 1 u (thetaChar Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num] using mul29 (holomorphic p) h₃,
    (holomorphic p).mul_ne_zero2 h h₃ (ne p) (h₂.mul_ne_zero2 h (holomorphic u) ((holomorphic u).mul_ne_zero2 h (holomorphic u) (ne u) (ne u)) (ne u))⟩

private theorem translate_lattice_theta_eq_smul (h : CellAssignment Ω) (l) (p : V (Fin g)) : translateWitt 1 (localShiftPoint l) (translateWitt 1 p (thetaChar Ω)) =
    (ex (2 * sym p (localShiftPoint l)) * ex (l.1 ⬝ᵥ l.2 : ℤ)) • translateWitt 1 p (thetaChar Ω) := by
  have e := translate_translate2 1 p (localShiftPoint l) (thetaChar Ω)
  rw [h.translate_lattice_thetaChar, translate_smul, ← ex_intCast] at e
  rw [mul_smul, e, translate_translate2, add_comm p, smul_smul, ← ex_add, sym_antisymm (localShiftPoint l)]
  congr 2
  push_cast
  ring

private theorem theta_mem_span_halfCubeProducts (h : CellAssignment Ω) (t : V (Fin g)) : translateWitt 1 t (thetaChar Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    halfCubeProduct (translateWitt 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • localShiftPoint l) (thetaChar Ω)) (translateWitt 1 ((4 : ℝ)⁻¹ • localShiftPoint l) (thetaChar Ω))) := by
  obtain ⟨holomorphic, ne⟩ := halfCubeProduct_holomorphic_ne_zero h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using projection_eq_smul_translate_theta (m := 2) h even_two holomorphic fun l => by
    rw [Nat.cast_ofNat, translate_halfCubeProduct, translate_lattice_theta_eq_smul h, translate_lattice_theta_eq_smul h, halfCubeProduct_smul, pow_three', sym_smul_left,
      sym_smul_left]
    simp only [← ex_add]
    rw [ex_eq_of_sub_even (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), ex_zero, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_projections_eq_card_smul (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (translateWitt 1 (t - point2 b)) (hc b)
  rw [translate_smul, translate_translate2, sub_add_cancel, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (ex_ne_zero _)), P, translate_finset_sum] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - point2 b + localShiftPoint (up d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t + (4 : ℝ)⁻¹ • localShiftPoint ((2 : ℤ) • up d + (-1 : ℤ) • up b)) := by
    rw [latticePoint_add, latticePoint_zsmul, latticePoint_zsmul, torsionPoint_eq_inv_smul]
    push_cast
    module
  rw [S, translate_smul, translate_smul, translate_translate2, w, translate_halfCubeProduct, translate_translate2, translate_translate2, halfCubeProduct_smul]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • up d + (-1 : ℤ) • up b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem aeval_apply2 (Q : MvPolynomial (Fin m) ℂ) (x : V (Fin g)) : aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem ThetaCoverData.IsAdapted5.translate_mem_homogeneous_image (s : X.IsAdapted5 ψ) (j : ℕ) {t : V (Fin g)}
    (ht : IsDualLatticeVector X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) : (fun x => translateWitt 1 t (thetaChar X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.exists_theta_translate_coefficients ht
    have : (fun x => translateWitt 1 t (thetaChar X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i, isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_ (theta_mem_span_halfCubeProducts X.siegelProof t)
    rintro _ ⟨l, rfl⟩
    have dual : IsDualLatticeVector X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • localShiftPoint l) := fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [sym_smul_left, sym_smul_left, sym_smul_left, sym_latticePoint]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • localShiftPoint l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [halfCubeProduct, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem ThetaCoverData.IsAdapted5.exists_homogeneous_poly_of_periodic (s : X.IsAdapted5 ψ) (j : ℕ) {F : V (Fin g) → ℂ} (holomorphic : IsHolomorphicAtIdentity X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → translateWitt 1 ((16 * 2 ^ j) • l) F = F) : ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : V (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, hYCard, -, hY⟩ := X.exists_scaled_cover (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := lattice_theta_spanning _ _ _ _ Y F ⟨hYCard ▸ holomorphic, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ := (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold ThetaCoverData.val_translate
      split_ifs with d
      · rw [hYCard]
        refine s.translate_mem_homogeneous_image j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, sym_smul_left, sym_smul_right]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← aeval_apply2]; exact (congrFun e x).symm⟩

theorem ThetaCoverData.IsAdapted5.exists_doubling_polynomials (s : X.IsAdapted5 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.exists_homogeneous_poly_of_periodic 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end PeriodLatticeRealization
