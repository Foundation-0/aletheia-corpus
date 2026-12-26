/- Reading edition
Refines a uniformization cover so its kernel lies in the ninefold lattice, then shows
inertia-fixed Galois actions fix prime-to-p torsion and nearly preserve level nine theta
values p-adically.
-/

import P.Periods.T.ThetaCertificatesAndGaloisDescent
import P.Periods.P.ParityClassThetaReduction
import P.Periods.G.GaloisTransportOfLatticeThetaValues
import P.Periods.T.ThetaSectionValuesAtRationalPointsPart2
import P.Periods.B.BalancedThetaAndPrimeToPTorsion

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem UniformizationData.IsUniformizedBy.exists_level_nine_cover {F : UniformizationData A e g} {X : ThetaCoverData g k _ _} (cover : F.IsUniformizedBy X) :
    ∃ Y : ThetaCoverData g (k * 9) _ _, F.IsUniformizedBy Y ∧ ∀ a, Y.map a = 0 → ∃ l, a = (9 : ℝ) • localShiftPoint l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (V (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← nsmul_inv_cast_smul (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.siegelProof, mul_ne_zero X.ne_zero (by decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h => X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h => ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o => ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1, fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • localShiftPoint l = _
    rw [smul_comm, mul_smul, nsmul_inv_cast_smul (by decide)]
  · obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    change N.mulVec (remaining_condition X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec (remaining_condition X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

open Torsion5 Jacobian2 diagonalEqualizer in
theorem IsThreeDominant.norm_theta_diff_lt {M : AbelianVarietyArithmetic.ComplexSubfield} {ε C Γ} [AddCommGroup C] {X : ThetaCoverData g (k * 9) C Γ} {Y : Ab M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p} {a₀} (h : IsThreeDominant ι Y.θ a₀) (t : p ≠ 3) (hPos22 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • localShiftPoint l) {σ : Γ} {γ : RingAut AlgNumbers} (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : ActsByResiduePower ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ} (n₀ : n ≠ 0) {a a' : RatCharSpace (Fin g)}
    (ha : X.map (n ^ 2 • withTensor a) = 0) (move : X.action σ (X.map (withTensor a)) = X.map (withTensor a')) (b : LayeredIndex (Fin g) 9) :
    ‖ι (levelThetaCoord 9 ε Y.θ ((16 * n) • a) b - 1 * levelThetaCoord 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (exists_nonzero_half_translate Y.hFinMod 0).elim fun _ => left_ne_zero_of_mul
  have one := K.norm_embed_exp_eq_one (ε := ι) (K.satisfiesRiemannRelations_of_model Y.hFinMod)
  have hWithTensorNsmul (m : ℕ) (x : RatCharSpace (Fin g)) : withTensor (m • x) = m • withTensor x := map_nsmul (AddMonoidHom.mk' withTensor withTensor_add) m x
  have k₀ : 0 < 16 * k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) := mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : LayeredIndex (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : point2 b' = point2 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [point2, b'] <;> push_cast <;> field_simp
  have tb : X.val_translate b' = translateWitt 1 (withTensor (hpq2 b)) (thetaChar X.Ω) := by
    rw [show withTensor (hpq2 b) = point2 b by ext <;> simp [point2, withTensor, hpq2], ← hb]
    refine if_pos fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((PiIExponential.up b).1 ⬝ᵥ l.2 - (PiIExponential.up b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, PiIExponential.torsionPoint_eq_inv_smul, PiIExponential.sym_smul_left, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, PiIExponential.sym_latticePoint]
    push_cast
    ring
  obtain ⟨κ, exceptionRateNNReal⟩ : ∃ κ, ∀ x, κ * thetaChar X.Ω (withTensor x) = e (Y.θ x / Y.θ a₀) := ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← hPos22, Y.hFinMod.exceptionRateNNReal, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (hyPolar (hpq2 b) x) * (Y.θ (x + hpq2 b) / Y.θ a₀)
  have v₁ (x) : κ * X.val_translate b' (withTensor x) = e (v x) := by
    rw [tb, translateWitt, mul_left_comm, ← withTensor_add, exceptionRateNNReal, sym_withTensor, map_mul, Y.hFinMod.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + hpq2 b))
  obtain ⟨G, hG, law⟩ := X.exists_galois_theta_translate σ b'
  have value (m : ℕ) (x x' : RatCharSpace (Fin g)) (m₀ : m ≠ 0) (hx : X.map (m ^ 2 • withTensor x) = 0)
      (u : X.action σ (X.map (withTensor x)) = X.map (withTensor x')) : (σ.1 κ • G + -κ • X.val_translate b') (withTensor ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, hWithTensorNsmul _ x, law m _ _ m₀ hx u, ← hWithTensorNsmul]
    simp [sub_eq_add_neg]
  have add (x y : AlgNumbers) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ := map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 := padic_norm_nat_eq_one_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.IsThetaForm2 (σ.1 κ • G + -κ • X.val_translate b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.is_lattice_theta_translate_value b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ := theta.isSection2.mem_of_three_power_torsion_values (P := P) (κ := κ) X.siegelProof (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.hFinMod.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := RationalLattice.exists_rational_preimage hx
      exact ⟨_, le x, (exceptionRateNNReal x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := RationalLattice.exists_rational_preimage hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [scaledShiftPoint, ← hl, hWithTensorNsmul, smul_comm, nsmul_inv_cast_smul (by decide), ← withTensor_add, exceptionRateNNReal, ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ := RationalLattice.exists_rational_preimage (x := (k * 9) • scaledShiftPoint ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2, ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, scaledShiftPoint, smul_inv_smul₀ (by positivity), PiIExponential.latticePoint_zsmul, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • withTensor x) = 0 := by
        rw [hx, smul_comm, scaledShiftPoint, nsmul_inv_cast_smul (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [hWithTensorNsmul, hx, scaledShiftPoint, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := withTensor ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by rw [Nat.cast_smul_eq_nsmul, ← hWithTensorNsmul, (RationalLattice.mem_lattice_iff_eq_shift_point.1 hm).choose_spec]⟩)
  rw [value _ a a' (by positivity) (ThetaCoverData.map_nsmul_eq_zero_of_dvd ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [levelThetaCoord, mul_div_assoc] using this

open Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber ThetaArithmetic.T in
theorem UniformizationData.IsUniformizedBy.fixes_prime_to_p_torsion2 {F : UniformizationData A e g} {X : ThetaCoverData g k _ _} (cover : F.IsUniformizedBy X) {p : ℕ}
    [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ (j : ℕ) (P : GeometricPoint2 A), 3 ^ j • P = 0 → γ • P = P) {γ : absoluteGaloisGroup K}
    (f : ActsByResiduePower ι 1 γ.1) {N : ℕ} {P : GeometricPoint2 A} (n : ¬ p ∣ N) (o : N • P = 0) : γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.exists_level_nine_cover
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, hPos22, hπ⟩ := exists_ab_presentation_eq_period (A := model5 A) (j := X.map) ⟨F.dim_eq, X.siegelProof, ⟨fun a z => mem_lattice_iff_eq_integral_shift.2
    (X.integral a z), _, X.ne_zero, fun l hl => (mem_lattice_iff_eq_integral_shift.1 hl).elim fun a q => q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := exists_dominant_three_torsion_point (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.is_galois_of_algebraic_alg_closed τ (AbelianVarietyArithmetic.upper_companion b.le τ) rfl (m • a) (m • a) (h (AbelianVarietyArithmetic.upper_companion b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := exists_places_dvd_norm_prod_le e γ.1
  let s : AbelianVarietyGalois.Invariant2 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.action_map (σ := s) hσ
  have inj : Function.Injective (CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl) := Hypotheses.map_injective_of_field (model5 A) e rfl
  refine fixed_of_torsion_unipotent (A := model5 A) (γ := γ) (mul_ne_zero m₀ (by decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P := (Torsion5.geometric_divisibility_and_torsion K (model5 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : AbelianVarietyArithmetic.absoluteGaloisGroup K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.jet_block_map_eq_top _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.jet_block_map_eq_top Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.sub_mem_lattice_of_theta_close t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o, ha', o', sub_zero,
      smul_zero])) (bal.norm_theta_diff_lt t hPos22 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ := Hypotheses.exists_geometric_torsion_lift (A := model5 A) (Hypotheses.torsion_card_of_geometric_torsion geometric_divisibility_and_torsion) rfl (by positivity) z
        exact (act R).trans (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' := a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans (((Hypotheses.CoordinateFamily.map (model5 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end PeriodLatticeRealization
