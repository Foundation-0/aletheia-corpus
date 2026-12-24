/- Reading edition
Combines Hermitian form identities, Gaussian factor translation rules and lattice
divisibility transfer to show every conjugate of a theta function arises from another
theta function with compatible linear torsion lifts.
-/

import P.AdditionalResults.L.LatticeBasesAndIntegralBilinearForms
import P.AdditionalResults.N.NormalizingConjugateThetaToGaussian
import P.AdditionalResults.S.SymplecticBasisForAlternatingLattices
import P.AdditionalResults.A.AbelianVarietiesFromThetaCoordinates

namespace Jacobian2.J

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Filter Topology PiIExponential
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → LayeredIndex (Fin g) 4 → ℂ}

noncomputable def imHermitianForm (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (hermitianForm H a b).im) (fun _ _ _ => by simp [hermitianForm, mulVec_add])
    (fun _ _ _ => by simp [hermitianForm, mulVec_smul]) (fun _ _ _ => by simp [hermitianForm]) fun _ _ _ => by simp [hermitianForm]

theorem posDef_integral_of_theta_data (h : ConjugateThetaData Ω σ Λ (standardLattice2 g) G) (t : AuxIndex2 Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (scaledTranslatedThetaChar 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, imHermitianForm H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (level_four_addition_law h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.scaled_adjoint_product_nonneg h.localShiftPoint fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v hMulZero => ?_)), a2⟩
  obtain ⟨L, l1, hLattice⟩ := exists_level_four_parametrization h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from hMulZero, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : scaledTranslatedThetaChar 4 Ω a = σ.symm (c * c₀⁻¹) • scaledTranslatedThetaChar 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.shifted_eq_exp_smul, h.sg.shifted_eq_exp_smul, smul_smul, ← eq_inv_smul_iff₀ (ex_ne_zero _), smul_smul] at e
    have := (hLattice.inj _ _).1 ⟨_, e⟩
    rw [show remaining_condition Ω 0 = 0 by ext; simp [remaining_condition, hcLe2, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.localShiftPoint.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem nsmul_inv_smul_cancel {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem lift_maps_lattice_onto_mod_n (h : ConjugateThetaData Ω σ Λ (standardLattice2 g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ standardLattice2 g → (U a, a) ∈ G) : (∀ l ∈ standardLattice2 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ standardLattice2 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ standardLattice2 g := by
    simpa [nsmul_inv_smul_cancel hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, nsmul_inv_smul_cancel hn, map_nsmul, add_sub_cancel]

theorem sym_integral_on_lattice {l l' : V (Fin g)} (h : l ∈ standardLattice2 g) (h' : l' ∈ standardLattice2 g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := IntegralBilinearForms.mem_lattice_iff_exists_shift.1 h
  obtain ⟨l', rfl⟩ := IntegralBilinearForms.mem_lattice_iff_exists_shift.1 h'
  exact ⟨_, sym_latticePoint _ _⟩

theorem ex_two_mul_eq_one_iff_int {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem divisible_pairing_iff_transferred {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ standardLattice2 g → ∀ b, (16 * p) • b ∈ standardLattice2 g →
      σ (ex (16 * sym a b)) = ex (imHermitianForm H (U a) (U b))) {l l'} (h : l ∈ standardLattice2 g) (h' : l' ∈ standardLattice2 g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, imHermitianForm H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, nsmul_inv_smul_cancel (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, nsmul_inv_smul_cancel (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, sym_smul_left, sym_smul_right, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (imHermitianForm H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := ex_two_mul_eq_one_iff_int.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans ex_two_mul_eq_one_iff_int)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem exists_div_of_pairing_divisible {p : ℕ} {l : V (Fin g)} (h : l ∈ standardLattice2 g)
    (k : ∀ l' ∈ standardLattice2 g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ standardLattice2 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := IntegralBilinearForms.mem_lattice_iff_exists_shift.1 h
  choose a ha using fun i => k _ (IntegralBilinearForms.mem_lattice_iff_exists_shift.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (IntegralBilinearForms.mem_lattice_iff_exists_shift.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [sym_latticePoint] at ha hb
  refine ⟨_, IntegralBilinearForms.mem_lattice_iff_exists_shift.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [localShiftPoint] using ha i
  · simpa [localShiftPoint] using hb i

theorem rescaled_gaussian_theta_holomorphic (s : CellAssignment Ω) (h : H.IsHermitian)
    (k : ∀ a b, imHermitianForm H (N *ᵥ remaining_condition Ω a) (N *ᵥ remaining_condition Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : IsHolomorphicAtIdentity Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      hermitianForm H (N *ᵥ remaining_condition Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ remaining_condition Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ remaining_condition Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, hermitianForm (Nᴴ * H * N) z y = hermitianForm H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [hermitianForm, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, hHomogeneous15, hUnitNe2⟩ := ThetaMultiplierCorrection.holomorphic s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : remaining_condition Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • remaining_condition Ω a := hP ▸ map_smul P _ _
  have e2 : hcLe2 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • hcLe2 a.1 := by ext; simp [hcLe2]
  simp only [← e1, hUnitNe2, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem gaussian_factor_translate (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * hermitianForm H (z + l) (z + l)) *
      Complex.exp (Real.pi * (hermitianForm H z l + hermitianForm H l l / 2)) =
    ex (imHermitianForm H z l) * Complex.exp (-(Real.pi / 2) * hermitianForm H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, ThetaMultiplierCorrection.hermitian_pair_add_add, ThetaMultiplierCorrection.hermitian_pair_swap h z l]
  congr 1
  have := Complex.sub_conj (hermitianForm H z l)
  push_cast at this
  change _ = _ * ((hermitianForm H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def IsThetaGaloisLift (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ standardLattice2 g, U l ∈ standardLattice2 g) ∧ (∀ x ∈ standardLattice2 g, ∃ l ∈ standardLattice2 g, ∃ y ∈ standardLattice2 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ standardLattice2 g → σ (thetaChar Ω a) = F (U a) ∧
      ∀ b, n • b ∈ standardLattice2 g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem exists_conjugate_theta_with_lift (s : CellAssignment Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), CellAssignment Ω' ∧ IsHolomorphicAtIdentity Ω' 1 F ∧
    (∀ l ∈ standardLattice2 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ standardLattice2 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), IsThetaGaloisLift Ω σ (d • F) n U ∧ ∀ a, n • a ∈ standardLattice2 g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := exists_conjugate_theta_data2 s σ
  obtain ⟨H, ϑ, t, hHomogeneous15, hUnitNe2, hData⟩ := h.normalize_to_quadric
  obtain ⟨pd, it⟩ := posDef_integral_of_theta_data h t hUnitNe2
  have sc : ∀ z y, (hermitianForm ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * imHermitianForm H z y := fun z y => by
    simp [hermitianForm, imHermitianForm, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, hScaledLe, hTagCap, hFirstCard, hCostLe⟩ := exists_normalized_periods_of_riemann_form h.localShiftPoint
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := hData (16 * 1) (by omega)
      obtain ⟨u1, huMem14⟩ := lift_maps_lattice_onto_mod_n h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := huMem14 l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', hBMem, e⟩ := huMem14 l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' hBMem
      obtain ⟨k, hk⟩ := (divisible_pairing_iff_transferred one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using sym_integral_on_lattice a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := hCostLe fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := hData (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, huMem14⟩ := lift_maps_lattice_onto_mod_n h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := huMem14 l hl
    obtain ⟨a', a3, rfl⟩ := exists_div_of_pairing_divisible (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (divisible_pairing_iff_transferred hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.exists_differential_equiv_rat
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ remaining_condition Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, imHermitianForm H (N *ᵥ remaining_condition Ω' a) (N *ᵥ remaining_condition Ω' b) = 16 * sym a b := fun a b => by
    rw [hFirstCard, sc]
    ring
  have ho := rescaled_gaussian_theta_holomorphic s' t.hHerm2 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 hScaledLe hTagCap
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact nsmul_inv_smul_cancel four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => hScaledLe x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, hHomogeneous15 _ (hTagCap l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      gaussian_factor_translate t.hHerm2, c1, sym_smul_left, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := hData (4 * n) (by omega)
  obtain ⟨u1, huMem14⟩ := lift_maps_lattice_onto_mod_n h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ standardLattice2 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ standardLattice2 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => hScaledLe _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, hYMem, e⟩ := huMem14 _ (hTagCap x hx)
    exact ⟨l, l1, Ψ.symm y, hScaledLe _ (by simpa using hYMem), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [Transcendence.K.scaledTranslatedThetaChar, translateWitt, show point2 (0 : LayeredIndex (Fin g) 4) = 0 by ext <;> simp [point2], smul_smul] at this
    simpa [sym, ex_zero, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (imHermitianForm H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, sym_smul_left, sym_smul_right] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end Jacobian2.J
