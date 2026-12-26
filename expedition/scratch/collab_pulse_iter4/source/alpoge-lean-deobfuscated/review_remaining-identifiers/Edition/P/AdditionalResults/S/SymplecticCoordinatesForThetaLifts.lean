/- Reading edition
Defines a swapped symplectic coordinate isomorphism, relating lattices, the symplectic
form, period maps and theta values, and constructs integer matrix families acting on theta
values from compatible rational actions.
-/

import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.T.ThetaTranslationOperatorBasics
import P.Siegel.A.ArithmeticActionLemmas
import P.AdditionalResults.T.ThetaTranslationAndProductRealization

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.SymplecticLift
open Matrix Torsion5 Transcendence.K Jacobian2
open Siegel2 (SymplecticIndex GaloisCompatibleData siegelProof)
open AbelianVarietyArithmetic (AlgNumbers)
variable {h : ℕ}

def co : (SymplecticIndex h → ℚ) ≃ₗ[ℚ] RatCharSpace (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem coordSwap_apply (y : SymplecticIndex h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem coordSwap_mem_lattice_iff {y : SymplecticIndex h → ℚ} : co y ∈ intLattice (Fin h) ↔ ∃ m : SymplecticIndex h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [intLattice, AddSubgroup.mem_prod, coordSwap_apply, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem symp_coordSwap (x y : SymplecticIndex h → ℚ) : hyPolar (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [hyPolar, coordSwap_apply, J, dotProduct, mulVec, one_apply]
theorem periodMap_coordSwap (W : Siegel2.CoordinateFamily h) (y : SymplecticIndex h → ℚ) : remaining_condition W (withTensor (co y)) = Siegel2.periodGraphQuotient W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [remaining_condition, withTensor, coordSwap_apply, Siegel2.periodGraphQuotient, Transcendence.K.hcLe2, mulVec, dotProduct, one_apply, add_comm]
theorem ex_eq_double (z : ℂ) : Siegel2.ex z = Transcendence.K.ex (2 * z) := by rw [Siegel2.ex, Transcendence.K.ex]; congr 1; ring
theorem theta_coordSwap {W : Siegel2.CoordinateFamily h} (s : W.IsSymm) (y : SymplecticIndex h → ℚ) : Siegel2.exceptionRateNNReal W y = thetaChar W (withTensor (co y)) := by
  rw [Siegel2.exceptionRateNNReal, thetaChar, doubleLowerThreshold, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : Transcendence.K.hcLe2 (withTensor (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [Transcendence.K.hcLe2, withTensor, coordSwap_apply]
  have e₂ : Transcendence.K.hcLe2 (withTensor (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [Transcendence.K.hcLe2, withTensor, coordSwap_apply]
  rw [remaining_condition, e₁, e₂, Transcendence.K.ex, Transcendence.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change Siegel2.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [Siegel2.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem period_mul_complex_structure {W : Siegel2.CoordinateFamily h} (s : W ∈ siegelProof h) :
    Siegel2.periodGraphQuotient W * (-Siegel2.hcLe2 W).map Complex.ofReal = Complex.I • Siegel2.periodGraphQuotient W := by
  obtain ⟨-, a, -, -, b⟩ := (Siegel2.complex_structure_properties h).1 W s
  have c : (Siegel2.hcLe2 W).map Complex.ofReal * fromRows W (1 : Siegel2.CoordinateFamily h) = _ := (b _).2 rfl
  have e : Siegel2.periodGraphQuotient W = (fromRows W (1 : Siegel2.CoordinateFamily h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [Siegel2.periodGraphQuotient, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-Siegel2.hcLe2 W).map Complex.ofReal = ((Siegel2.hcLe2 W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem mulVec_div_eq {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem neg_dot_two_smul (x y : SymplecticIndex h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← mulVec_div_eq, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem hLiftCongr {N : ℕ} (a : 0 < N) {k : ℤ} {u : Siegel2.MatrixFamily h ℤ} {i l : SymplecticIndex h}
    (q : Siegel2.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      Siegel2.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := Siegel2.GaloisActionOnDomainPoints.ex_eq_exp_value q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem cellsFromWires {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem nsmul_coordSwap_mem_lattice {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : SymplecticIndex h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ intLattice (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, coordSwap_mem_lattice_iff]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem exists_positivePowerValues_lift {e : AlgNumbers →+* ℂ} {ε θ c} {W : Siegel2.CoordinateFamily h} (hFinMod : ArithmeticThetaValues e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : AlgNumbers → AlgNumbers}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h)) (act : ∀ N ≠ 0, ThetaArithmetic.IsCompatibleTorsionAction ε θ γ N (U N))
    (action_entry_compatible : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ intLattice _ → U N a - U N' a ∈ intLattice _) :
    ∃ u, GaloisCompatibleData σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : Siegel2.MatrixFamily h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : SymplecticIndex h => coordSwap_mem_lattice_iff.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (coordSwap_mem_lattice_iff.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (exists_nonzero_half_translate hFinMod 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨hFinMod.sg, hFinMod.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := action_entry_compatible N N' a.ne' b _ (nsmul_coordSwap_mem_lattice dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← mulVec_div_eq, ← mulVec_div_eq, coordSwap_mem_lattice_iff] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := Siegel2.ThetaAndLieBounds.isPrimitiveRoot_ex_inv (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (Siegel2.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (Siegel2.ex (1 / N)) = Siegel2.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← Siegel2.GaloisActionOnDomainPoints.ex_int_mul2, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (nsmul_coordSwap_mem_lattice dvd_rfl a.ne' (Pi.single i 1))).2 _
      (nsmul_coordSwap_mem_lattice (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : SymplecticIndex h → ℤ, e (ε (hyPolar (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        Siegel2.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [hFinMod.ex, ex_eq_double, symp_coordSwap, neg_dot_two_smul]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : SymplecticIndex h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← mulVec_div_eq, ← mulVec_div_eq, s2, mulVec_smul, v, v, Siegel2.GaloisActionOnDomainPoints.ex_int_mul2, map_zpow₀, hk',
      ← Siegel2.GaloisActionOnDomainPoints.ex_int_mul2] at q
    exact hLiftCongr a q
  · rw [theta_coordSwap hFinMod.sg.1, theta_coordSwap hFinMod.sg.1, mulVec_div_eq, hu N' a.ne', hFinMod.exceptionRateNNReal, hFinMod.exceptionRateNNReal, map_mul, ← hσ,
      ((act N' a.ne').2 _ (nsmul_coordSwap_mem_lattice (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end TorsionPoints2.P.SymplecticLift
