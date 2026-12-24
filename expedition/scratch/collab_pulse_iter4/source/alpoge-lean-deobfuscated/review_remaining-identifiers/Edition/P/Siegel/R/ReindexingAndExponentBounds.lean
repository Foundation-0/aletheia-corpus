/- Reading edition
Collects auxiliary facts including a reindexing identity, admissibility of the constant
one function, and converting an exponential bound on an integer into a power of two bound.
-/

import P.Siegel.R.RamificationHeightStatements
import P.Siegel.I.IntegralHullHeightBounds
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L]

theorem mem_closure_of_nat_mul_mem {σ : Type} {T : σ → L} {N : ℕ} (hN : 0 < N) {a : L} (h : (N : L) * a ∈ integralHull T) : a ∈ integralClosureSubring T := by
  have hNNe : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : a = (((N : ℚ)⁻¹ : ℚ) : L) * (N * a) := by push_cast; field_simp
  rw [this]
  exact mul_mem (FrobeniusProjectiveFiltration.rat_mem_rational_hull T _) (FrobeniusProjectiveFiltration.rational_hull_of_integral h)

theorem reindex_finSuccEquiv_apply (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : netParams w (finSuccEquiv n i) = w i := by simp [netParams]

theorem RestrictsWithDiagonal.mono {I : BoundedIndexData g M m} {c₀ : LayeredIndex g M} {T : Fin (n + 1) → L} {ξ : Fin m → L} {Y Y' : ℕ}
    {J : MvPolynomial (Fin (n + 1)) ℤ} {S : Set (baseMultiplicity g n m)} {Γ : Subgroup (SubFamily (g + g))} {ρ : Bool → Γ →* SubFamily g}
    (h : RestrictsWithDiagonal I c₀ T ξ Y J S Γ ρ) (hY : Y ≤ Y') : RestrictsWithDiagonal I c₀ T ξ Y' J S Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  exact { h with
    size := ⟨h.size.1.trans hR, h.size.2.trans (Real.exp_le_exp.2 hR)⟩
    deg := h.deg.trans hY
    bound7 := fun w => let ⟨A, a, b⟩ := h.bound7 w; ⟨A, a.trans hR, b⟩ }

def change_support_weight_bound (l : ℕ) (c₀ : LayeredIndex g M) (q : StepFiber (g + g) (Fin m)) : (Fin m → ℂ) × (AuxVar2 g → ℂ) × (AuxVar2 g → ℂ) :=
  (q.2, modular_uniform_below_budget l c₀ (zilber_pink_main q), modular_uniform_below_budget l c₀ (symTrueBlock q))

variable (G : GeneralPosition2 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def GeneralPosition2.x (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))⟩
def GeneralPosition2.a (a : AuxVar2 g) : G.K T ξ := ⟨G.U a, IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨a, rfl⟩))⟩
def GeneralPosition2.b (a : AuxVar2 g) : G.K T ξ := ⟨G.U' a, IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)⟩

theorem upper_companion_eq_iff {c₀ : LayeredIndex g M} {l : ℕ} {σ σ' : L ≃ₐ[baseKernel T] L} {p p' : baseMultiplicity g n m}
    (h : IsSpecialization4 G c₀ l T ξ (fun a => G.j (σ a)) p) (h' : IsSpecialization4 G c₀ l T ξ (fun a => G.j (σ' a)) p') :
    upper_companion (G.K T ξ) σ = upper_companion (G.K T ξ) σ' ↔ change_support_weight_bound l c₀ p.2 = change_support_weight_bound l c₀ p'.2 := by
  constructor
  · intro e
    have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · exact (h.2.1 i).trans ((e' (G.x T ξ i)).trans (h'.2.1 i).symm)
    · exact (h.2.2.2 a).1.symm.trans ((e' (G.a T ξ a)).trans (h'.2.2.2 a).1)
    · exact (h.2.2.2 a).2.symm.trans ((e' (G.b T ξ a)).trans (h'.2.2.2 a).2)
  · intro e
    refine IntermediateField.adjoin_algHom_ext (baseKernel T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · exact (h.2.1 i).symm.trans ((congrFun (congrArg (·.1) e) i).trans (h'.2.1 i))
    · exact (h.2.2.1 k).trans (h'.2.2.1 k).symm
    · exact (h.2.2.2 a).1.trans ((congrFun (congrArg (·.2.1) e) a).trans (h'.2.2.2 a).1.symm)
    · exact (h.2.2.2 a).2.trans ((congrFun (congrArg (·.2.2) e) a).trans (h'.2.2.2 a).2.symm)
end

theorem translate_mem_special_of_mem (hA : BoundedThetaActionMatrices) {g M : ℕ} (lv : logT g M) {c₀ : LayeredIndex g M} {γ : SubFamily g} (hγ : γ ∈ diagonal_equalizer_stable g M ∧ CongruentMod 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) {τ τ' : CoordinateFamily g} (h : τ ∈ siegelProof g) (h0 : thetaConstantAtLevel M τ c₀ ≠ 0) (h' : τ' ∈ siegelProof g) (hCoeffNe14 : thetaConstantAtLevel M τ' c₀ ≠ 0)
    (e : modular_uniform_below_budget l c₀ τ = modular_uniform_below_budget l c₀ τ') : modular_uniform_below_budget l c₀ (act2 γ.1 τ) = modular_uniform_below_budget l c₀ (act2 γ.1 τ') := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ hγ.1 hγ.2
  funext b
  have hb : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := ((hk τ h h0).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := ((hk τ' h' hCoeffNe14).2.2 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [hb] at a1 a2
  rw [e, a2] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

theorem exists_normal_finiteIndex_congruence {g : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* SubFamily g) (N : ℕ) (hN : 0 < N) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.FiniteIndex ∧ ∀ h ∈ H, ∀ j, CongruentMod N (ρ j h).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let f : Bool → Γ →* MatrixFamily g (ZMod N) := fun j =>
    (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom.comp ((symplecticGroup (Fin g) ℤ).subtype.comp (ρ j))
  let ψ := (Pi.monoidHom f).toHomUnits
  refine ⟨ψ.ker, inferInstance, inferInstance, fun h hh j a b => ?_⟩
  have e : f j h = 1 := congrFun (congrArg Units.val (MonoidHom.mem_ker.1 hh)) j
  have e2 : (((ρ j h).1 a b : ℤ) : ZMod N) = (1 : MatrixFamily g (ZMod N)) a b := congrFun (congrFun e a) b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, e2, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem constant_one_admissible {d : Type} (r : ℝ) (y : d → ℂ) : isAlgebraicAlongCurve r y (fun _ => 1) ∧ hasExpAsymptotic (fun _ => 1) 0 := by
  refine ⟨⟨analyticOnNhd_const, Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C _, fun u _ => by simp⟩,
    1, one_ne_zero, ?_⟩
  simp only [ex, Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, div_one]
  exact tendsto_const_nhds

theorem exp_bound_to_pow_two {X K e c levelPowerOperator : ℕ} (hX : 2 ≤ X) (h : (levelPowerOperator : ℝ) ≤ Real.exp ((((X ^ (e + 1) : ℕ) : ℝ) + K) ^ c)) :
    levelPowerOperator ≤ 2 ^ (X + K) ^ ((e + 1) * c + 1) := by
  have a : X ^ (e + 1) + K ≤ (X + K) ^ (e + 1) :=
    le_trans (Nat.add_le_add_left (Nat.le_self_pow (by omega) K) _) (pow_add_pow_le (by omega) (by omega) (by omega))
  have b : 2 * (X ^ (e + 1) + K) ^ c ≤ (X + K) ^ ((e + 1) * c + 1) := by
    rw [pow_succ' (X + K), pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) b)
  have d : Real.exp (((X ^ (e + 1) + K) ^ c : ℕ) : ℝ) ≤ 4 ^ (X ^ (e + 1) + K) ^ c := by
    rw [← mul_one ((_ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have : (levelPowerOperator : ℝ) ≤ 2 ^ (2 * (X ^ (e + 1) + K) ^ c) := by
    rw [pow_mul]
    refine h.trans (le_trans (le_of_eq ?_) (d.trans (le_of_eq (by norm_num))))
    push_cast; rfl
  exact_mod_cast this
end Siegel2.uniformHeightOrSubspace
