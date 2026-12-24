/- Reading edition
A second copy of the argument that, under filtration chain and vanishing hypotheses, the
constant Witt coefficient of the denominator evaluated at a zero of the augmented
equations must vanish.
-/

import P.Arithmetic.W.WittDenominatorClearingAndFiltration

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data2 p α β κ)

private theorem ev_wittPolynomial_coeff_eq_eval_coeff {ι : Type} (n : ℕ) (z : ι → ResidueClosureWittVectors p)
    (F : MvPolynomial ι (ResidueClosureWittVectors p)) {j : ℕ}
    (hj : j < n) :
    ev (PrimeFieldClosure p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : WittCoordinatePolynomial (PrimeFieldClosure p) n ι →+* PrimeFieldClosure p := (ev (PrimeFieldClosure p) (fun _ : ι => n) z :
      WittCoordinatePolynomial (PrimeFieldClosure p) n ι →+* PrimeFieldClosure p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (ResidueClosureWittVectors p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, wittVariables,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4

private theorem ev_eq_zero_of_mem_relationIdeal (x : (α ⊕ β) ⊕ Bool → ResidueClosureWittVectors p)
    (hx : ∀ i, eval x (augmentedGraphEquations D.den D.num D.ρ i) = 0)
    {G : WittCoordinatePolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.relationSubmodule3) :
        ev (PrimeFieldClosure p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (PrimeFieldClosure p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (PrimeFieldClosure p) (fun _ : Option (β ⊕ κ) => D.n) D.auxiliaryPolys) = aeval fun _ => (0 : PrimeFieldClosure p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (PrimeFieldClosure p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, Data2.auxiliaryPolys, ev_wittPolynomial_coeff_eq_eval_coeff _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (PrimeFieldClosure p)).1 hm.1) (mem_support_iff.2 h)
    simp [indexWeight] at this
    norm_num at this
  change ((ev (PrimeFieldClosure p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (PrimeFieldClosure p) (fun _ : Option (β ⊕ κ) => D.n) D.auxiliaryPolys)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]

private theorem pow_spanBounded_le (b : ℝ) (m : ℕ) : D.localizedEvalSpace b ^ m ≤ D.localizedEvalSpace (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.one_mem_filtration_zero2
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.filtration_mul_le_add _ _).trans
        (D.shift_span_mono (by push_cast; linarith)))

private theorem ev_pulled_denominator_eq_coeff_pow (x : (α ⊕ β) ⊕ Bool → ResidueClosureWittVectors p) :
    ev (PrimeFieldClosure p) (fun _ => D.n) x (D.pullLeft D.denominatorFrobeniusPower2) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [Data2.pullLeft, (D.split_gadget_property_all_levels _ hinj).2.2.1 (PrimeFieldClosure p) x, Data2.denominatorFrobeniusPower2, map_pow, evalWittPolynomial,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (ev_wittPolynomial_coeff_eq_eval_coeff D.n _ D.den D.nPos)

theorem denominator_coeff_zero_eq_zero_of_vanishing (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.IsForwardChain 𝒞)
    (hFilterEval : D.CoverStage 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → ResidueClosureWittVectors p) (hx : ∀ i, eval x (augmentedGraphEquations D.den D.num D.ρ i) = 0)
    (hBounds25 : vanishesOnWittNullSpace p D.n (3 * D.len) D.k' x
        (augmentedGraphEquations D.den D.num D.ρ) D.stageFactor D.to_exp_poly D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have hPowMem := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at hPowMem
  have hOneMem : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.differenceChartEquations) ^ ((D.H + 2) ^ D.len) * D.localizedEvalSpace
      (D.spanLevel D.len) :=
    mul_le_mul' le_rfl ((D.pow_spanBounded_le _ _).trans
        (D.shift_span_mono (by exact_mod_cast D.terminal_power_mul_k_le_stage_bound))) hPowMem
  have hQ := hFilterEval 1 hOneMem (D.denominatorFrobeniusPower2 ^ D.denominatorExponent3) (by rw [map_pow, mul_one])
  have hEvalZero : ev (PrimeFieldClosure p) (fun _ => D.n) x (D.pullLeft (D.denominatorFrobeniusPower2 ^ D.denominatorExponent3)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (PrimeFieldClosure p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (PrimeFieldClosure p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, hBounds25 s hs, D.ev_eq_zero_of_mem_relationIdeal x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.ev_pulled_denominator_eq_coeff_pow] at hEvalZero
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero hEvalZero)

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
