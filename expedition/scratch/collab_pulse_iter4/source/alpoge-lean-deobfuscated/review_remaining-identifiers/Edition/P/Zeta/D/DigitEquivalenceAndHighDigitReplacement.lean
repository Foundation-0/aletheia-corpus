/- Reading edition
Constructs a coordinatewise mixed-radix equivalence and proves that replacing high digits
preserves low digits and that assembling digits preserves joint nondegeneracy.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ExistenceBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem reduce_apply (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  show ((((E.w.galoisConjugateBasis 1).repr (ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  have h : ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) (X o) = (E.w.galoisConjugateBasis 1).equivFun.symm (fun c => ((X o c).val : ℤ)) := by
    simp [ZeroEstimates.Field.lift2, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Int.cast_natCast]

private theorem exponent_le_ceil_pow_five2 (E : ZeroDensityData2 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have h : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    hr.trans ((pow_le_pow_right₀ hOneLeZ (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem pow_mul_high_modulus_eq_top (E : ZeroDensityData2 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) :
    E.P ^ r * E.complementModulus r = E.top := by
  unfold ZeroDensityData2.complementModulus ZeroDensityData2.top
  rw [← pow_add, Nat.add_sub_cancel' (exponent_le_ceil_pow_five2 E hr)]

private def combineResidues2 (m n N : ℕ) (x : ZMod m × ZMod n) : ZMod N := ((x.1.val + m * x.2.val : ℕ) : ZMod N)

private theorem digit_map_bijective {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    Function.Bijective (combineResidues2 m n N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · refine ⟨(((z.val : ℕ) : ZMod m), ((z.val / m : ℕ) : ZMod n)), ?_⟩
    have hz : z.val < N := ZMod.val_lt z
    have hq : z.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
      rw [mul_comm] at h
      omega
    simp only [combineResidues2, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp [ZMod.card, h]

private def combineResiduesEquiv {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ZMod m × ZMod n ≃ ZMod N :=
  Equiv.ofBijective _ (digit_map_bijective h)

private def copyDigitEquiv (D : Type) {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ResidueVector D m × ResidueVector D n ≃ ResidueVector D N where
  toFun x := fun j => combineResiduesEquiv h (x.1 j, x.2 j)
  invFun z := (fun j => ((combineResiduesEquiv h).symm (z j)).1, fun j => ((combineResiduesEquiv h).symm (z j)).2)
  left_inv x := by
    ext j <;> simp
  right_inv z := by
    funext j
    simp

private theorem reduce_eq_self (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) :
    E.upper_companion r Ê = Ê := by
  funext o j
  rw [reduce_apply, ZMod.natCast_zmod_val]

private theorem assemble_top_eq_digit_equiv (E : ZeroDensityData2 L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r))
    (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : E.P ^ r * E.complementModulus r = E.top) :
    E.liftWithHighMod r Ê H E.top = fun ω => copyDigitEquiv E.w.D h (Ê ω, H ω) := by
  funext ω j
  show (((E.upper_companion r Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod E.top) = _
  rw [reduce_eq_self]
  rfl

theorem replace_high_digits_assemble : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (r : ℕ) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H₁ H₂ : SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (r : ℝ) ≤ E.Z ^ 3 →
      E.liftWithHigh r (E.liftWithHighMod r Ê H₁ E.top) H₂ = E.liftWithHighMod r Ê H₂ E.top := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (exponent_le_ceil_pow_five2 E hr)
  have key : ∀ o j, E.upper_companion r (E.liftWithHighMod r Ê H₁ E.top) o j = Ê o j := by
    intro o j
    rw [reduce_apply]
    show ((((((E.upper_companion r Ê o j).val + E.P ^ r * (H₁ o j).val : ℕ) : ZMod E.top)).val : ℕ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, reduce_eq_self]
  funext o j
  show (((E.upper_companion r (E.liftWithHighMod r Ê H₁ E.top) o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top) =
    (((E.upper_companion r Ê o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top)
  rw [key, reduce_eq_self]

theorem nondegenerate_assemble_pair : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (r : ℕ) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H₁ H₂ : SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (r : ℝ) ≤ E.Z ^ 3 →
      Uniform2 (fun ω => (Ê ω, H₁ ω, H₂ ω)) → Uniform2 (fun ω => (E.liftWithHighMod r Ê H₁ E.top ω, H₂ ω)) := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := pow_mul_high_modulus_eq_top E hr
  rw [assemble_top_eq_digit_equiv E r Ê H₁ h]
  let e : ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.complementModulus r) × ResidueVector E.w.D (E.complementModulus r) ≃
      ResidueVector E.w.D E.top × ResidueVector E.w.D (E.complementModulus r) :=
    { toFun := fun x => (copyDigitEquiv E.w.D h (x.1, x.2.1), x.2.2)
      invFun := fun y => (((copyDigitEquiv E.w.D h).symm y.1).1, ((copyDigitEquiv E.w.D h).symm y.1).2, y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact Locality.nondegenerate_comp_equiv hU e

theorem nondegenerate_assembled_copy : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (r : ℕ) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (r : ℝ) ≤ E.Z ^ 3 →
      Uniform2 (fun ω => (Ê ω, H ω)) → Uniform2 (E.liftWithHighMod r Ê H E.top) := by
  refine ⟨0, fun E _ r Ê H hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := pow_mul_high_modulus_eq_top E hr
  rw [assemble_top_eq_digit_equiv E r Ê H h]
  exact Locality.nondegenerate_comp_equiv hU (copyDigitEquiv E.w.D h)

theorem nondegenerate_quad_projections {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {A : SampleDomain → α} {B C : SampleDomain → β}
    {D : SampleDomain → δ} (h : Uniform2 (fun ω => (A ω, B ω, C ω, D ω))) :
    Uniform2 (fun ω => ((A ω, B ω, C ω), D ω)) ∧ Uniform2 (fun ω => (A ω, B ω, C ω)) ∧
      Uniform2 (fun ω => (A ω, B ω)) ∧ Uniform2 (fun ω => (A ω, C ω)) ∧ Uniform2 D := by
  let e₁ : α × β × β × δ ≃ (α × β × β) × δ :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)), fun y => (y.1.1, y.1.2, y.2.1, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)), fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : Uniform2 (fun ω => ((A ω, B ω, C ω), D ω)) := Locality.nondegenerate_comp_equiv h e₁
  have h₂ : Uniform2 (fun ω => ((A ω, B ω), (C ω, D ω))) := Locality.nondegenerate_comp_equiv h e₂
  have h₃ : Uniform2 (fun ω => ((A ω, C ω), (B ω, D ω))) := Locality.nondegenerate_comp_equiv h e₃
  exact ⟨h₁, Locality.nondegenerate_fst_of_pair (E' := D) h₁, Locality.nondegenerate_fst_of_pair (E' := fun ω => (C ω, D ω)) h₂,
    Locality.nondegenerate_fst_of_pair (E' := fun ω => (B ω, D ω)) h₃,
    Locality.nondegenerate_snd_of_pair (E := fun ω => (A ω, B ω, C ω)) h₁⟩

end ZetaTheory.ZeroDensityData2.ExistenceBounds

end
