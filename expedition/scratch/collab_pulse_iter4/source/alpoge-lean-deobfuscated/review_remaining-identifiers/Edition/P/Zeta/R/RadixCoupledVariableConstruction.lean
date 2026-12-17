/- Reading edition
Constructs a mixed-radix equivalence on modular tuples and surjective additive
homomorphisms to build coupled nondegenerate random variables satisfying approximate
additive integer-lift relations with small disagreement probabilities.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.I.IntegerLiftBasisProperties


@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CarryArith
open AuxiliaryTheory.PrimeCoordinates.Locality

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def radixCombine (a q : ℕ) {b : ℕ} (e : ResidueVector D a) (h : ResidueVector D b) : ResidueVector D q :=
  fun k => (((e k).val + a * (h k).val : ℕ) : ZMod q)

def castVal (q : ℕ) {s : ℕ} (w : ResidueVector D s) : ResidueVector D q := fun k => (((w k).val : ℕ) : ZMod q)

theorem add_mul_lt_mul_of_lt {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ hy

theorem radixCombine_val {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q) (e : ResidueVector D a) (h : ResidueVector D b) (k : D) :
    (radixCombine (D := D) a q e h k).val = (e k).val + a * (h k).val := by
  unfold radixCombine
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← hab]
  exact add_mul_lt_mul_of_lt (ZMod.val_lt _) (ZMod.val_lt _)

theorem radixCombine_injective {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) :
    Function.Injective (fun p : ResidueVector D a × ResidueVector D b => radixCombine (D := D) a q p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ hImagesEq
  have hCoordSumEq : ∀ k, (e k).val + a * (h k).val = (e' k).val + a * (h' k).val := fun k => by
    rw [← radixCombine_val hab, ← radixCombine_val hab]
    exact congrArg (fun f => (f k).val) hImagesEq
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 : ∀ k, (e k).val = (e' k).val := fun k => by
    have := congrArg (· % a) (hCoordSumEq k)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have h2 : ∀ k, (h k).val = (h' k).val := fun k => by
    have := congrArg (· / a) (hCoordSumEq k)
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  simp only [Prod.mk.injEq]
  exact ⟨funext fun k => ZMod.val_injective _ (h1 k), funext fun k => ZMod.val_injective _ (h2 k)⟩

def radixCombineEquiv {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) : ResidueVector D a × ResidueVector D b ≃ ResidueVector D q :=
  Equiv.ofBijective (fun p => radixCombine a q p.1 p.2) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨radixCombine_injective hab, by simp [Fintype.card_prod, ZMod.card, ← mul_pow, hab]⟩)

theorem integerLift_radixCombine (bs : Module.Basis D ℤ O) {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q)
    (e : ResidueVector D a) (h : ResidueVector D b) : ZeroEstimates.Field.lift2 bs (radixCombine a q e h) = ZeroEstimates.Field.lift2 bs e + (a : O) * ZeroEstimates.Field.lift2 bs h := by
  simp only [ZeroEstimates.Field.lift2, radixCombine_val hab, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_smul, mul_smul]
  simp only [zsmul_eq_mul, Int.cast_natCast]

variable {q s a b : ℕ} [NeZero q] [NeZero s] [NeZero a] [NeZero b]

def sumModDivisor (haq : a ∣ q) (has_transfer : a ∣ s) (d : ResidueVector D q) (w : ResidueVector D s) : ResidueVector D a :=
  fun k => ZMod.castHom haq (ZMod a) (d k) + ZMod.castHom has_transfer (ZMod a) (w k)

theorem castHom_eq_val_cast {n : ℕ} [NeZero n] (h : a ∣ n) (y : ZMod n) :
    ZMod.castHom h (ZMod a) y = ((y.val : ℕ) : ZMod a) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def sumDigitsAndFirstHom (haq : a ∣ q) (has_transfer : a ∣ s) :
    (ResidueVector D q × ResidueVector D s × ResidueVector D b × ResidueVector D b) →+ (ResidueVector D a × ResidueVector D b × ResidueVector D b × (Unit → ResidueVector D q)) :=
  AddMonoidHom.mk' (fun x => (sumModDivisor haq has_transfer x.1 x.2.1, x.2.2.1, x.2.2.2, fun _ => x.1)) (by
    intro x y
    ext <;> simp [sumModDivisor, map_add] <;> abel)

theorem surjective_residualFrameHom (haq : a ∣ q) (has_transfer : a ∣ s) : Function.Surjective (sumDigitsAndFirstHom (D := D) (b := b) haq has_transfer) := by
  rintro ⟨e, h1, h2, d⟩
  refine ⟨(d (), fun k => Classical.choose (ZMod.castHom_surjective has_transfer (e k - ZMod.castHom haq _ (d () k))),
    h1, h2), ?_⟩
  show (sumModDivisor haq has_transfer (d ()) _, h1, h2, fun _ => d ()) = (e, h1, h2, d)
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext rfl rfl))
  simp only [sumModDivisor]
  rw [Classical.choose_spec (ZMod.castHom_surjective has_transfer (e k - ZMod.castHom haq _ (d () k)))]
  abel

def secondSumAndProjectionHom (haq : a ∣ q) (has_transfer : a ∣ s) (π : ResidueVector D b × ResidueVector D b →+ ResidueVector D b) :
    (ResidueVector D q × ResidueVector D s × ResidueVector D b × ResidueVector D b) →+ (ResidueVector D s × ResidueVector D a × ResidueVector D b) :=
  AddMonoidHom.mk' (fun x => (x.2.1, sumModDivisor haq has_transfer x.1 x.2.1, π x.2.2)) (by
    intro x y
    ext <;> simp [sumModDivisor, map_add] <;> abel)

theorem surjective_coupledPairHom (haq : a ∣ q) (has_transfer : a ∣ s) (π : ResidueVector D b × ResidueVector D b →+ ResidueVector D b)
    (hπ : Function.Surjective π) : Function.Surjective (secondSumAndProjectionHom (D := D) haq has_transfer π) := by
  rintro ⟨w, e, h⟩
  obtain ⟨hh, rfl⟩ := hπ h
  refine ⟨(fun k => Classical.choose (ZMod.castHom_surjective haq (e k - ZMod.castHom has_transfer _ (w k))), w, hh), ?_⟩
  show (w, sumModDivisor haq has_transfer _ w, π hh) = (w, e, π hh)
  simp only [Prod.mk.injEq, and_true, true_and]
  funext k
  simp only [sumModDivisor]
  rw [Classical.choose_spec (ZMod.castHom_surjective haq (e k - ZMod.castHom has_transfer _ (w k)))]
  abel

def swapFirstTwoHom : (ResidueVector D q × ResidueVector D s × ResidueVector D b × ResidueVector D b) →+ (ResidueVector D s × ResidueVector D q) :=
  AddMonoidHom.mk' (fun x => (x.2.1, x.1)) (by intro x y; rfl)

theorem surjective_swapProjHom : Function.Surjective (swapFirstTwoHom (D := D) (q := q) (s := s) (b := b)) := by
  rintro ⟨w, d⟩
  exact ⟨(d, w, 0, 0), rfl⟩

def sumModDivisorAt (haq : a ∣ q) (has_transfer : a ∣ s) (U : SampleDomain → ResidueVector D q × ResidueVector D s × ResidueVector D b × ResidueVector D b) : SampleDomain → ResidueVector D a :=
  fun ω => sumModDivisor haq has_transfer (U ω).1 (U ω).2.1

def joinSumAndProjection (haq : a ∣ q) (has_transfer : a ∣ s) (π : ResidueVector D b × ResidueVector D b →+ ResidueVector D b)
    (U : SampleDomain → ResidueVector D q × ResidueVector D s × ResidueVector D b × ResidueVector D b) : SampleDomain → ResidueVector D q :=
  fun ω => radixCombine a q (sumModDivisorAt haq has_transfer U ω) (π (U ω).2.2)

def carryDifference (haq : a ∣ q) (has_transfer : a ∣ s) (π : ResidueVector D b × ResidueVector D b →+ ResidueVector D b)
    (U : SampleDomain → ResidueVector D q × ResidueVector D s × ResidueVector D b × ResidueVector D b) : SampleDomain → ResidueVector D q :=
  fun ω => joinSumAndProjection haq has_transfer π U ω - castVal q (U ω).2.1

theorem nondegenerate_and_carry_error_bound (bs : Module.Basis D ℤ O) (haq : a ∣ q) (has_transfer : a ∣ s) (hab : a * b = q)
    {U : SampleDomain → ResidueVector D q × ResidueVector D s × ResidueVector D b × ResidueVector D b} (hU : Uniform2 U)
    (π : ResidueVector D b × ResidueVector D b →+ ResidueVector D b) (hπ : Function.Surjective π) :
    Uniform2 (pair2 (fun ω => (U ω).2.1) (joinSumAndProjection haq has_transfer π U)) ∧
    Uniform2 (pair2 (fun ω => (U ω).2.1) (carryDifference haq has_transfer π U)) ∧
    (∀ ω, ZeroEstimates.Field.lift2 bs (joinSumAndProjection haq has_transfer π U ω) = ZeroEstimates.Field.lift2 bs (sumModDivisorAt haq has_transfer U ω) + (a : O) * ZeroEstimates.Field.lift2 bs (π (U ω).2.2)) ∧
    (∀ ω, coordReduce bs a (ZeroEstimates.Field.lift2 bs (U ω).1) = coordReduce bs a (ZeroEstimates.Field.lift2 bs (carryDifference haq has_transfer π U ω))) ∧
    prob (fun ω => ZeroEstimates.Field.lift2 bs (joinSumAndProjection haq has_transfer π U ω) ≠ ZeroEstimates.Field.lift2 bs (U ω).2.1 + 1 * ZeroEstimates.Field.lift2 bs (carryDifference haq has_transfer π U ω)) ≤
      Fintype.card D * s / q := by
  have h0 : Uniform2 (fun ω => ((U ω).2.1, sumModDivisorAt haq has_transfer U ω, π (U ω).2.2)) :=
    Uniform2.comp hU (uniform_fibers_surjective_add_hom (secondSumAndProjectionHom haq has_transfer π) (surjective_coupledPairHom haq has_transfer π hπ))
  have hi : Uniform2 (pair2 (fun ω => (U ω).2.1) (joinSumAndProjection haq has_transfer π U)) :=
    nondegenerate_comp_equiv h0 ((Equiv.refl _).prodCongr (radixCombineEquiv hab))
  have hii : Uniform2 (pair2 (fun ω => (U ω).2.1) (carryDifference haq has_transfer π U)) :=
    nondegenerate_comp_equiv hi (Equiv.prodShear (Equiv.refl _) fun w => Equiv.subRight (castVal q w))
  refine ⟨hi, hii, fun ω => integerLift_radixCombine bs hab _ _, fun ω => ?_, ?_⟩
  · rw [coordReduce_integerLift, coordReduce_integerLift]
    funext k
    rw [← castHom_eq_val_cast haq, ← castHom_eq_val_cast haq]
    have e1 : ZMod.castHom haq (ZMod a) (carryDifference haq has_transfer π U ω k) =
        ZMod.castHom haq (ZMod a) (joinSumAndProjection haq has_transfer π U ω k) - ZMod.castHom has_transfer (ZMod a) ((U ω).2.1 k) := by
      show ZMod.castHom haq (ZMod a) (joinSumAndProjection haq has_transfer π U ω k - castVal q (U ω).2.1 k) = _
      rw [map_sub, castHom_eq_val_cast has_transfer]
      congr 1
      exact map_natCast _ _
    have e2 : ZMod.castHom haq (ZMod a) (joinSumAndProjection haq has_transfer π U ω k) = sumModDivisorAt haq has_transfer U ω k := by
      show ZMod.castHom haq (ZMod a)
        ((((sumModDivisorAt haq has_transfer U ω k).val + a * ((π (U ω).2.2) k).val : ℕ) : ZMod q)) = _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [e1, e2]
    simp only [sumModDivisorAt, sumModDivisor]
    abel
  · obtain ⟨-, hSndNondegenerate, hind⟩ := nondegenerate_pair_iff.1 hii
    have key := ZeroEstimates.Field.prob_integerLift_shift_ne_le bs hSndNondegenerate (t := fun ω => ZeroEstimates.Field.lift2 bs (U ω).2.1)
      (hind.symm.mono (fun ω ω' h => h) (fun ω ω' h => congrArg (ZeroEstimates.Field.lift2 bs) h))
      (B := s) (fun ω => max_coord_abs_integer_lift_le3 bs _)
    refine le_trans (le_of_eq ?_) key
    refine prob_congr fun ω => ?_
    have hLiftEvalEq : shiftByElement bs (carryDifference haq has_transfer π U ω) (ZeroEstimates.Field.lift2 bs (U ω).2.1) = joinSumAndProjection haq has_transfer π U ω := by
      funext k
      simp only [shiftByElement, coordReduce_integerLift, Pi.add_apply, carryDifference, Pi.sub_apply, castVal, sub_add_cancel]
    rw [hLiftEvalEq, one_mul, add_comm (ZeroEstimates.Field.lift2 bs (U ω).2.1)]

end CarryArith

open AuxiliaryTheory.PrimeCoordinates.Locality in
theorem exists_coupled_residue_vectors : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.AdmissibleModulus m r E.top →
      ∃ (D D₁ D₂ A₁ A₂ : SampleDomain → ResidueVector E.w.D E.top) (W : SampleDomain → ResidueVector E.w.D (E.complementModulus E.υ))
        (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H₁ H₂ : SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
        Uniform2 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun _ : Unit => D ω)) ∧ Uniform2 A₁ ∧ Uniform2 A₂ ∧
        prob (fun ω => E.w.galoisIntegerLift 1 A₁ ω ≠ E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H₁ ω) ≤ E.sc.τ / 4 ∧
        prob (fun ω => E.w.galoisIntegerLift 1 A₂ ω ≠ E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H₂ ω) ≤ E.sc.τ / 4 ∧
        Uniform2 D ∧ Uniform2 (pair2 W D) ∧ Uniform2 (pair2 W D₁) ∧ Uniform2 (pair2 W D₂) ∧
        prob (fun ω => E.upper_companion r D ω ≠ E.upper_companion r D₁ ω) ≤ E.sc.τ / 8 ∧
        prob (fun ω => E.upper_companion r D ω ≠ E.upper_companion r D₂ ω) ≤ E.sc.τ / 8 ∧
        prob (fun ω => E.w.galoisIntegerLift 1 A₁ ω ≠ E.w.galoisIntegerLift 1 W ω + 1 * E.w.galoisIntegerLift 1 D₁ ω) ≤ E.sc.τ / 8 ∧
        prob (fun ω => E.w.galoisIntegerLift 1 A₂ ω ≠ E.w.galoisIntegerLift 1 W ω + 1 * E.w.galoisIntegerLift 1 D₂ ω) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, ?_⟩
  intro E hE m r a _ _ _ _ _ hS
  have hP1 : 1 < E.P := lt_of_lt_of_le (by norm_num) E.primeBound
  have hRAddTwiceUpsilonLeCeil : r + E.υ * 2 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : E.P ^ r * E.Υ ^ 2 ≤ E.top := hS.2.1
    simp only [ZeroDensityData2.Υ, ZeroDensityData2.top] at h
    rw [← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hP1).1 h
  have haq : E.P ^ r ∣ E.top := pow_dvd_pow _ (by omega)
  have has_transfer : E.P ^ r ∣ E.complementModulus E.υ := pow_dvd_pow _ (by omega)
  have hab : E.P ^ r * E.complementModulus r = E.top := by
    simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top]
    rw [← pow_add]
    congr 1
    omega
  have hMulUpsilonEqTop : E.complementModulus E.υ * E.Υ = E.top := by
    simp only [ZeroDensityData2.complementModulus, ZeroDensityData2.top, ZeroDensityData2.Υ]
    rw [← pow_add]
    congr 1
    omega
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨U, -, -, hU, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy
    (ResidueVector E.w.D E.top × ResidueVector E.w.D (E.complementModulus E.υ) × ResidueVector E.w.D (E.complementModulus r) × ResidueVector E.w.D (E.complementModulus r)) ∅
  obtain ⟨hA1, hD1, hFstAux, hFstRootAux, hw1⟩ :=
    CarryArith.nondegenerate_and_carry_error_bound (E.w.galoisConjugateBasis 1) haq has_transfer hab hU (AddMonoidHom.fst _ _) Prod.fst_surjective
  obtain ⟨hA2, hSndD, hSndAux, hSndRootAux, hSndWeight⟩ :=
    CarryArith.nondegenerate_and_carry_error_bound (E.w.galoisConjugateBasis 1) haq has_transfer hab hU (AddMonoidHom.snd _ _) Prod.snd_surjective
  have hPairNondegenerate : Uniform2 (pair2 (fun ω => (U ω).2.1) (fun ω => (U ω).1)) :=
    Uniform2.comp hU (uniform_fibers_surjective_add_hom CarryArith.swapFirstTwoHom CarryArith.surjective_swapProjHom)
  have hτ := E.sc.tauPos
  obtain ⟨⟨⟨-, hTauLower⟩, -, -, hWidthBound, hWidthAux, -⟩, -⟩ := E.width_params_exist
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hHundredLeT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hβ : E.sc.T ≤ E.g.β :=
    le_trans (by simpa using pow_le_pow_right₀ hOneLeT hE.1) hWidthBound
  have hOneLeBetaT : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (by simpa using pow_le_pow_right₀ hOneLeBetaT hE.1) hWidthAux
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_pow_self hP1).le
  have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
  have hCardDLeT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by linarith [E.pow_le]
  have hOneLeTauBeta : 1 ≤ E.sc.τ * E.g.β := by
    have hBetaPos : 0 < E.g.β := by linarith
    have := mul_le_mul_of_nonneg_right hTauLower hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    simpa [ZeroDensityData2.Υ] using this
  have hEightCardLeTauUpsilon : 8 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    have hEightLeLo : 8 ≤ E.sc.lo := by nlinarith
    have h1 : E.sc.T ≤ E.sc.τ * (E.g.β * E.sc.T) := by nlinarith
    have h2 : E.sc.T * E.sc.lo ≤ E.sc.τ * E.sc.lo ^ 2 := by nlinarith
    nlinarith
  have hbound : (Fintype.card E.w.D : ℝ) * (E.complementModulus E.υ : ℕ) / (E.top : ℕ) ≤ E.sc.τ / 8 := by
    have hs0 : (0 : ℝ) < (E.complementModulus E.υ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq : ((E.top : ℕ) : ℝ) = (E.complementModulus E.υ : ℕ) * (E.Υ : ℕ) := by rw [← hMulUpsilonEqTop]; push_cast; ring
    have hTopPos : (0 : ℝ) < (E.top : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_le_iff₀ hTopPos, hq]
    nlinarith [mul_le_mul_of_nonneg_left hEightCardLeTauUpsilon hs0.le]
  refine ⟨fun ω => (U ω).1, CarryArith.carryDifference haq has_transfer (AddMonoidHom.fst _ _) U,
    CarryArith.carryDifference haq has_transfer (AddMonoidHom.snd _ _) U, CarryArith.joinSumAndProjection haq has_transfer (AddMonoidHom.fst _ _) U,
    CarryArith.joinSumAndProjection haq has_transfer (AddMonoidHom.snd _ _) U, fun ω => (U ω).2.1, CarryArith.sumModDivisorAt haq has_transfer U,
    fun ω => (U ω).2.2.1, fun ω => (U ω).2.2.2,
    Uniform2.comp hU (uniform_fibers_surjective_add_hom (CarryArith.sumDigitsAndFirstHom haq has_transfer) (CarryArith.surjective_residualFrameHom haq has_transfer)),
    nondegenerate_snd_of_pair hA1, nondegenerate_snd_of_pair hA2, ?_, ?_, nondegenerate_snd_of_pair hPairNondegenerate, hPairNondegenerate, hD1, hSndD, ?_, ?_,
    hw1.trans hbound, hSndWeight.trans hbound⟩
  · rw [prob_eq_zero fun ω h => h (hFstAux ω)]; positivity
  · rw [prob_eq_zero fun ω h => h (hSndAux ω)]; positivity
  · rw [prob_eq_zero fun ω h => h (hFstRootAux ω)]; positivity
  · rw [prob_eq_zero fun ω h => h (hSndRootAux ω)]; positivity

end ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds

end
