/- Reading edition
Evaluation factors through the localized coordinate ring for quotient
families that satisfy the denominator equations and have invertible zeroth
denominator coefficient. The proof then bounds the induced filtration.
-/

import P.Arithmetic.W.WittChainTransferStatements
import P.Arithmetic.F.ForwardChainFilteredProductInduction
import P.Arithmetic.F.ForwardChainInitialVanishing
import P.Arithmetic.D.DenominatorVanishingDuplicate
import P.Arithmetic.W.WittSpanLawsForPeriodPolynomials
import P.Arithmetic.W.WittScalingAndHomogeneousClearing
import P.Arithmetic.P.PeriodEncodingRemainderDuplicate

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

namespace LocalizedUniversalFamily

variable {p : ℕ} {K : Type} [Field K]

theorem ev_map_algHom [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [CoordinateFamily.map, WittVector.map_coeff]

theorem ev_eq_of_truncate_eq {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : CoordinateFamily p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem truncate_wittEval_congr [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : CoordinateFamily p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (evalWittPolynomial p K z P) = WittVector.truncate n (evalWittPolynomial p K z' P) := by
  unfold evalWittPolynomial
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem map_wittEval [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : CoordinateFamily p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (evalWittPolynomial p K z P) = evalWittPolynomial p K (CoordinateFamily.map f.toRingHom z) P := by
  unfold evalWittPolynomial
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ev_X {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : CoordinateFamily p ι S) (v : CoordIndex dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_map_ev_genericWitt [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : CoordinateFamily p ι S) (l : ι) :
    WittVector.truncate n
        (CoordinateFamily.map (ev K (fun _ : ι => n) z).toRingHom (wittVariables p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, CoordinateFamily.map, WittVector.map_coeff, wittVariables, WittVector.coeff_mk, j.2,
    dite_true]
  exact ev_X _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def denLeadingCoeff : WittCoordinatePolynomial K n α := (evalWittPolynomial p K (wittVariables p (fun _ : α => n) K) den).coeff 0

abbrev LocalizedRing : Type := Localization.Away (denLeadingCoeff p K n den)

def localizedUniversal : CoordinateFamily p α (LocalizedRing p K n den) :=
  CoordinateFamily.map (IsScalarTower.toAlgHom K (WittCoordinatePolynomial K n α) (LocalizedRing p K n den)).toRingHom
    (wittVariables p (fun _ : α => n) K)

theorem universal_den_coeff_zero :
    (evalWittPolynomial p K (localizedUniversal p K n den) den).coeff 0 =
      algebraMap _ (LocalizedRing p K n den) (denLeadingCoeff p K n den) := by
  rw [localizedUniversal, ← map_wittEval, WittVector.map_coeff]
  rfl

def denUnit [CharP (LocalizedRing p K n den) p] : (WittVector p (LocalizedRing p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (denLeadingCoeff p K n den)).unit)
    (A := evalWittPolynomial p K (localizedUniversal p K n den) den) (by
      rw [universal_den_coeff_zero, IsUnit.unit_spec])

def localizedQuotientFamily [CharP (LocalizedRing p K n den) p] : CoordinateFamily p (α ⊕ β) (LocalizedRing p K n den) :=
  Sum.elim (localizedUniversal p K n den) fun l =>
    ↑(denUnit p K n den)⁻¹ * evalWittPolynomial p K (localizedUniversal p K n den) (num l)

theorem ev_denLeadingCoeff (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p α S) :
    ev K (fun _ : α => n) x (denLeadingCoeff p K n den) = (evalWittPolynomial p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (truncate_wittEval_congr n _ x (truncate_map_ev_genericWitt (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← map_wittEval, WittVector.map_coeff]
  rfl

def localizedLift (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p α S)
    (h : IsUnit ((evalWittPolynomial p K x den).coeff 0)) : LocalizedRing p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (denLeadingCoeff p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, ev_denLeadingCoeff p K n den hn]
    exact h.pow k)

theorem localizedLift_algebraMap (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p α S)
    (h : IsUnit ((evalWittPolynomial p K x den).coeff 0)) (r : WittCoordinatePolynomial K n α) :
    localizedLift p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [localizedLift, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem ev_eq_lift_quotient [CharP (LocalizedRing p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : CoordinateFamily p (α ⊕ β) S) (h : IsUnit ((evalWittPolynomial p K (x ∘ .inl) den).coeff 0))
    (hEvalRel : ∀ l, evalWittPolynomial p K (x ∘ .inl) den * x (.inr l) = evalWittPolynomial p K (x ∘ .inl) (num l))
    (A : WittCoordinatePolynomial K n (α ⊕ β)) :
    ev K _ x A = localizedLift p K n den hn (x ∘ .inl) h (ev K _ (localizedQuotientFamily p K n den num) A) := by
  set ψ := localizedLift p K n den hn (x ∘ .inl) h
  have hTruncateEq : ∀ a, WittVector.truncate n (CoordinateFamily.map ψ.toRingHom (localizedUniversal p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : CoordinateFamily.map ψ.toRingHom (localizedUniversal p K n den) a =
        CoordinateFamily.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (wittVariables p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [CoordinateFamily.map, localizedUniversal, WittVector.map_coeff]
      exact localizedLift_algebraMap p K n den hn _ h _
    rw [e, truncate_map_ev_genericWitt]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (evalWittPolynomial p K (localizedUniversal p K n den) P)) =
      WittVector.truncate n (evalWittPolynomial p K (x ∘ .inl) P) := fun P => by
    rw [map_wittEval]
    exact truncate_wittEval_congr n _ _ hTruncateEq P
  have key : ∀ l, WittVector.truncate n (CoordinateFamily.map ψ.toRingHom (localizedQuotientFamily p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact hTruncateEq a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(denUnit p K n den)⁻¹) *
          WittVector.truncate n (evalWittPolynomial p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(denUnit p K n den) : WittVector p (LocalizedRing p K n den)) =
            evalWittPolynomial p K (localizedUniversal p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : CoordinateFamily.map ψ.toRingHom (localizedQuotientFamily p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(denUnit p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (evalWittPolynomial p K (localizedUniversal p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← hEvalRel l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← ev_map_algHom, ev_eq_of_truncate_eq n x (CoordinateFamily.map ψ.toRingHom (localizedQuotientFamily p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem quotient_family_factors : VanishingAtPolesCriterion := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 hEvalRel hA
  have hu : IsUnit ((evalWittPolynomial p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (LocalizedRing p K n den) :=
    (localizedLift p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (LocalizedRing p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have hEvZero : ev K _ (localizedQuotientFamily p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (denLeadingCoeff p K n den))
      (ev K _ (localizedQuotientFamily p K n den num) A)
    have h1 := congrArg (localizedLift p K n den hn _ hu) hrm
    rw [map_mul, ← ev_eq_lift_quotient p K n den num hn x hu hEvalRel A, hA, zero_mul, localizedLift_algebraMap] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' hXNe hXSpec
  rw [ev_eq_lift_quotient p K n den num hn x' (isUnit_iff_ne_zero.mpr hXNe) hXSpec A, hEvZero, map_zero]

end LocalizedUniversalFamily

open LocalizedUniversalFamily in
theorem localized_universal_holds : LocalizedUniversalFamily := fun _ => quotient_family_factors

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem ev_cleared_denominator {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : CoordinateFamily p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (denominatorFrobeniusPower p K n (β := β) den) =
      (evalWittPolynomial p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [denominatorFrobeniusPower, map_pow]
  congr 1
  have key : ∀ W : WittVector p (WittCoordinatePolynomial K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (WittCoordinatePolynomial K n (α ⊕ β)))) (fun a => wittVariables p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, wittVariables, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem cleared_denominator_bound : ForwardChainVanishingReduction := by
  intro iterRegular iterBound iterExtra N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ hData10 x hx hBounds25
  by_cases h0 : denominatorFrobeniusPower p (PrimeFieldClosure p) n (β := β) den = 0
  · have h := congrArg (ev (PrimeFieldClosure p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [ev_cleared_denominator hn, map_zero] at h
    have hw : evalWittPolynomial p (PrimeFieldClosure p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [evalWittPolynomial, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, hWeightPreserved, hHouseOneLe, hHomogenize, hEvalZero⟩ :=
    (iterRegular p (PrimeFieldClosure p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : ForwardChainVanishingReduction.Data2 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, nPos := hn, derivation_X_recursion := hc, cubeLe := hk',
      denLe := hden, num_le := hnum, deg_le := hρ, tauBounds := hτ, denNeZero := h0, T := T,
      pullCommute := hWeightPreserved, T_one := by rw [hHouseOneLe, mul_one],
      weightBound8 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using hHomogenize ω t₀ δ A ht₀ hω hA,
      transfer_bound2 := fun b A hb hA hV => by simpa [squareThickening, relationSpace] using hEvalZero b A hb hA hV,
      split_gadget_property_all_levels := (iterRegular p (PrimeFieldClosure p) n).2.2.2.1, localData18 := iterBound, generic2 := iterExtra }
  obtain ⟨𝒞, h𝒞⟩ := D.exists_forward_chain hData10
  have hStep : ∀ a ≤ D.len, D.CoverStage 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.forward_chain_vanishing_zero 𝒞 h𝒞
    | succ a ih => exact fun ha => D.forward_chain_vanishing_succ 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.denominator_coeff_zero_eq_zero_of_vanishing 𝒞 h𝒞 (hStep _ le_rfl) x hx hBounds25

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.UniformSelection.WittPolynomialInputs
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily)
open ArithmeticCore.V.Vojta (Bounded2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)
open ArithmeticCore.NumberFields

namespace FilteredQuotientBound

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem evaluated_filtration_mul_le (hL : PeriodRepresentation.weightedSpanLawsStatement) (x : η → WittVector p S) (a b : ℝ) :
    PeriodRepresentation.evalSpace p K n x a * PeriodRepresentation.evalSpace p K n x b ≤ PeriodRepresentation.evalSpace p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem submodule_le_mul_filtration (hL : PeriodRepresentation.weightedSpanLawsStatement) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * PeriodRepresentation.evalSpace p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem weightFiltration_mono {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    positiveFilteredSpan p K n k r ≤ positiveFilteredSpan p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans (by exact_mod_cast h))

private theorem pow_eight_sum_le_pow_twenty {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end FilteredQuotientBound

open FilteredQuotientBound in
theorem filtered_quotient_bound_holds : FilteredQuotientBound := by
  intro hL hRegularBound γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g hgDeg den cof num ρ' hn hP hg hsize hb hBound p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  obtain ⟨t, extraPoint, u, hX, hConditions, hu, ht, hRestSpec, hus, hDs, hBetaBound, -, hInvLe⟩ :=
    period_encoding_witt_span_bound hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, hChainStep, hlast⟩ := hchain S t extraPoint hConditions
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c a)
  let J := PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n y
  let residueSystem := PeriodRepresentation.evalSpace p (PrimeFieldClosure p) n (fun o : Option ι => o.elim extraPoint t) k
  let residueMap := positiveFilteredSpan p (PrimeFieldClosure p) n k fun i => evalParamsVars cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (PrimeFieldClosure p) n _ S y
  have hkLeG : k ≤ g := by omega
  have hkLarge : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := pow_eight_sum_le_pow_twenty hkLeG
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans hkLarge)
  have hgLeK : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans hkLarge)
  have hO : residueSystem ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim extraPoint t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [hRestSpec, ht _]
    simpa using this
  have hρ : ∀ i, evalParamsVars cS t (𝒜.ρ i) = evalWittPolynomial p (PrimeFieldClosure p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [QuotientAndDeterminantSizeBounds.periodWeightedCopyConstruction.eval_witt_polynomial_specialize, hBound (WittVector p S)
      (fun a => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-evalParamsVars cS t (𝒜.ρ i)) * hu
  have hR : residueMap ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => positiveFilteredSpan p (PrimeFieldClosure p) n k r) (funext hρ)).le.trans
      ((span_mul_le hL _ _ u hus k).trans (mul_le_mul' (weightFiltration_mono _ (hkLeG.trans hgLeK)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (PrimeFieldClosure p) S, (C ⊔ residueMap) * residueSystem ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ residueMap) * residueSystem
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((submodule_le_mul_filtration hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (evaluated_filtration_mul_le hL _ _ _)
  have hSubmoduleLe : ∀ C : Submodule (PrimeFieldClosure p) S,
      (C ⊔ residueMap) * residueSystem * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((evaluated_filtration_mul_le hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans hkLarge
  refine ⟨𝒞, h0, fun a ha => ⟨(hChainStep a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, hPWeight, hPBound, hRBound, hqBound, hPR⟩ := period_encoding_remainder_mem_filtration hRegularBound 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' hkLarge S x E hE hnum t extraPoint hX hConditions hDs hInvLe (hgDeg a) q
      ((𝒞 a ⊔ residueMap) * residueSystem) fun f => (hChainStep a ha).2 f hq
    exact ⟨P, R, hPWeight, hPBound, hRBound, sup_le_sup_left (hSubmoduleLe _) _ hqBound, hSubmoduleLe _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end ArithmeticCore.FixedDegree2

end
