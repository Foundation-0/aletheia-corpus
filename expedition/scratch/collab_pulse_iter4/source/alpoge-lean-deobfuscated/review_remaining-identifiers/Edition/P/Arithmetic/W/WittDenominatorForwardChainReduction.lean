/- Reading edition
Relates evaluation of the cleared denominator to a Frobenius power of a zeroth Witt
coefficient and combines regularity and weighted span hypotheses for forward chain
vanishing.
-/

import P.Arithmetic.F.ForwardChainVanishingSuccessor
import P.Arithmetic.C.ChainBaseCaseBound
import P.Arithmetic.D.DenominatorVanishingFromChain

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem ev_cleared_denominator {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : CoordinateFamily p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (denominatorFrobeniusPower p K n (β := β) den) =
      (evalWittPolynomial p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [denominatorFrobeniusPower, map_pow]
  congr 1
  have key : ∀ W : WittVector p (UniformCoordPolynomial K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (UniformCoordPolynomial K n (α ⊕ β)))) (fun a => wittVariables p _ K (Sum.inl a))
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

theorem forward_chain_vanishing_reduction : ForwardChainVanishingReduction := by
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
  obtain ⟨T, hWeightPreserved, hTOne, hWeightBound, hEvalZero⟩ :=
    (iterRegular p (PrimeFieldClosure p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : ForwardChainVanishingReduction.Data2 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, bitsBound := hn, derivation_X_recursion := hc, cubeLe := hk',
      denLe := hden, num_le := hnum, deg_le := hρ, tauBounds := hτ, denNeZero := h0, T := T,
      pullCommute := hWeightPreserved, T_one := by rw [hTOne, mul_one],
      weightBound8 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using hWeightBound ω t₀ δ A ht₀ hω hA,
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
