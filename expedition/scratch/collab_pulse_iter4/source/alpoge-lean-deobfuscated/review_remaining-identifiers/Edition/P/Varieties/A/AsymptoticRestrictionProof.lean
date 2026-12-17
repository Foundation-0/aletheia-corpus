/- Reading edition
Constructs compatible proportionality factors for the Jacobian
minors from the hypotheses on the core. The factors give a frame
witness for reading off bounds on valuations of derivatives.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.R.ReindexingAndGenericPointBounds
import P.Varieties.H.HomogeneousScalingDeterminants
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.B HomogeneousMatrixScaling GenericPointBounds

theorem hasFrameWitness_of_foundations : CoreFoundations → HasFrameWitness := by
  intro o N n d k R J _ _ _ _ _ _ G x y D ⟨hG, hBasisProp, e, γ, can⟩ ⟨ge, top⟩ fr
  have pt := on hG ge
  have z : ∀ j, aeval x (G j) = 0 := fun j => pt.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨ρ, Δ, h⟩ := det_derivation_ratios_eq_unit_mul pt.1 top fr.dual (M := fun j i => aeval x (pderiv i (G j))) (fun j => by
    have := congrArg (aeval x) (hG j).sum_X_mul_pderiv
    rw [map_nsmul, z, smul_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X, mul_comm]).trans this) fun j a => (chain_of_normal (D a) x (G j)).symm.trans (by rw [z, map_zero])
  have hDetEval : ∀ ι κ, aeval x (jacobianMinor G ι κ) = ρ ι * Δ κ := fun ι κ => (AlgHom.map_det _ _).trans ((h κ).1 ι)
  have ch : ∀ (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) → ∃ (S : Fin n → Fin N) (ι₀ : _) (κ : Fin (N - (n + 1)) → Fin N),
      (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) ∧ O.valuation (aeval ((x l)⁻¹ • x) (jacobianMinor G ι₀ κ)) = 1 ∧ ∀ ι, O.valuation (aeval ((x l)⁻¹ • x) (jacobianMinor G ι κ)) ≤ 1 ∧
        O.valuation (aeval ((x l)⁻¹ • x) (jacobianMinor G ι κ)) = O.valuation (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) *
          O.valuation (DerivationHeights.Frame2.J.map_log_jacobian_det D fun b => x (S b) / x l) := fun O l hAlgMem6 hlPos8 m => by
    have ev : ∀ p : Poly2 N k, ((eval₂ ((algebraMap k R).codRestrict O hAlgMem6) (fun j => ⟨_, m j⟩) p : O) : R) = aeval ((x l)⁻¹ • x) p := fun p =>
      (eval₂_comp_left O.subtype _ _ p).trans (congrArg (eval₂ (algebraMap k R) · p) (_root_.funext fun j => div_eq_inv_mul _ _))
    obtain ⟨S, ι₀, κ, -, u, c⟩ := o.patchData N n 0 0 e d k O J ((algebraMap k R).codRestrict O hAlgMem6) G γ l (fun j => ⟨_, m j⟩) hG can (Subtype.ext (div_self hlPos8))
      fun j => Subtype.ext ((ev _).trans ((aeval_smul_of_isHomogeneous23 (hG j) _ x).trans (by rw [z, mul_zero]; rfl)))
    refine ⟨S, ι₀, κ, c, by rw [← ev]; exact (O.valuation_eq_one_iff _).1 u, fun ι => ⟨by rw [← ev]; exact O.valuation_le_one _, ?_⟩⟩
    obtain ⟨s, t⟩ := (h κ).2 l S hlPos8 c
    have a : aeval ((x l)⁻¹ • x) (jacobianMinor G ι κ) = (x l)⁻¹ ^ ((N - (n + 1)) * (d - 1)) * aeval x (jacobianMinor G ι κ) := det_aeval_smul_eq_pow (fun i j => (hG (ι i)).pderiv) _ x
    have b : O.valuation (Δ κ) = O.valuation (x l ^ (n + 1) * DerivationHeights.Frame2.J.map_log_jacobian_det D fun b => x (S b) / x l) := by
      rw [DerivationHeights.Frame2.J.map_log_jacobian_det, t]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [a, hDetEval, map_mul, map_mul, b, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (by rw [inv_pow]; ring)
  refine ⟨ρ, fun ι ι' κ => by rw [hDetEval, hDetEval, mul_left_comm], ?_, fun m g => ⟨fun hg O l ι hAlgMem6 hlPos8 hLamBound9 => ?_, fun hg O ⟨_, hAlgMem6⟩ => ?_⟩⟩
  · obtain ⟨ι, κ, p, -, q⟩ := hBasisProp R (algebraMap k R) x pt
    exact ⟨ι, fun r => q (by rw [← aeval_def, map_mul, hDetEval, r, zero_mul, mul_zero])⟩
  · obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l hAlgMem6 hlPos8 hLamBound9
    have hFrameEquiv : UniformBounds2.TranscendenceBasisWithDualDerivations (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ emptySumUnitProdFinEquiv n) := by
      have := homogeneousCoefficients_comp_equiv (emptySumUnitProdFinEquiv n) fr
      rwa [show y ∘ emptySumUnitProdFinEquiv n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
    have q := o.baseExport N n d 0 m k k R J Empty Unit (algebraMap k R) G Empty.elim _ Fin.elim0 (fun _ => x) (D ∘ emptySumUnitProdFinEquiv n) g hG (fun _ => pt)
      (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w a => .inr ⟨(), a⟩))) hFrameEquiv
      (taggedIndex_const_one_transfer (emptySumUnitProdFinEquiv n) hg) O hAlgMem6 (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι₀) (fun _ => κ) fun _ => ⟨c, hlPos8, hLamBound9, u⟩
    have q' : O.valuation g ≤ O.valuation (DerivationHeights.Frame2.J.map_log_jacobian_det D fun b => x (S b) / x l) ^ m :=
      q.trans_eq (congrArg (O.valuation · ^ m) (Matrix.det_submatrix_equiv_self (Equiv.punitProd (Fin n)) (Matrix.of fun a b => D a (x (S b) / x l))))
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    exact (mul_le_mul' q' le_rfl).trans (by rw [← mul_pow, mul_comm, ← (v ι).2]; exact pow_le_one' (v ι).1 m)
  · obtain ⟨l, hlPos8, hLamBound9⟩ := hundred_le_lam O pt.1
    obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l hAlgMem6 hlPos8 hLamBound9
    have q := (O.valuation_le_one_iff _).2 (hg O l ι₀ hAlgMem6 hlPos8 hLamBound9)
    refine ⟨fun b => x (S b) / x l, fun b => hLamBound9 _, le_trans (le_of_eq ?_) (mul_le_mul' q le_rfl)⟩
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← (v ι₀).2, u, one_pow, mul_one]

end ProjectiveVarieties2.C
