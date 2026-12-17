/- Reading edition
Combines bounded polynomial factorization and representative estimates to find two tuples
whose valuation maxima admit a uniform height comparison for every power.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.P.PolynomialComparisonAndExtensionDegrees
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.EffectiveSectionComparisons.W
open MvPolynomial IntermediateField Set UniformPoints2.PolynomialValuationComparison
open UniformBounds2 (ht)
open BoundContext (maxValuation2)
open UniformPoints2.W (Control E)
theorem pair_comparison_bound_le_ack {b c : ℕ → ℕ} {p q s a : ℕ} (hbLe9 : ∀ s, b s ≤ E p s) (cc : ∀ s, c s ≤ E q s) (e : a = s + s + (s + 2) * s ^ s) :
    Control 7 (q + (p + (1 + 1 + 1 + 1)) + 1 + 1) s ((a + 1) * c (b a) + 1) := by
  have h : Control 7 (0 + 1 + 1 + 1) s a := e ▸ Control.add (Control.add Control.pairSub Control.pairSub) (Control.mul (Control.succ_of_scale_by_q Control.pairSub) (Control.pow Control.pairSub Control.pairSub))
  exact Control.succ_of_scale_by_q (Control.mul (Control.mono (Control.succ_of_scale_by_q h) (by omega)) (Control.map_mem2 (cc _) (Control.map_mem2 (hbLe9 _) (Control.mono h (by omega)))))
theorem vertexProduct (hPrimitiveSpecializations : UniformPoints2.W.primitiveSpecializationsDefinable) (con : UniformPoints2.W.boundedRepresentatives) (hNoether : UniformPoints2.heightNoetherNormalization) (hNormForm : UniformPoints2.normFormDegreeBound) (hChannel2 : UniformPoints2.sharedChannelComparison) (lie : UniformPoints2.chartPlacesAreGauss) (hGauss : UniformPoints2.gaussLemmaStatement) (hNormCoeffs : UniformPoints2.normCoeffsAndDegree) : UniformPoints2.W.boundedVectorComparison := by
  obtain ⟨c₁, k₁, hPrimitiveSpecializations⟩ := hPrimitiveSpecializations
  obtain ⟨c₂, k₂, con⟩ := con
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s = s + s + (s + 2) * s ^ s := ⟨_, fun _ => rfl⟩
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, fun s => Control.mono (pair_comparison_bound_le_ack k₁ k₂ (hf s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac un M hM x x1 top rel U hU
  obtain ⟨n, hn, y, hY, hYAux, hh, int⟩ := hNoether k K (Fin M) x
  have tb := is_transcendence_basis_of_integral_generators hY top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (finrank_le_pow_of_translation_bound tb top hYAux hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, hNLe, hN⟩ := hNormForm k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => gauss_norm_le_of_coeff_le fun α => (valuation_coeff_scaled_monomial_le _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => UniformBounds2.valuation_le_inv_height x O _).trans_eq (by simp)
  replace hNLe : N.totalDegree ≤ f s := hNLe.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using hPrimitiveSpecializations (f s) k _ _ _ N cd hNLe
  choose S Sc hS using fun δ => con (c₁ (f s)) k un (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => exists_fin_range_cover_of_encard_le2 (Sc δ)
  have hAlgIndep : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    hY.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), UniformPowerComparison k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      UniformPowerComparison k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, htEq⟩ := exists_linear_form_expansion_of_mem_pow (hU i).2
    rw [← hμ] at htEq
    obtain ⟨δ, dg⟩ := (hNormCoeffs k K fg _ ac ne _ y tb _).2.1 (linear_form_ne_zero (hU i).1)
    rw [← htEq] at dg ⊢
    obtain ⟨δ', le, h⟩ := exists_factorization_of_extended_degree hAlgIndep (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans hNLe)⟩, r), mutual_power_comparison_of_share_channel hAlgIndep hN (im δ').le
      (fun x x' => hChannel2 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, hijLt, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, hijLt, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact hijLt.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, hijLt, g, fun J => ?_⟩
  obtain ⟨φ, hPhi, h⟩ := hg J
  refine ⟨φ, hPhi, fun O b pd => ?_⟩
  have hGaussPlace := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O hGaussPlace
  rwa [gauss_norm_pow hGauss, gauss_norm_pow hGauss, gauss_norm_linear_form, gauss_norm_linear_form, ← hh O hGaussPlace.1] at this
end UniformPoints2.EffectiveSectionComparisons.W
