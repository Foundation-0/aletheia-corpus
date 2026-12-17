/- Reading edition
Collects auxiliary facts showing torus matrices fix Cartan vectors, products of unit
powers evaluate as exponentiated dot products, small integers stay nonzero modulo p, and
residues respect Frobenius.
-/

import P.PureShimura.L.LocalEmbeddingAndTorusDescent
import P.PureShimura.G.GaloisPermutationOfRootVectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A LatticeModel LatticeModel.K LatticeModel.A Complex IsLocalRing
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt IsBoundedIsogeny)
variable {D : Datum2} {l p : ℕ} {𝔱 T : RationalSubspace D.n} {H : WeightedLieData D.n l} {P : SquareMatrix D.n ℂ} {k : Fin D.n} {θ : SquareMatrix D.n ℚ}

theorem toVec_translate_eq_mulVec (x) : permutationTags (normProduct.translateWitt θ x) = ratMatrixToComplex θ *ᵥ permutationTags x := funext fun i => by simp [ratMatrixToComplex, normProduct.translateWitt, permutationTags, mulVec, dotProduct]
theorem torus_fixes_cartan {u x} (h : x ∈ zeroWeightSpace H) : torusElement2 H u *ᵥ x = x := funext fun i => by
  by_cases e : H.wt i = 0
  · simp [torusElement2, mulVec_diagonal, e, SecondAuxIndex.selectCoordinateBlock_zero]
  · simp [torusElement2, mulVec_diagonal, h i e]
theorem ratCast_matrix_injective {n} : Function.Injective (ratMatrixToComplex (n := n)) := Matrix.map_injective Rat.cast_injective
theorem select_block_prod_pow {R ι : Type} [CommRing R] (s : Finset ι) (ζ : ι → Rˣ) (ν : ι → Fin l → ℤ) (w) :
    selectCoordinateBlock (fun k => ∏ o ∈ s, ζ o ^ ν o k) w = ∏ o ∈ s, ζ o ^ (w ⬝ᵥ ν o) := by
  simp only [selectCoordinateBlock, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun o _ => SecondAuxIndex.selectCoordinateBlock_zpow (ν o) w (ζ o))
theorem termModel.exceptionRateNNReal {s op m ν h u weight17} (d : termModel D 𝔱 H P) (r : CommutingSl2Family H s op m ν h) (hbMem : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, UniformPowerComparison P σ a k)
    (f : H.wt k ≠ 0) (hT : degreeBlock T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ basisVec3 o ∨ v = P *ᵥ basisVec3 (op o)})
    (a : ratMatrixToComplex θ * P = P * torusElement2 H u) (z : ∀ a σ, UniformPowerComparison P σ a k → H.wt a ⬝ᵥ weight17 = 0)
    (b : ∀ w, (∀ (σ : IsIntegralAutomorph) V, IsWeightVector H H (P⁻¹ * P.map σ) V → (w ᵥ* V) ⬝ᵥ weight17 = 0) → selectCoordinateBlock u w = 1) :
    selectCoordinateBlock u (H.wt k) = 1 ∧ (∀ g ∈ U H ⊤ {v | ∃ a σ, UniformPowerComparison P σ a k ∧ H.wt a = v}, Commute (torusElement2 H u) g) ∧ (∀ x ∈ D.subspaceSlice T D.y₀, normProduct.translateWitt θ x = x) ∧
      ∀ r M α, normProduct.IsAdmissibleIsogeny D r M T α → Commute α θ := by
  have hOrthogonal : ∀ (σ : IsIntegralAutomorph) V, IsWeightVector H H (P⁻¹ * P.map σ) V → ∀ a τ, UniformPowerComparison P τ a k → H.wt a ⬝ᵥ V *ᵥ weight17 = 0 := fun σ V w a τ e => by
    obtain ⟨j, c⟩ := (d.sj σ).row a
    rw [← w.weight_dot_eq_of_entry_ne_zero c, z j _ (d.comparison_entry_trans (d.comparison_entry_symm c ((d.sj σ).weight_ne_zero_of_entry_ne_zero c ((d.sj τ).weight_ne_zero_of_entry e f))) e f)]
  have hValuationOne : ∀ a, (∃ τ, UniformPowerComparison P τ a k) → selectCoordinateBlock u (H.wt a) = 1 := fun a ⟨τ, e⟩ => b _ fun σ V w => by rw [← dotProduct_mulVec, hOrthogonal σ V w a τ e]
  have sp : ∀ W : Submodule ℂ (Vec2 D.n ℂ), (∀ x ∈ zeroWeightSpace H, P *ᵥ x ∈ W) → (∀ a, (∃ τ, UniformPowerComparison P τ a k) → P *ᵥ basisVec3 a ∈ W) → degreeBlock T ≤ W := fun W c e =>
    hT ▸ Submodule.span_le.2 (by
      rintro _ ⟨o, u, rfl | rfl | rfl⟩
      exacts [c _ (r.co o).1, e _ ((hbMem _).1 ⟨o, u, .inl rfl⟩), e _ ((hbMem _).1 ⟨o, u, .inr rfl⟩)])
  have fx : ∀ x ∈ zeroWeightSpace H, ratMatrixToComplex θ *ᵥ P *ᵥ x = P *ᵥ x := fun x c => by rw [mulVec_mulVec, a, ← mulVec_mulVec, torus_fixes_cartan c]
  refine ⟨hValuationOne k ⟨_, d.comparison_diag_of_fixed (σ := .refl ℂ) rfl⟩, fun g => SecondAuxIndex.unipotent_induction (Commute.one_right _) (fun i _ ⟨c, τ, e, v⟩ x _ => ?_) fun _ _ => Commute.mul_right,
    fun x c => ofReal_injective2 ?_, fun _ _ α ⟨⟨j, hk⟩, _, _, c⟩ => ratCast_matrix_injective ?_⟩
  · exact (SecondAuxIndex.torus_mul_root_elt u i x).trans (by rw [← v, hValuationOne c ⟨τ, e⟩, Units.val_one, one_mul])
  · have := sp (LinearMap.eqLocus (ratMatrixToComplex θ).mulVecLin LinearMap.id) fx (fun a' e => show ratMatrixToComplex θ *ᵥ _ = P *ᵥ _ by
      rw [mulVec_mulVec, a, ← mulVec_mulVec, torusElement2, SecondAuxIndex.diagonal_mulVec_single2, hValuationOne a' e, Units.val_one, one_smul]) (M.mem_degreeBlock c.2)
    have t := fx _ (d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock d.hundred_le_lam.1.2.2))
    rw [d.mulVec_inv_mulVec] at t
    rw [show permutationTags (x - D.y₀) = permutationTags x - permutationTags D.y₀ from funext fun i => ofReal_sub _ _] at this
    rw [toVec_translate_eq_mulVec, ← sub_left_inj (a := permutationTags D.y₀)]
    exact (by rw [mulVec_sub, t] : _ = ratMatrixToComplex θ *ᵥ (permutationTags x - permutationTags D.y₀)).trans this
  · have k : P⁻¹ * (ratMatrixToComplex α * P) * torusElement2 H u = torusElement2 H u * (P⁻¹ * (ratMatrixToComplex α * P)) := mul_diagonal_comm_iff.2 fun i j e => by
      rw [← sub_add_cancel (H.wt i) (H.wt j), SecondAuxIndex.selectCoordinateBlock_add, b (H.wt i - H.wt j) fun σ V w => ?_, one_mul]
      obtain ⟨y, co⟩ := exists_coweight_vector d.σ (V *ᵥ weight17)
      have t := sp (LinearMap.ker (B D.L (P *ᵥ y))) (fun x c => show B D.L _ _ = 0 by rw [← d.rational_period_map, cartan_bracket_eq_zero d.σ co.1 c, mulVec_zero])
        fun a ⟨τ, e⟩ => show B D.L _ _ = 0 by rw [← d.rational_period_map, bracket_cartan_basis co.1, co.2, hOrthogonal σ V w a τ e, Int.cast_zero, zero_smul, mulVec_zero]
      have t2 : ratMatrixToComplex α *ᵥ P *ᵥ y = P *ᵥ y := M.degreeBlock_le2 (𝔱 := LinearMap.eqLocus α.mulVecLin LinearMap.id)
        (W := LinearMap.eqLocus (ratMatrixToComplex α).mulVecLin LinearMap.id) (fun t b =>
          funext fun i => ((Rat.castHom ℂ).map_mulVec α t i).symm.trans (congrArg _ (congrFun b i))) (mem_rationalSpan_iff_forall_functional.2 fun φ => c _ fun x v => by
            rw [ad_mul_vec_antisymm, ← M.comp_mulVec_map2, ← LT.ad_ratToComplex, ← bracket_apply, bracket_antisymm, show B D.L _ _ = 0 from t (M.complexify_mem_span v), neg_zero]
            exact funext fun _ => neg_eq_zero.2 (map_zero φ))
      have hEval := bracket_morphism_iff_ad.1 ((d.rational_period_map.inv2 d.r).mul ((rational_period_map_of_height hk).mul d.rational_period_map)) y
      rw [← mulVec_mulVec, ← mulVec_mulVec, t2, d.affineLineGrading, ad_eq_diagonal_of_cartan co.1] at hEval
      have := mul_diagonal_comm_iff.1 hEval i j e
      rw [← dotProduct_mulVec, sub_dotProduct, sub_eq_zero]
      exact Int.cast_injective (((co.2 i).symm.trans this.symm).trans (co.2 j))
    have e : ratMatrixToComplex θ = P * torusElement2 H u * P⁻¹ := by rw [← a, mul_assoc, d.r, mul_one]
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, e]
    linear_combination (norm := noncomm_ring) P * k * P⁻¹ - d.r * ratMatrixToComplex α * P * torusElement2 H u * P⁻¹ + P * torusElement2 H u * P⁻¹ * ratMatrixToComplex α * d.r

theorem int_cast_ne_zero_of_lt_prime {F : Type} [Field F] (h : p.Prime) (z : (p : F) = 0) {m : ℤ} (a : m ≠ 0) (b : m.natAbs < p) : (m : F) ≠ 0 := fun e => by
  obtain ⟨x, y, t⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 a) b h) : IsCoprime (p : ℤ) m).map
    (Int.castRingHom F)
  simp [z, e] at t
theorem exists_two_pow_dot_ne_one {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) : ∃ ν c, ∀ i, v i ≠ 0 → ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 →
    (2 : F) ^ (v i ⬝ᵥ ν) ≠ 1 := by
  obtain ⟨ν, h⟩ := FiniteGrowthAlgebra.gen (fun i : {i // v i ≠ 0} => v i.1) fun i => i.2
  obtain ⟨c, g⟩ := Finite.exists_le fun i => ((2 : ℤ) ^ (v i ⬝ᵥ ν).natAbs - 1).natAbs
  refine ⟨ν, c, fun i a F _ p b d z e => int_cast_ne_zero_of_lt_prime b z (sub_ne_zero.2 (one_lt_pow₀ one_lt_two (Int.natAbs_ne_zero.2 (h ⟨i, a⟩))).ne') ((g i).trans_lt d) ?_⟩
  rcases (v i ⬝ᵥ ν).natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e
variable (w : boundedFiberWitnesses) (e : Loc p)
include w
theorem residue_eq_zero_iff10 {a : e.W} : residue e.W a = 0 ↔ (p : e.W) ∣ a := by
  rw [residue_eq_zero_iff, ← eq_maximalIdeal (exists_rat_point_near w e).2.2.1]; exact Ideal.mem_span_singleton
theorem residue_eq_iff_dvd_sub {a b : e.W} : residue e.W a = residue e.W b ↔ (p : e.W) ∣ a - b := by rw [← residue_eq_zero_iff10 w, map_sub, sub_eq_zero]
theorem residue_frobenius_congr {a b : e.W} (h : residue e.W a = residue e.W b) : residue e.W (e.frobeniusOnValuationRing a) = residue e.W (e.frobeniusOnValuationRing b) :=
  (residue_eq_iff_dvd_sub w e).2 (map_sub e.frobeniusOnValuationRing a b ▸ p_dvd_map_of_p_dvd e.frobeniusOnValuationRing ((residue_eq_iff_dvd_sub w e).1 h))
theorem prime_cast_residue_eq_zero : (p : ResidueField e.W) = 0 := (map_natCast (residue e.W) p).symm.trans ((residue_eq_zero_iff10 w e).2 dvd_rfl)
theorem exists_cayley_transform_unit (k : LocalRingLiftAxioms) (l : 2 < p) (t : e.Wˣ) (η : ℤˣ) (a : e.frobeniusOnValuationRing t = (t ^ (η : ℤ)).1) (b : residue e.W t ^ 4 ≠ 1) : ∃ d, e.frobeniusOnValuationRing d = d ∧
    ∀ d' s, e.frobeniusOnValuationRing d' = d' → residue e.W d' = residue e.W d → s ^ 2 = toComplex2 e d' → ∃ (z ζ : e.Wˣ) (ε : ℤˣ), toComplex2 e z = s ∧
      toComplex2 e ζ = (1 + s) / (1 - s) ∧ residue e.W ζ = residue e.W t ^ (ε : ℤ) ∧ e.frobeniusOnValuationRing ζ = (ζ ^ (η : ℤ)).1 := by
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using int_cast_ne_zero_of_lt_prime e.v.hp.1 (prime_cast_residue_eq_zero w e) two_ne_zero l
  have t0 := (t.isUnit.map (residue e.W)).ne_zero
  have t1 : residue e.W t - 1 ≠ 0 := fun z => b (by rw [sub_eq_zero.1 z, one_pow])
  have t2 : residue e.W t + 1 ≠ 0 := fun z => b (by rw [eq_neg_of_add_eq_zero_left z]; norm_num)
  obtain ⟨c, hc⟩ := (residue_ne_zero_iff_isUnit (t.1 + 1)).1 (by simpa using t2)
  have s1 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ ((t - 1) * c⁻¹.1) = (φ t - 1) / (φ t + 1) := fun φ => by simp [hc, div_eq_mul_inv]
  have s2 : e.frobeniusOnValuationRing ((t - 1) * c⁻¹.1) = (η : ℤ) * ((t - 1) * c⁻¹.1) := embedding_injective3 e ((s1 ((toComplex2 e).comp e.frobeniusOnValuationRing)).trans (by
    have u0 := (t.isUnit.map (toComplex2 e)).ne_zero
    have u1 : toComplex2 e t + 1 ≠ 0 := by simpa [hc] using (c.isUnit.map (toComplex2 e)).ne_zero
    have hDenomNe : 1 + toComplex2 e t ≠ 0 := add_comm _ (1 : ℂ) ▸ u1
    rw [map_mul, s1, RingHom.comp_apply, a]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    field_simp; ring))
  have hResidue := s1 (residue e.W)
  generalize (t - 1) * c⁻¹.1 = s₀ at *
  have hEtaSq : ((η : ℤ) : e.W) ^ 2 = 1 := by rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  refine ⟨s₀ ^ 2, by rw [map_pow, s2, mul_pow, hEtaSq, one_mul], fun d' s f g h => ?_⟩
  obtain ⟨z, rfl, o⟩ := (k.2 p e l).2.1 s₀ d' s ((residue_ne_zero_iff_isUnit _).1 (hResidue ▸ div_ne_zero t1 t2)) ((residue_eq_iff_dvd_sub w e).1 g) h
  obtain ⟨ε, o⟩ : ∃ ε : ℤˣ, residue e.W z = residue e.W ((ε : ℤ) * s₀) := o.elim (fun o => ⟨1, (residue_eq_iff_dvd_sub w e).2 (by simpa using o)⟩)
    fun o => ⟨-1, (residue_eq_iff_dvd_sub w e).2 (by simpa using o)⟩
  have hMapEq := residue_frobenius_congr w e o
  rw [map_mul e.frobeniusOnValuationRing, s2, map_intCast, mul_left_comm, map_mul, ← o, map_intCast] at hMapEq
  rw [map_mul, hResidue, map_intCast] at o
  have n : residue e.W z ≠ 0 ∧ 1 + residue e.W z ≠ 0 ∧ 1 - residue e.W z ≠ 0 ∧
      (1 + residue e.W z) / (1 - residue e.W z) = residue e.W t ^ (ε : ℤ) := by
    have hOnePlusRatio : 1 + (residue e.W t - 1) / (residue e.W t + 1) = 2 * residue e.W t / (residue e.W t + 1) := by field_simp; ring
    have hOneMinusRatio : 1 - (residue e.W t - 1) / (residue e.W t + 1) = 2 / (residue e.W t + 1) := by field_simp; ring
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [o, hOnePlusRatio, hOneMinusRatio, ← sub_eq_add_neg, two, t0, t1, t2] <;> field_simp
  obtain ⟨z, rfl⟩ := (residue_ne_zero_iff_isUnit z).1 n.1
  obtain ⟨x, hx⟩ := (residue_ne_zero_iff_isUnit (1 + z.1)).1 (by simpa using n.2.1)
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit (1 - z.1)).1 (by simpa using n.2.2.1)
  have hRatioFormula : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ (x * y⁻¹).1 = (1 + φ z) / (1 - φ z) := fun φ => by simp [hx, hy, div_eq_mul_inv]
  have hInvolution : e.frobeniusOnValuationRing z = (η : ℤ) * z := (sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [mul_pow, hEtaSq, one_mul, ← map_pow, embedding_injective3 e ((map_pow _ _ _).trans h), f])).resolve_right fun q => by
      rw [q, map_neg, map_mul, map_intCast, neg_eq_iff_add_eq_zero, ← two_mul] at hMapEq
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [two, n.1] at hMapEq
  refine ⟨z, x * y⁻¹, ε, rfl, hRatioFormula _, (hRatioFormula _).trans n.2.2.2, embedding_injective3 e ((hRatioFormula ((toComplex2 e).comp e.frobeniusOnValuationRing)).trans ?_)⟩
  rw [RingHom.comp_apply, hInvolution]
  rcases Int.units_eq_one_or η with rfl | rfl
  · simpa using (hRatioFormula (toComplex2 e)).symm
  · simp [hx, hy, div_eq_mul_inv, sub_eq_add_neg]

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
