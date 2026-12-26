/- Reading edition
Clears denominators of rational vectors, builds left inverses of injective rational
matrices, and combines these to prove bounded integral bases for subdata and bounded
product data.
-/

import P.SpecialPoints.E.EmbeddingTransportAndHeightTransfer

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas
open PureShimura2 PureShimura2.L Matrix Finset PureShimuraBounds2.AlgebraicHeight
open PureShimura2.Top.U hiding Condition
open PureShimura2.W (reindexRat)
variable {F G : Sc} {R n m k : ℕ}
theorem exists_int_vec_eq_smul_rat (x : Vec2 n ℚ) : ∃ (d : ℚ) (z : Vec2 n ℤ), d ≠ 0 ∧ matrixCentralizer z = d • x := by
  obtain ⟨⟨d, p⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z e using h
  exact ⟨d, z, Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero p), funext fun i => (e i).trans (zsmul_eq_mul _ _)⟩
theorem domainActionMatrix (φ : Matrix (Fin n) (Fin m) ℤ) (z : Vec2 m ℤ) : matrixCentralizer (φ *ᵥ z) = φ.map (Int.cast : ℤ → ℚ) *ᵥ matrixCentralizer z :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec φ z i
theorem ad_cast_eq_map_cast (L : LieLattice2 n) (x : Vec2 n ℤ) : ad L ℚ (matrixCentralizer x) = (ad L ℤ x).map (Int.cast : ℤ → ℚ) :=
  Matrix.ext fun _ _ => by
    simp only [ad, matrixCentralizer, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem inj {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {φ : Matrix (Fin n) (Fin m) S} (h : φ.rank = m) :
    LinearMap.ker φ.mulVecLin = ⊥ := by
  have := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← rank, h, Module.finrank_fin_fun] at this
  exact Submodule.finrank_eq_zero.1 (by omega)
theorem exists_int_lift_of_reduction {φ : Matrix (Fin n) (Fin m) ℚ} (h : LinearMap.ker φ.mulVecLin = ⊥) : ∃ ψ : Matrix (Fin m) (Fin n) ℚ, ψ * φ = 1 :=
  (φ.mulVecLin.exists_leftInverse_of_injective h).elim fun ψ e => ⟨LinearMap.toMatrix' ψ, ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e _⟩
theorem branchSelector {φ : Matrix (Fin n) (Fin m) ℚ} {χ : Matrix (Fin n) (Fin k) ℚ} {ψ : Matrix (Fin m) (Fin n) ℚ} (e : ψ * φ = 1)
    (h : ∀ i, ∃ y, φ *ᵥ y = χ *ᵥ Pi.single i 1) :
    φ * (ψ * χ) = χ := ext_of_mulVec_single fun i => (h i).elim fun y q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← q, mulVec_mulVec y, e, one_mulVec]
theorem bounded_subdatum_basis (l : BoundedLinearSystemSolutions F) (h : DominatesIterates F G) (hSignSq : tripleNormLimit F) : BoundedSubdatumBasis G := by
  intro D H R φ y s hMapEq hLogHouse hPathValue hRatSymp e
  have g := h.1
  have b := s.1
  obtain ⟨m, χ, hMCondition, hChiAux, hχ⟩ := ((hSignSq D R _ ⊥ s).2.2.2 hPathValue).2.2.2.2.2
  obtain ⟨ψ, a⟩ := exists_int_lift_of_reduction (inj hMapEq)
  obtain ⟨ω, a'⟩ : ∃ ω : Matrix (Fin m) (Fin D.n) ℚ, ω * χ.map (Int.cast : ℤ → ℚ) = 1 := exists_int_lift_of_reduction (LinearMap.ker_eq_bot'.2 fun x q => by
    obtain ⟨d, z, d0, p⟩ := exists_int_vec_eq_smul_rat x
    obtain rfl := LinearMap.ker_eq_bot'.1 (inj hMCondition) z (funext fun i => Int.cast_eq_zero.1 (congrFun
      ((domainActionMatrix χ z).trans (show _ = (0 : Vec2 _ ℚ) by rw [p, mulVec_smul]; exact smul_eq_zero_of_right d q)) i))
    exact (smul_eq_zero_iff_right d0).1 (p.symm.trans (funext fun _ => Int.cast_zero)))
  have c1 : ∀ i, matrixCentralizer (Pi.single i 1 : Vec2 m ℤ) = Pi.single i 1 := fun i => funext fun j => by simp [matrixCentralizer, Pi.single_apply]
  have f1 : φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = χ.map (Int.cast : ℤ → ℚ) := branchSelector a fun i => by rw [← c1, ← domainActionMatrix]; exact (hχ _).2 ⟨_, rfl⟩
  have f2 : χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = φ := branchSelector a' fun i => by
    obtain ⟨d, z, d0, p⟩ := exists_int_vec_eq_smul_rat (φ *ᵥ Pi.single i 1)
    obtain ⟨w, rfl⟩ := (hχ z).1 ⟨d • Pi.single i 1, (mulVec_smul _ _ _).trans p.symm⟩
    exact ⟨d⁻¹ • matrixCentralizer w, by rw [mulVec_smul, ← domainActionMatrix, p, inv_smul_smul₀ d0]⟩
  have a1 : ψ * χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = 1 := by rw [Matrix.mul_assoc, f2, a]
  have a2 : ω * φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = 1 := by rw [Matrix.mul_assoc, f1, a']
  generalize ψ * χ.map (Int.cast : ℤ → ℚ) = β at f1 a1 a2
  have w : ∀ i, φ *ᵥ β *ᵥ Pi.single i 1 = matrixCentralizer (χ *ᵥ Pi.single i 1) := fun i => by rw [mulVec_mulVec, f1, domainActionMatrix, c1]
  have hAdCoordsIntegral : ∀ i k j, ∃ z : ℤ, (z : ℚ) = ((ω * φ) *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i k j => by
    have q : φ *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1 = matrixCentralizer (ad D.L ℤ (χ *ᵥ Pi.single i 1) *ᵥ χ *ᵥ Pi.single j 1) := by
      rw [IsAdjointIntertwiner.monoElt hLogHouse, w, w, domainActionMatrix (ad _ _ _), ad_cast_eq_map_cast]
    obtain ⟨z, u⟩ := (hχ _).1 ⟨_, q⟩
    exact ⟨z k, by rw [← mulVec_mulVec, q, u, domainActionMatrix, mulVec_mulVec, a', one_mulVec]; rfl⟩
  obtain ⟨L, p, hLStructure, hPCondition, hyPos, -, -⟩ := segre_closed_of_polynomial_maps H a1 a2 hAdCoordsIntegral
  have hMLeR : m ≤ R := (growthRate a').2.trans s.2.1
  have lq : IsAdjointIntertwiner L D.L (φ * β) := IsAdjointIntertwiner.mul (L' := H.L) hLStructure.2.2.1 hLogHouse
  have lc : IsAdjointIntertwiner L D.L (hqMem3 ℂ (φ * β)) := lq.splitting_map ℂ
  have sc : Condition (F R) (hqMem3 ℂ (φ * β)) := by rw [f1]; exact (hChiAux.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ)
  have nR : Fintype.card (Fin D.n) ≤ F^[2] R := card_fin_le_of_le (s.2.1.trans (up g R 0 2))
  have u : ∀ w w', IsIrreducibleClosed (F R) w' → hqMem3 ℂ (φ * β) * ad L ℂ w = ad D.L ℂ w' * hqMem3 ℂ (φ * β) → Condition (F^[4] R) (ad L ℂ w) := fun w w' o q i j =>
    bounded_of_injective_mulVec (F := F) l (large_growth_iterate g b 3) (hMLeR.trans (up g R 0 3)) (x := (ad L ℂ w · j)) (Function.LeftInverse.injective (g := (hqMem3 ℂ ω).mulVec) fun z => by
      rw [mulVec_mulVec, ← castMatrix_mul6, f1, a', castMatrix_one4, one_mulVec]) (sc.mono (up g R 1 3)) (fun t => (congrArg (flagWeightsSatisfy _) (congrFun (congrFun q t) j)).mpr
        (matrix_height_bound_mul (F := F) g (large_growth_iterate g b 2) nR (matrix_height_bound_ad (F := F) g (s.mono (self_le_ground g R)) o) (sc.mono (up g R 1 2)) t j)) i
  have sl : BoxRow (F^[4] R) L := ⟨large_growth_iterate g b _, hMLeR.trans (up g R 0 4), fun i k j => abs_int_le_height (bound_of_injective_map (Int.castRingHom ℂ) Int.cast_injective (by
    simpa [ad, Pi.single_apply] using u (Pi.single i 1) _ (by rw [mulVec_single_one]; exact fun t => sc t i) (lc _) k j))⟩
  have r : hqMem3 ℝ (φ * β) * ad L ℝ (realMatrix (ω * φ) *ᵥ H.y₀) = ad D.L ℝ y * hqMem3 ℝ (φ * β) := by
    rw [ad_sub, Matrix.sub_mul, sub_eq_zero] at e
    rw [lq.splitting_map ℝ, castMatrix_mul6, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * hqMem3 ℝ β) ((congrArg (fun v => ad D.L ℝ (hqMem3 ℝ φ *ᵥ v) * hqMem3 ℝ φ) hyPos).trans e.symm)
  have r' : hqMem3 ℂ (φ * β) * ad L ℂ (permutationTags (realMatrix (ω * φ) *ᵥ H.y₀)) = ad D.L ℂ (permutationTags y) * hqMem3 ℂ (φ * β) := by
    rw [ad_complexify, ad_complexify, show hqMem3 ℂ (φ * β) = (hqMem3 ℝ (φ * β)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [hqMem3]]
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map Complex.ofRealHom) r).trans Matrix.map_mul)
  have hTransformedPoint : IsIrreducibleClosed (G R) (permutationTags (realMatrix (ω * φ) *ᵥ H.y₀)) := (coords_bounded_of_ad_bounded l sl p (u _ _ (IsIrreducibleClosed.mono (self_le_ground g R) fun t => height_bound_map Complex.ofRealHom (hRatSymp t)) r')).mono
    (h.iterate_le_dominating_scale R 5)
  have sd : isBoundedDatum ⟨m, L, _, p⟩ (G R) := bounded_datum_iff_lattice_and_point.2 ⟨sl.mono (h.iterate_le_dominating_scale R 4), fun i => bound_of_injective_map Complex.ofRealHom Complex.ofReal_injective (hTransformedPoint i)⟩
  exact ⟨⟨m, L, _, p⟩, β, ω * φ, χ, hLStructure, hPCondition, a1, a2, hyPos, sd, hChiAux.mono (h.iterate_le_dominating_scale R 1), f1.symm, hχ⟩
theorem bounded_product_datum (h : DominatesIterates F G) : BoundedProductDatum G := by
  intro R m H b hm s
  have g := h.1
  obtain ⟨D, ι, π, d⟩ := exists_product_datum H
  let e := (finSigmaFinEquiv (n := fun j => (H j).n)).symm
  obtain ⟨β, β', e1, e2⟩ : ∃ (β : Matrix _ _ ℚ) (β' : Matrix _ _ ℚ), (∀ x a, β x a = ι (e a).1 x (e a).2) ∧ ∀ a x, β' a x = π (e a).1 (e a).2 x :=
    ⟨of _, of _, fun _ _ => rfl, fun _ _ => rfl⟩
  have o : ∀ i j k l, (π i * ι j) k l = if (⟨i, k⟩ : Σ j, Fin (H j).n) = ⟨j, l⟩ then 1 else 0 := fun i j k l => by
    obtain rfl | q := eq_or_ne j i
    · simp [(d.scaleChain j).one, one_apply]
    · rw [d.kernel_iff_of_simple_factors i j q, if_neg fun u => q (congrArg Sigma.fst u).symm]; rfl
  have a : β * β' = 1 := d.sum ▸ Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, Matrix.sum_apply]
    exact (e.sum_comp fun p => ι p.1 x p.2 * π p.1 p.2 y).trans (Fintype.sum_sigma _)
  have a' : β' * β = 1 := Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, one_apply, ← e.injective.eq_iff]; exact o _ _ _ _
  have z : ∀ P : ℚ → Prop, P 0 → P 1 → ∀ j x k, P ((β' * ι j) x k) ∧ P ((π j * β) k x) := fun P p q j x k => by
    simp only [mul_apply, e1, e2]
    constructor <;> rw [← mul_apply, o] <;> split_ifs <;> assumption
  have c : ∀ i k j, (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k =
      (β' * ι (e i).1 * ((H (e i).1).L.c (e i).2).map (Int.cast : ℤ → ℚ) * (π (e i).1 * β) : Matrix _ _ ℚ) k j := fun i k j => by
    rw [show β *ᵥ Pi.single i 1 = ι (e i).1 *ᵥ Pi.single (e i).2 1 from funext fun x => by simp [e1], (d.scaleChain _).inc,
      show ad (H (e i).1).L ℚ (Pi.single (e i).2 1) = ((H (e i).1).L.c (e i).2).map Int.cast by simp [ad, Pi.single_apply],
      mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [Matrix.mul_assoc]; rfl
  have hIntRange := z (· ∈ (Int.castRingHom ℚ).range) (zero_mem _) (one_mem _)
  have hRProperty := z (flagWeightsSatisfy R) (bounded_zero3 (b2 b)) (height_bound_one b)
  obtain ⟨L, p, -, -, y, t, hc⟩ := segre_closed_of_polynomial_maps D a a' fun i k j => by
    rw [c, mul_apply]
    refine (Int.castRingHom ℚ).mem_range.1 (sum_mem fun u _ => mul_mem ?_ (hIntRange _ _ _).2)
    rw [mul_apply]
    exact sum_mem fun v _ => mul_mem (hIntRange _ _ _).1 ((Int.castRingHom ℚ).mem_range_self _)
  refine ⟨⟨_, L, _, p⟩, fun j => β' * ι j, fun j => π j * β, ⟨fun j => ⟨?_, fun x => ?_, t.consequence_of_common_and_shared.mul (d.scaleChain j).consequence_of_common_and_shared⟩, ?_, fun i j q => ?_,
    fun j => ?_⟩, bounded_datum_mono (h.iterate_le_dominating_scale R 2) (bounded_datum_iff_lattice_and_point.2 ⟨⟨large_growth_iterate g b _, ?_, fun i k j => queryKey ((hc i k j).trans (c i k j)) ?_⟩, fun i => ?_⟩),
    fun j => ⟨fun x k => alg_bound_mono (hRProperty j x k).1 (h.iterate_le_dominating_scale R 0), fun k x => alg_bound_mono (hRProperty j x k).2 (h.iterate_le_dominating_scale R 0)⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, (d.scaleChain j).one]
  · simp only [← mulVec_mulVec, t.inc, (d.scaleChain j).inc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, d.sum, Matrix.one_mul, Matrix.mul_one, a']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, d.kernel_iff_of_simple_factors i j q]
  · exact (congrArg (· *ᵥ _) (castMatrix_mul6 (R := ℝ) _ _)).trans ((mulVec_mulVec _ _ _).symm.trans ((congrArg _ y).trans (d.hyPos j)))
  · exact (Finset.sum_le_card_nsmul _ _ R fun j _ => (s j).2.1.1).trans ((val_prod_le_add (card_fin_le_of_le hm) le_rfl).trans ((tensor_pow_iterate_le_growth g b (k := 1)).trans (up g R 1 2)))
  · exact matrix_height_bound_mul (F := F) g (exists_model_with_given_periods g b) (card_fin_le_of_le ((s _).2.1.1.trans (self_le_ground g R))) (matrix_height_bound_mul g b (card_fin_le_of_le (s _).2.1.1) (fun x k => (hRProperty _ x k).1)
      fun u v => of_int_cast_abs_le ((s _).2.1.2 _ u v) (b2 b)) (fun k x => alg_bound_mono (hRProperty _ x k).2 (self_le_ground g R)) k j
  · have : (realMatrix β' *ᵥ D.y₀) i = (H (e i).1).y₀ (e i).2 := by
      rw [← d.hyPos (e i).1]; simp only [mulVec, dotProduct, realMatrix, map_apply, e2]
    exact (congrArg (flagWeightsSatisfy _) this).mpr (alg_bound_mono ((bounded_datum_iff_lattice_and_point.1 (s _)).2 _) (up g R 0 2))
end PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas
