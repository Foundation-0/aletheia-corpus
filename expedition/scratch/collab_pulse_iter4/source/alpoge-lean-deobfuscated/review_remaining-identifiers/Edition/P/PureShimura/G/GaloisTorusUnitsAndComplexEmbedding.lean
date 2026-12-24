/- Reading edition
Relates p-adic local data to complex numbers through an injective embedding, deriving
localization and rational matrix statements from counting and Galois fixedness hypotheses.
-/

import P.PureShimura.T.TermModelAndLocalLiftHypotheses
import P.PureShimura.M.MatrixCongruenceModPrimePower
import P.PureShimura.P.PadicFrobeniusAuxiliaryAlgebra
import P.PureShimura.P.PadicEmbeddingIntoValuationRing
import P.PureShimura.I.IntegralCastsAndPeriodPullback
import P.PureShimura.S.StructureMatrixOrbitFiniteness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits coordDiff
open Transfer4 (WeightedLieData)
open FiniteGrowthAlgebra.SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt)
open LT.A (IsIntegralAutomorph)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem span_eq_maximalIdeal (w : boundedFiberWitnesses) (e : Loc p) : pIdeal p e.W = IsLocalRing.maximalIdeal e.W := by
  obtain ⟨-, h, d⟩ := (w.2 p e).1
  exact (congrArg (fun a => Ideal.span {a}) (Subtype.ext e.hϖ.symm)).trans d.symm
theorem supportFiltration (w : boundedFiberWitnesses) (e : Loc p) : PadicValuationEmbedding p e.ι := by
  obtain ⟨-, P, -, -, -, -, r, -⟩ := w.2 p e
  have loc : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a u => by
    obtain ⟨y, hy⟩ := u.exists_right_inv
    have t : (a.1.1 : ℂ) * y = 1 := congrArg Subtype.val hy
    exact .of_mul_eq_one ⟨a.1⁻¹, show (a.1.1 : ℂ)⁻¹ ∈ e.w.V from (inv_eq_of_mul_eq_one_right t).symm ▸ y.2⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => left_ne_zero_of_mul_eq_one t (congrArg Subtype.val z)))
  refine ⟨e.v.hp.1, P.2, fun a => ?_, loc, fun x => (r x).imp fun a h u => ?_, fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · exact Ideal.mem_span_singleton.symm.trans ((SetLike.ext_iff.1 (span_eq_maximalIdeal w e) a).trans (not_congr ⟨fun u => u.map e.ι, loc a⟩))
  · obtain ⟨y, hy⟩ := u.exists_right_inv
    have := (e.v.ν.map_mul _ _).symm.trans ((congrArg (fun z : e.w.V => e.v.ν z.1) hy).trans e.v.ν.map_one)
    exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.hMemIff14 _).1 y.2)).ne this
theorem localization_statement_of_count_bound (w : boundedFiberWitnesses) : LocalRingLiftAxioms := ⟨fun _ h => (algebraic_mem_range_of_large_prime h).imp fun _ h p e o => h p _ _ _ (supportFiltration w e) o, fun p e o =>
  ⟨fun x k f => exists_int_congr_of_frobenius_fixed e.v.hp.1 (w.2 p e).2.1.1 (w.2 p e).2.2.2.1 (.id _) (span_eq_maximalIdeal w e ▸ inferInstance : (pIdeal p e.W).IsPrime) k x
    (by rw [f, sub_self]; exact dvd_zero _), fun _ _ _ => (supportFiltration w e).exists_sqrt_lift o, (supportFiltration w e).zeta (w.2 p e).2.2.2.1⟩⟩

theorem embed2 (a2 : Siegel2.F.GaloisTransitivity) {g : SquareMatrix n ℂ} (h : ∀ σ : IsIntegralAutomorph, g.map σ = g) : ∃ θ, ratMatrixToComplex θ = g := by
  choose θ t using fun i j => LT.A.rational_of_galois_fixed a2 fun σ => congrFun₂ (h σ) i j
  exact ⟨of θ, Matrix.ext t⟩
theorem of_map_injective6 {L : LieLattice2 n} {g : SquareMatrix n A} (τ : A →+* B) (i : Function.Injective τ) (h : PureShimura2.L.harm L (g.map τ)) : PureShimura2.L.harm L g := fun x => by
  have a : ∀ v, (ad L A v).map τ = ad L B (τ ∘ v) := fun v => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply]
  exact Matrix.map_injective i (show (g * _).map τ = (_ * g).map τ by rw [Matrix.map_mul, Matrix.map_mul, a, a, h, map_mulVec_comp3])
theorem rational_matrix_statement_of_galois (a2 : Siegel2.F.GaloisTransitivity) : IntegralFixedMatrixDescends := fun D p v g g' y hy hp hm e fx gy hV => by
  have t : ∀ θ θ' : SquareMatrix D.n ℚ, L.harm D.L (ratMatrixToComplex θ) → θ * θ' = 1 → ratMatrixToComplex θ *ᵥ permutationTags y = permutationTags y → D.Hom D θ ∧ translateWitt θ y = y := fun θ θ' a b c => by
    have q : (θ.map (Rat.castHom ℝ)).map Complex.ofRealHom = ratMatrixToComplex θ := Matrix.ext fun _ _ => Complex.ofReal_ratCast _
    have f : translateWitt θ y = y := funext fun i => Complex.ofReal_injective
      (congrFun ((L.complexify_mulVec2 _ y).trans ((congrArg (· *ᵥ permutationTags y) q).trans c)) i)
    exact ⟨⟨of_map_injective6 (Rat.castHom ℂ) Rat.cast_injective a, fun x hx => R.mulVec_mem_domain_of_translate (g' := θ'.map (Rat.castHom ℝ))
      (of_map_injective6 Complex.ofRealHom Complex.ofReal_injective (q ▸ a)) ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by
        rw [b]; exact Matrix.map_one _ (map_zero _) (map_one _))) (connectedComponentIn_subset _ _ hy) (Set.mem_of_eq_of_mem f hy)
      ((connectedComponentIn_eq hy).le hx)⟩, f⟩
  obtain ⟨θ', rfl⟩ := embed2 a2 (g := g') fun σ => right_inv_eq_right_inv (A := g) (by
    rw [← fx σ, ← Matrix.map_mul, e]; exact Matrix.map_one _ (map_zero σ) (map_one σ)) e
  obtain ⟨θ, rfl⟩ := embed2 a2 fx
  have e' : θ * θ' = 1 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((Matrix.map_mul (f := Rat.castHom ℂ)).trans
    (e.trans (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have c : (∏ s : Fin D.n × Fin D.n, (θ s.1 s.2).den * (θ' s.2 s.1).den).Coprime p :=
    .prod_left fun s _ => (rat_den_coprime_of_mem hp v.lt (hV _ _).1).mul_left (rat_den_coprime_of_mem hp v.lt (hV _ _).2)
  have hDenMulEqOne : ∀ (q : ℚ) (d : ℕ), q.den ∣ d → (d * q).den = 1 := fun q d ⟨r, h⟩ => by
    rw [show d * q = (r * q.num : ℤ) by rw [h]; push_cast; rw [← q.mul_den_eq_num]; ring, Rat.den_intCast]
  have hDenPairDvdProd := fun i j => Finset.dvd_prod_of_mem (fun s : Fin D.n × Fin D.n => (θ s.1 s.2).den * (θ' s.2 s.1).den)
    (Finset.mem_univ (i, j))
  exact ⟨θ, rfl, ⟨_, c, Finset.prod_pos fun _ _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), (t θ θ' hm e' gy).1, θ',
    (t θ' θ (hm.inv2 e) (mul_eq_one_comm.1 e') (by rw [← gy, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, gy])).1,
    mul_eq_one_comm.1 e', e', fun i j => ⟨hDenMulEqOne _ _ (dvd_of_mul_right_dvd (hDenPairDvdProd i j)), hDenMulEqOne _ _ (dvd_of_mul_left_dvd (hDenPairDvdProd i j))⟩⟩, (t θ θ' hm e' gy).2⟩

theorem conj_root_vector_eq_smul {P d : SquareMatrix n A} (u : IsUnit P.det) (τ : A →+* A) (h : P⁻¹ * P.map τ * d.map τ = d * (P⁻¹ * P.map τ)) :
    (P * d * P⁻¹).map τ = P * d * P⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_mul, inv_map u, ← mul_nonsing_inv_cancel_left P (P.map τ * _) u, ← mul_assoc P⁻¹, h,
    ← mul_assoc, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (τ.map_det P ▸ u.map τ)]
theorem map_mulVec_fixed {τ : A →+* A} {P : SquareMatrix n A} {x : Vec2 n A} (h : P.map τ = P) (h' : ∀ i, τ (x i) = x i) (i) : τ ((P *ᵥ x) i) = (P *ᵥ x) i :=
  (congrFun (map_mulVec_comp3 τ P x) i).symm.trans (by rw [h, show τ ∘ x = x from funext h'])
def embedding6 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem embedding_injective4 (e : Loc p) : Function.Injective (embedding6 e) := fun _ _ h => Subtype.ext (Subtype.ext h)
theorem auxiliary_bound_of_function_estimate (a2 : Siegel2.F.GaloisTransitivity) (hAlgClosed3 : LocalRingLiftAxioms) : LocalIntegrality2 := fun D C g _ => by
  classical
  obtain ⟨-, u, al, -⟩ := g.model_bound_of_growth_and_coordinates
  replace u := (isUnit_iff_isUnit_det _).1 u
  choose c hc using fun s : Fin D.n × Fin D.n => hAlgClosed3.1 _ (al s.1 s.2)
  obtain ⟨c₀, h₀⟩ := hAlgClosed3.1 g.P₀.det⁻¹ (mem_algebraicClosure_iff.1 (inv_mem (by
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => mem_algebraicClosure_iff.2 (al _ _)))))
  refine ⟨∑ s, c s + c₀ + 2, by omega, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : SquareMatrix D.n e.W, P.map (embedding6 e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (embedding_injective4 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (inv_map v (embedding6 e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.frobeniusOnValuationRing = P := Matrix.ext fun i j => embedding_injective4 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k hKCondition hx => ?_⟩
  choose z hz using fun i => (hAlgClosed3.2 p e.toLoc (by omega)).1 _ k (map_mulVec_fixed f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := embed2 a2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => conj_root_vector_eq_smul u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact mul_diagonal_comm_iff.2 fun i j h => by simp [hKCondition σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show permutationTags (countable_algebraicClosure_rat (θ *ᵥ fun i => z i)) = ratMatrixToComplex θ *ᵥ fun i => z i from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = embedding6 e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, map_mulVec_comp3]
    by_cases h : i ∈ J <;> simp [h, embedding6]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨map_mulVec_fixed ((inv_map v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
