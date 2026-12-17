/- Reading edition
Constructs a real projection matrix onto the span of the domain using the Killing form
orthogonal complement, then shows it is idempotent, commutes with adjoint maps, fixes
automorphisms and has algebraic entries.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.SpanProjection
open Matrix Complex Filter Topology PureShimura2.L
open NormedSpace (exp)
variable {D : Datum2} {e : SquareMatrix D.n ℝ} {u v : Vec2 D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hDist7 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem hxBound3 {n : ℕ} (A : SquareMatrix n ℝ) (x : Vec2 n ℝ) (l : Vec2 n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := hDist7 A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev fourPermutations : Submodule ℝ (Vec2 D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def ConsistentWithZero (v : Vec2 D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem basePoint_mem : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem restrictedStabilizer {g g' : SquareMatrix D.n ℝ} (a : harm D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (hWitness : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (component_eq_domain k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.periodPoints2 i (mem_periods_of_mem_domain m)) ⟨v, hWitness, rfl⟩)
theorem ideal_bounded (Z : Vec2 D.n ℝ) (h : v ∈ fourPermutations D) : ad D.L ℝ Z *ᵥ v ∈ fourPermutations D :=
  (Submodule.span_le (p := (fourPermutations D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (fourPermutations D) _).1 fun l hl => (hxBound3 _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← ad_smul]; exact exp_ad_mem_hermitianDomain _ hy))))) h
theorem ad_mulVec_mem_span (Z : Vec2 D.n ℝ) (h : v ∈ fourPermutations D) : ad D.L ℝ v *ᵥ Z ∈ fourPermutations D := by rw [ad_mul_vec_antisymm]; exact neg_mem (ideal_bounded Z h)
theorem ConsistentWithZero.fourPermutations (h : ConsistentWithZero D v) (hu : u ∈ fourPermutations D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [ad_mul_vec_antisymm, h y hy, neg_zero]) hu
theorem ConsistentWithZero.monoElt (h : ConsistentWithZero D v) (Z : Vec2 D.n ℝ) : ConsistentWithZero D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [base_scale_input, h y hy, mulVec_zero, add_zero, ad_mul_vec_antisymm, h.fourPermutations (ad_mulVec_mem_span Z (Submodule.subset_span hy)), neg_zero]
theorem ConsistentWithZero.topPath (h : ConsistentWithZero D v) (k : v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((hodgeMetric_posDef2 D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [extendModuli, neg_mulVec, ← mulVec_mulVec, twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ basePoint_mem,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem eq_zero_of_consistent_of_mem (h : ConsistentWithZero D v) (k : v ∈ fourPermutations D) : v = 0 := h.topPath (by
  rw [killing_eq_trace_ad_mul, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.fourPermutations (ad_mulVec_mem_span z k), zero_mulVec]), trace_zero])
theorem ex (D : Datum2) : ∃ e, IsCompactFactorProjection D e := by
  have o : ∀ w ∈ (toBilin' (killingMatrix2 D.L ℝ)).orthogonal (fourPermutations D), ConsistentWithZero D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← killing_ad_mulVec_left, ← toBilin'_apply']
      exact h _ (ad_mulVec_mem_span z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (killingMatrix2 D.L ℝ)) (W := fourPermutations D) fun a b h => by
    rwa [toBilin'_apply', killing_symm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => eq_zero_of_consistent_of_mem (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (fourPermutations D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : SquareMatrix D.n R}
variable (D) in
def IsAdCompatible (T : SquareMatrix D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem IsAdCompatible.ad (b : IsAdCompatible D T) (x : Vec2 D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [ad_mul_vec_antisymm, mulVec_mulVec, b, ← mulVec_mulVec, ad_mul_vec_antisymm z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem IsAdCompatible.mul_eq_smul_one_of_reverse (a : IsAdCompatible D S) (b : IsAdCompatible D T) : S * T = T * S := mulVec_injective (funext fun x => ad_injective D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem IsAdCompatible.killingMatrix2 (b : IsAdCompatible D T) : Tᵀ * killingMatrix2 D.L R = killingMatrix2 D.L R * T := matrix_ext_of_dot_mul_vec fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, b.ad, b.ad, ← mul_assoc, b]
theorem IsAdCompatible.map (b : IsAdCompatible D T) {R' : Type} [Field R'] (φ : R →+* R') : IsAdCompatible D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (PureShimura2.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [PureShimura2.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [PureShimura2.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem eq_zero_of_posDef_adjoint_trace {n : ℕ} {Q m m' : SquareMatrix n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_simultaneous_diagonalization4 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : IsCompactFactorProjection D e)
include h
theorem val (a : u ∈ fourPermutations D) (b : ConsistentWithZero D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (eq_zero_of_consistent_of_mem (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem mul_eq_smul_one_of_reverse {T : SquareMatrix D.n ℝ} (a : ∀ u ∈ fourPermutations D, T *ᵥ u ∈ fourPermutations D) (b : ∀ v, ConsistentWithZero D v → ConsistentWithZero D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem slotOf : IsAdCompatible D e := fun Z => mul_eq_smul_one_of_reverse h (fun _ => ideal_bounded Z) fun _ k => k.monoElt Z
theorem exists_lattice_matrix_factorization : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem curve_valuation_ratio_cases (hApproximation6 : ApproximatingTranslateExists) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) hProd5 (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (hApproximation6 _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, exists_lattice_matrix_factorization h]
  have c := ((slotOf h).map (σ.toRingHom.comp ofRealHom)).mul_eq_smul_one_of_reverse ((slotOf h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem hZero5 {g : SquareMatrix D.n ℝ} (a : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine mul_eq_smul_one_of_reverse h (fun u k => (Submodule.span_le (p := (fourPermutations D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := harm.monoElt a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (restrictedStabilizer (harm.inv2 a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem hConv2 {U : RationalSubspace D.n} (t : D.IsMinimalLie U D.y₀) {x : Vec2 D.n ℚ} (m : x ∈ U) (z : e *ᵥ countable_algebraicClosure_rat x = 0) : x = 0 := by
  have k : ∀ c, killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat c = countable_algebraicClosure_rat (killingMatrix2 D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [countable_algebraicClosure_rat, killingMatrix2, mulVec, dotProduct]
  have hRes : ConsistentWithZero D (countable_algebraicClosure_rat x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (countable_algebraicClosure_rat x)).2 y hy
  let V : RationalSubspace D.n :=
    { carrier := {a | ∀ c, ConsistentWithZero D (countable_algebraicClosure_rat c) → a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [killing_ad_mulVec_left, q _ (by rw [← ad_cast_mulVec_cast]; exact p.monoElt _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine mem_real_span_iff_rho_add_central.2 fun φ c p => ?_
    have := congrArg φ (killing_ad_mulVec_left (L := D.L) D.y₀ w (countable_algebraicClosure_rat c))
    rw [p _ basePoint_mem, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [countable_algebraicClosure_rat, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x hRes
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (hRes.topPath (by
    rw [k]; simpa [countable_algebraicClosure_rat, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem auxNode {a : SquareMatrix D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * extendModuli D.L D.y₀ = extendModuli D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (twistMatrix D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (adLinear D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (ad_mulVec_mem_span _ (Submodule.subset_span basePoint_mem)))
      · rw [extendModuli, neg_mul_neg, mul_assoc, isAut_involution D.mem.1, encoding_of_combined_input D.mem, mul_neg, ← mul_assoc, ad_transpose_killing, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine eq_zero_of_posDef_adjoint_trace (m' := b * e) (hodgeMetric_posDef2 D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, extendModuli, mul_neg, ← mul_assoc eᵀ, (slotOf h).killingMatrix2, neg_mul, mul_assoc,
      mul_assoc, twistMatrix, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (slotOf h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, exists_lattice_matrix_factorization h, t b p]
omit h
theorem algebraicIdempotentExists_of_approximatingTranslate (hApproximation6 : ApproximatingTranslateExists) : AlgebraicIdempotentExists := fun D => (ex D).imp fun _ h =>
  ⟨h, curve_valuation_ratio_cases h hApproximation6, fun _ => hZero5 h, fun _ t _ => ⟨fun _ => hConv2 h t, fun _ => auxNode h⟩⟩

end PureShimura2.scaleFactor5.SpanProjection
