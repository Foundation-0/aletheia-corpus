/- Reading edition
Decomposes the identity into orthogonal minimal commuting idempotents and builds sections
for each block, then uses these decompositions to show two embeddings of the same
dimension are conjugate.
-/

import P.PureShimura.L.LieIntertwinerTransport
import P.PureShimura.S.SpanProjectionOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.A
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection
open W (isLieEmbeddingWithBasepoint boundedIntegralGeneratorData realSquareMatrix isIrreducibleDatum AdmissibleExtension)
variable {D₀ D : Datum2} {e e' f ω : SquareMatrix D.n ℝ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}

variable (D) in
def adjointProjector (e : SquareMatrix D.n ℝ) : Prop := IsAdCompatible D e ∧ e * e = e ∧ e ≠ 0 ∧ ∀ ω, IsAdCompatible D ω → ∃ c : ℝ, ω * e = c • e
lemma auxiliary_comparison {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.ext fun i j => by
  simpa using congrFun (h (Pi.single j 1)) i
lemma commutant_mul (a : IsAdCompatible D e) (b : IsAdCompatible D f) : IsAdCompatible D (e * f) := fun x => by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
lemma transpose_hodgeMetric_comm (a : IsAdCompatible D ω) : ωᵀ * extendModuli D.L D.y₀ = extendModuli D.L D.y₀ * ω := by
  have : Commute (twistMatrix D.L D.y₀) ω := (Commute.one_left ω).add_left (((show Commute _ ω from a D.y₀).pow_left 2).smul_left _)
  rw [extendModuli, mul_neg, neg_mul, ← mul_assoc, a.killingMatrix2, mul_assoc, mul_assoc, this.eq]
lemma mem_span_rational_commutant (a : IsAdCompatible D ω) : ω ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support
  rw [show ω = ∑ k ∈ s, b k • realSquareMatrix (ω.map (b.coord k)) from Matrix.ext fun i j => by
    rw [Matrix.sum_apply, ← b.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z => Matrix.ext fun i j => ?_, rfl⟩)
  have := congrArg (b.coord k) (congrFun (congrFun (a (countable_algebraicClosure_rat z)) i) j)
  simp only [ad_rat_cast_real, mul_apply, realMatrix, map_apply, mul_comm (ω _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm] using this.symm
lemma adjointProjector.kernel_iff_of_simple_factors (a : adjointProjector D e) (b : adjointProjector D e') (n : e ≠ e') : e * e' = 0 := by
  obtain ⟨c, h⟩ := b.2.2.2 e a.1
  obtain ⟨c', h'⟩ := a.2.2.2 e' b.1
  have k : ∀ {e e' : SquareMatrix D.n ℝ} {c : ℝ}, e * e = e → e * e' = c • e' → e * e' ≠ 0 → e * e' = e' := fun {e e' c} p q z => by
    have : c • (e * e') = c • e' := by rw [← mul_smul_comm, ← q, ← mul_assoc, p]
    exact smul_right_injective _ (fun o => z (by rw [q, o, zero_smul])) this
  exact by_contra fun z => n ((k b.2.1 h' (a.1.mul_eq_smul_one_of_reverse b.1 ▸ z)).symm.trans ((b.1.mul_eq_smul_one_of_reverse a.1).trans (k a.2.1 h z)))
lemma adjointProjector.left_independent_input_proof {r : ℕ} {f : Fin r → SquareMatrix D.n ℝ} (a : ∀ i, adjointProjector D (f i)) (b : adjointProjector D e) :
    (∑ i, f i) * e = (Nat.card {i // f i = e} : ℝ) • e := by
  classical
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => if f i = e then e else 0) fun i _ => by
    split_ifs with c; exacts [c ▸ (a i).2.1, (a i).kernel_iff_of_simple_factors b c], ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]
lemma exists_scaled_trace_projection : ∀ k (f : SquareMatrix D.n ℝ), f.rank = k → IsAdCompatible D f → f * f = f → f ∈ AddSubmonoid.closure {e | adjointProjector D e} := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro f r a s
  by_cases z : f = 0
  · exact z ▸ zero_mem _
  by_cases p : ∀ ω, IsAdCompatible D ω → ∃ c : ℝ, ω * f = c • f
  · exact AddSubmonoid.subset_closure ⟨a, s, z, p⟩
  push Not at p
  obtain ⟨ω, w, p⟩ := p
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 D.mem) (transpose_hodgeMetric_comm w)
  have m : ∀ t, IsAdCompatible D (c.E t) := fun t x => (c.slotDegree c (φ := id) (fun t _ v h => by
    rw [mulVec_mulVec, ← w, ← mulVec_mulVec, h, mulVec_smul]; rfl) fun x => if x = t then 1 else 0).symm
  have q : ∀ t, c.E t * c.E t = c.E t := fun t => auxiliary_comparison fun v => by rw [← mulVec_mulVec, c.proj_mulVec_of_eigen (c.mulVec_proj_eigen t v)]
  rw [show f = ∑ t ∈ c.s, c.E t * f from auxiliary_comparison fun v => by simp only [sum_mulVec, ← mulVec_mulVec, c.sum_proj_mulVec]]
  refine sum_mem fun t _ => ih _ (r ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => p t (auxiliary_comparison fun v => ?_))) _ rfl
    (commutant_mul (m t) a) (by rw [mul_assoc, ← mul_assoc f, a.mul_eq_smul_one_of_reverse (m t), mul_assoc, s, ← mul_assoc, q])
  · rw [(m t).mul_eq_smul_one_of_reverse a, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, h⟩ := h.ge ⟨v, rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← show (c.E t * f) *ᵥ u = f *ᵥ v from h, ← mulVec_mulVec, c.mulVec_proj_eigen]
lemma exists_orthogonal_projector_decomposition (D : Datum2) : ∃ (r : ℕ) (e : Fin r → SquareMatrix D.n ℝ), (∀ i, adjointProjector D (e i)) ∧ ∑ i, e i = 1 ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  obtain ⟨l, p, s⟩ := AddSubmonoid.exists_list_of_mem_closure (exists_scaled_trace_projection (D := D) _ 1 rfl (fun x => by simp) (one_mul 1))
  have a : ∀ i, adjointProjector D (l.get i) := fun i => p _ (l.get_mem i)
  have s' : ∑ i, l.get i = 1 := by rw [← s, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨_, l.get, a, s', fun i j n => (a i).kernel_iff_of_simple_factors (a j) fun h => n ?_⟩
  have := adjointProjector.left_independent_input_proof a (a j)
  rw [s', one_mul] at this
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (Nat.cast_eq_one.1 (smul_left_injective ℝ (a j).2.2.1
    (this.symm.trans (one_smul ℝ _).symm)))).1.elim (⟨i, h⟩ : {i // l.get i = l.get j}) ⟨j, rfl⟩)
structure Sc (D₀ D : Datum2) (π : Matrix (Fin D.n) (Fin D₀.n) ℝ) (e : SquareMatrix D.n ℝ) (s : Matrix (Fin D₀.n) (Fin D.n) ℝ) : Prop where
  hOrderAux : π * s = e
  idem_mul_proj : e * π = π
  isFormula_set_eq : s * e = s
  ad : ∀ u, ad D.L ℝ (π *ᵥ u) = π * ad D₀.L ℝ u * s
  pm : adjointProjector D₀ (s * π)
lemma exists_mulVec_eq_of_adjointProjector {N X : ℕ} (b : AdmissibleExtension D₀ D ι N X) (a : adjointProjector D e) (v : Vec2 D.n ℝ) : ∃ u, (e * realMatrix ι) *ᵥ u = e *ᵥ v :=
  (realSpan_le_iff (W := (LinearMap.range (e * realMatrix ι).mulVecLin).comap e.mulVecLin)).2
    (fun x hx => by
      induction b.2.2.2.2.2 hx using Submodule.span_induction with
      | mem x m =>
        obtain ⟨ω, x, w, rfl⟩ := m
        have w' : IsAdCompatible D (realMatrix ω) := IsAdCompatible.map (fun z => (w z).symm) (Rat.castHom ℝ)
        obtain ⟨c, k⟩ := a.2.2.2 _ w'
        refine ⟨c • countable_algebraicClosure_rat x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, ← realMatrix_mulVec_cast, ← realMatrix_mulVec_cast, mulVec_mulVec _ e, a.1.mul_eq_smul_one_of_reverse w', k, mulVec_smul, smul_mulVec, mulVec_mulVec]
      | zero => exact (show countable_algebraicClosure_rat 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
      | add x y _ _ p q => exact ratCast_add x y ▸ add_mem (p trivial) (q trivial)
      | smul c x _ p => exact (show countable_algebraicClosure_rat (c • x) = (c : ℝ) • countable_algebraicClosure_rat x from funext fun _ => Rat.cast_mul _ _) ▸
          Submodule.smul_mem _ _ (p trivial)) mem_realSpan_top
lemma exists_section_of_projector {π κ : Matrix (Fin D.n) (Fin D₀.n) ℝ} (a : adjointProjector D e) (hSurj14 : ∀ v, ∃ u, π *ᵥ u = e *ᵥ v) (hEMulPi : e * π = π)
    (p1 : ∀ u, π * ad D₀.L ℝ u = ad D.L ℝ (κ *ᵥ u) * π) (p2 : ∀ u, ad D.L ℝ (π *ᵥ u) = e * ad D.L ℝ (κ *ᵥ u))
    (hProp8 : κ *ᵥ D₀.y₀ ∈ periodPoints2 D.L) (exceptionRateNNReal : π * twistMatrix D₀.L D₀.y₀ = twistMatrix D.L (κ *ᵥ D₀.y₀) * π) : ∃ s, Sc D₀ D π e s := by
  have u0 := (killing_det_ne_zero (R := ℝ) D₀.mem).isUnit
  have cn : ∀ {A B : Matrix (Fin D₀.n) (Fin D.n) ℝ}, killingMatrix2 D₀.L ℝ * A = killingMatrix2 D₀.L ℝ * B → A = B := fun k => by
    simpa only [nonsing_inv_mul_cancel_left _ _ u0] using congrArg ((killingMatrix2 D₀.L ℝ)⁻¹ * ·) k
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin D₀.n) (Fin D.n) ℝ, killingMatrix2 D₀.L ℝ * s = πᵀ * killingMatrix2 D.L ℝ := ⟨_, mul_nonsing_inv_cancel_left _ _ u0⟩
  have s1 : ∀ u, s * ad D.L ℝ (κ *ᵥ u) = ad D₀.L ℝ u * s := fun u => cn (neg_injective (by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_neg, ← ad_transpose_killing, ← Matrix.mul_assoc, ← transpose_mul, ← p1,
      transpose_mul, Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, ad_transpose_killing, Matrix.neg_mul, Matrix.mul_assoc]))
  have s2 : s * e = s := cn (by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← a.1.killingMatrix2, ← Matrix.mul_assoc, ← transpose_mul, hEMulPi])
  have ce : ∀ ω : SquareMatrix D₀.n ℝ, IsAdCompatible D₀ ω → ∃ c : ℝ, π * (ω * s) = c • e := fun ω w => by
    obtain ⟨c, k⟩ := a.2.2.2 (π * (ω * s)) fun v => by
      obtain ⟨u, k⟩ := hSurj14 v
      have k1_2 : e * ad D.L ℝ v = e * ad D.L ℝ (κ *ᵥ u) := by rw [← p2, k, a.1.ad]
      have k2 : ad D.L ℝ v * π = π * ad D₀.L ℝ u := by rw [p1, ← hEMulPi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.1, a.1, k1_2]
      have hIntertwine : s * ad D.L ℝ v = ad D₀.L ℝ u * s := by rw [← s1, ← s2, Matrix.mul_assoc, Matrix.mul_assoc, k1_2]
      rw [← Matrix.mul_assoc, k2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hIntertwine, ← Matrix.mul_assoc ω, ← w, Matrix.mul_assoc]
    exact ⟨c, by rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, s2]⟩
  obtain ⟨c, hc⟩ := ce 1 fun x => by simp
  rw [Matrix.one_mul] at hc
  have c0 : c ≠ 0 := fun z => a.2.2.1 (auxiliary_comparison fun v => by
    have q : extendModuli D₀.L D₀.y₀ * s = πᵀ * extendModuli D.L (κ *ᵥ D₀.y₀) := by
      rw [extendModuli, extendModuli, ← involution_transpose_killing D₀.mem, Matrix.neg_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, ← involution_transpose_killing hProp8,
        Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, exceptionRateNNReal]
    have k : ∀ u w, u ⬝ᵥ extendModuli D₀.L D₀.y₀ *ᵥ s *ᵥ w = (π *ᵥ u) ⬝ᵥ extendModuli D.L (κ *ᵥ D₀.y₀) *ᵥ w := fun u w => by
      rw [mulVec_mulVec, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hsZero : ∀ w, s *ᵥ w = 0 := fun w => by_contra fun o => ((hodgeMetric_posDef2 D₀.mem).dotProduct_mulVec_pos o).ne' ((k _ w).trans (by
      rw [star_trivial, mulVec_mulVec, hc, z, zero_smul, zero_mulVec, zero_dotProduct]))
    obtain ⟨u, r⟩ := hSurj14 v
    rw [← r, zero_mulVec]
    exact by_contra fun o => ((hodgeMetric_posDef2 hProp8).dotProduct_mulVec_pos o).ne' ((k u _).symm.trans (by rw [hsZero, mulVec_zero, dotProduct_zero])))
  have hOrderAux : π * c⁻¹ • s = e := by rw [Matrix.mul_smul, hc, inv_smul_smul₀ c0]
  have c1 : IsAdCompatible D₀ (c⁻¹ • s * π) := fun u => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1]
  have c2 : c⁻¹ • s * π * (c⁻¹ • s * π) = c⁻¹ • s * π := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, hOrderAux, hEMulPi]
  refine ⟨c⁻¹ • s, hOrderAux, hEMulPi, by rw [Matrix.smul_mul, s2], fun u => by
    rw [p2, ← hOrderAux, Matrix.mul_assoc, Matrix.smul_mul, s1, Matrix.mul_assoc, Matrix.mul_smul (ad _ _ _)], c1, c2, fun z => a.2.2.1 ?_,
    fun ω w => (ce ω w).elim fun d k => ⟨c⁻¹ * d, ?_⟩⟩
  · rw [← a.2.1, ← hOrderAux, Matrix.mul_assoc, ← Matrix.mul_assoc _ π, z, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← c2, ← mul_assoc, w.mul_eq_smul_one_of_reverse c1, c2, mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ω, ← Matrix.mul_assoc π,
      Matrix.mul_smul ω, Matrix.mul_smul π, k, smul_smul, Matrix.smul_mul _ e, hEMulPi, Matrix.mul_smul]
lemma exists_scaling_of_adjointProjector {N X : ℕ} (b : AdmissibleExtension D₀ D ι N X) (a : adjointProjector D e) : ∃ s, Sc D₀ D (e * realMatrix ι) e s := by
  have h := realMatrix_mul_ad_eq_ad_mul (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have hEMulProj : e * (e * realMatrix ι) = e * realMatrix ι := by rw [← Matrix.mul_assoc, a.2.1]
  have p1 : ∀ u, e * realMatrix ι * ad D₀.L ℝ u = ad D.L ℝ (realMatrix ι *ᵥ u) * (e * realMatrix ι) := fun u => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← a.1, Matrix.mul_assoc]
  have p2 : ∀ u, ad D.L ℝ ((e * realMatrix ι) *ᵥ u) = e * ad D.L ℝ (realMatrix ι *ᵥ u) := fun u => by rw [← mulVec_mulVec, a.1.ad]
  have hProp8 := mem_periods_of_mem_domain (b.2.2.2.1 _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  have exceptionRateNNReal : e * realMatrix ι * twistMatrix D₀.L D₀.y₀ = twistMatrix D.L (realMatrix ι *ᵥ D₀.y₀) * (e * realMatrix ι) := by
    simp only [twistMatrix, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, p1, Matrix.mul_assoc, p1, Matrix.mul_assoc (ad _ _ _)]
  exact exists_section_of_projector a (exists_mulVec_eq_of_adjointProjector b a) hEMulProj p1 p2 hProp8 exceptionRateNNReal
lemma transportModel {N X : ℕ} (s₀ : isIrreducibleDatum D₀) (s₁ : isIrreducibleDatum D) (b : AdmissibleExtension D₀ D ι N X) : ∃ (r : ℕ) (e : Fin r → SquareMatrix D.n ℝ)
    (s : Fin r → Matrix (Fin D₀.n) (Fin D.n) ℝ), (∀ i, adjointProjector D (e i)) ∧ ∑ i, e i = 1 ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, Sc D₀ D (e i * realMatrix ι) (e i) (s i)) ∧ ∀ f, adjointProjector D₀ f → Nat.card {i // s i * (e i * realMatrix ι) = f} * D₀.n = D.n := by
  obtain ⟨r, e, p, e1, o⟩ := exists_orthogonal_projector_decomposition D
  choose s hs using fun i => exists_scaling_of_adjointProjector b (p i)
  refine ⟨r, e, s, p, e1, o, hs, fun f hf => ?_⟩
  have k : killingMatrix2 D₀.L ℝ * ∑ i, s i * (e i * realMatrix ι) = (realMatrix ι)ᵀ * killingMatrix2 D.L ℝ * realMatrix ι := matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, sum_mulVec,
      ad_sum, ← one_mul (ad D.L ℝ (realMatrix ι *ᵥ v)), ← e1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).pm.1.ad, ← (p i).1.ad, mulVec_mulVec, (hs i).ad, ← Matrix.mul_assoc (ad D.L ℝ _), trace_mul_comm _ (s i),
      ← Matrix.mul_assoc (ad D.L ℝ _), ← Matrix.mul_assoc (ad D.L ℝ _), (p i).1, Matrix.mul_assoc (e i),
      ← realMatrix_mul_ad_eq_ad_mul (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩, ← mul_assoc, (hs i).pm.1]
    simp only [Matrix.mul_assoc]
  have hRealCast : ∀ D : Datum2, realMatrix (killingMatrix2 D.L ℚ) = killingMatrix2 D.L ℝ := fun D => Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨w, hw⟩ : ∃ w : SquareMatrix D₀.n ℚ, realMatrix w = ∑ i, s i * (e i * realMatrix ι) := ⟨(killingMatrix2 D₀.L ℚ)⁻¹ * (ιᵀ * killingMatrix2 D.L ℚ * ι),
    ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℝ) D₀.mem).isUnit).mul_left_cancel (by
      rw [k, ← hRealCast, ← ratMatrixToReal_mul, mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero D₀.mem).isUnit, ratMatrixToReal_mul, ratMatrixToReal_mul, hRealCast]; rfl)⟩
  have c := adjointProjector.left_independent_input_proof (fun i => (hs i).pm) hf
  generalize Nat.card {i // s i * (e i * realMatrix ι) = f} = m at c
  have hShiftExpand : realMatrix (w - (m : ℚ) • 1) = ∑ i, s i * (e i * realMatrix ι) - (m : ℝ) • 1 := by
    rw [← hw]; ext i j; simp [realMatrix, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have hShiftAdmissible : IsAdCompatible D₀ (realMatrix (w - (m : ℚ) • 1)) := fun x => by
    simp only [hShiftExpand, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, (hs _).pm.1 x, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ci : ∀ {x : Vec2 D₀.n ℚ}, countable_algebraicClosure_rat x = 0 ↔ x = 0 := ⟨fun h => funext fun i => Rat.cast_eq_zero.1 (congrFun h i),
    fun h => h ▸ funext fun _ => Rat.cast_zero⟩
  rcases s₀.2 (LinearMap.ker (w - (m : ℚ) • 1).mulVecLin) fun x y h => ci.1 (by
    rw [mulVecLin_apply, ← realMatrix_mulVec_cast, ← ad_cast_mulVec_cast, mulVec_mulVec, ← hShiftAdmissible, ← mulVec_mulVec, realMatrix_mulVec_cast, ← mulVecLin_apply _ y, ci.2 h, mulVec_zero]) with z | z
  · have u := (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 z)).map (Rat.castHom ℝ).mapMatrix
    exact (hf.2.2.1 (u.mul_right_eq_zero.1 ((congrArg (· * f) hShiftExpand).trans (by rw [sub_mul, c, smul_mul_assoc, one_mul, sub_self])))).elim
  rw [show w - (m : ℚ) • 1 = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z)] at hShiftExpand
  have t := congrArg trace (sub_eq_zero.1 (hShiftExpand.symm.trans (Matrix.map_zero _ Rat.cast_zero)))
  rw [trace_sum, Finset.sum_congr rfl fun i _ => (trace_mul_comm _ _).trans (congrArg trace (hs i).hOrderAux), ← trace_sum, e1, trace_smul,
    trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact_mod_cast t.symm

theorem block_reduction : EmbeddingConjugacy := by
  rintro D₀ ⟨n, L, a, m⟩ ι ⟨n', L', a', m'⟩ ι' N X N' X' s₀ s₁ s₂ b b' (rfl : n = n')
  obtain ⟨r, e, s, p, e1, o, h, c⟩ := transportModel s₀ s₁ b
  obtain ⟨r', e', s', p', hPrimeSpec, o', h', c'⟩ := transportModel s₀ s₂ b'
  have n0 : 0 < D₀.n := Nat.pos_of_ne_zero fun z => s₀.1 (funext fun i => (Fin.cast z i).elim0)
  let τ : Fin r ≃ Fin r' := Equiv.ofFiberEquiv (f := fun i => s i * (e i * realMatrix ι)) (g := fun i => s' i * (e' i * realMatrix ι')) fun f =>
    (Finite.card_eq.1 (by
      by_cases q : adjointProjector D₀ f
      · exact Nat.eq_of_mul_eq_mul_right n0 ((c f q).trans (c' f q).symm)
      · exact Eq.trans (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h i.1).pm)⟩))
          (Eq.symm (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h' i.1).pm)⟩))))).some
  have t : ∀ i, s' (τ i) * (e' (τ i) * realMatrix ι') = s i * (e i * realMatrix ι) :=
    Equiv.ofFiberEquiv_map (f := fun i => s i * (e i * realMatrix ι)) (g := fun i => s' i * (e' i * realMatrix ι')) _
  obtain ⟨g, hg⟩ : ∃ g : SquareMatrix n ℝ, g = ∑ i, e' (τ i) * realMatrix ι' * s i := ⟨_, rfl⟩
  have g1 : ∀ i, g * e i = e' (τ i) * realMatrix ι' * s i := fun i => by
    rw [hg, Finset.sum_mul, Finset.sum_eq_single i (fun j _ d => by
      rw [← (h j).isFormula_set_eq, Matrix.mul_assoc, Matrix.mul_assoc (s j), o j i d, Matrix.mul_zero, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h i).isFormula_set_eq]
  have g2 : ∀ i, e' (τ i) * g = e' (τ i) * realMatrix ι' * s i := fun i => by
    rw [hg, Finset.mul_sum, Finset.sum_eq_single i (fun j _ d => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o' _ _ (τ.injective.ne d.symm), Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      ← Matrix.mul_assoc, (h' _).idem_mul_proj]
  have hConjBasis : ∀ i, g * (e i * realMatrix ι) = e' (τ i) * realMatrix ι' := fun i => by
    rw [← (h i).idem_mul_proj, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, (h' _).hOrderAux, (h' _).idem_mul_proj]
  have hsConj : ∀ i, s' (τ i) * g = s i := fun i => by
    rw [← (h' _).isFormula_set_eq, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, t, Matrix.mul_assoc, (h i).hOrderAux, (h i).isFormula_set_eq]
  have gi : g * realMatrix ι = realMatrix ι' := by
    rw [← Matrix.one_mul (realMatrix ι), ← Matrix.one_mul (realMatrix ι'), ← hPrimeSpec, ← τ.sum_comp, τ.sum_comp, hPrimeSpec.trans e1.symm, Matrix.sum_mul,
      Matrix.mul_sum, e1.trans hPrimeSpec.symm, ← τ.sum_comp, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hConjBasis i
  have i : Is L L' g (∑ i, e i * realMatrix ι * s' (τ i)) := ⟨by
    rw [Finset.mul_sum, ← hPrimeSpec, ← τ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, hConjBasis, (h' _).hOrderAux], fun x => by
    rw [show x = ∑ i, (e i * realMatrix ι) *ᵥ s i *ᵥ x by simp only [mulVec_mulVec, (h _).hOrderAux, ← sum_mulVec, e1, one_mulVec], mulVec_sum, ad_sum,
      ad_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec _ g, hConjBasis, (h i).ad, (h' _).ad, Matrix.mul_assoc _ (s' _), hsConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hConjBasis]⟩
  have hProp8 := b.2.2.2.1 _ EntrywiseAnalyticAt.P.base_point_mem_domain
  refine ⟨g, ⟨(rank_of_isUnit _ ⟨⟨_, _, i.e, i.e'⟩, rfl⟩).trans (Fintype.card_fin _), rfl, i.h, i.hermitianDomain2 (a := realMatrix ι *ᵥ D₀.y₀) (by
    rw [mulVec_mulVec, gi]; exact b'.2.2.2.1 _ EntrywiseAnalyticAt.P.base_point_mem_domain) (mem_periods_of_mem_domain hProp8) ((component_eq_domain hProp8).ge EntrywiseAnalyticAt.P.base_point_mem_domain)⟩, gi, fun ω w => ?_⟩
  have w' : IsAdCompatible ⟨n, L, a, m⟩ (realSquareMatrix ω) := IsAdCompatible.map (fun z => (w z).symm) (Rat.castHom ℝ)
  generalize ∑ i, e i * realMatrix ι * s' (τ i) = g' at i
  refine ⟨g * realSquareMatrix ω * g', mem_span_rational_commutant fun x => ?_, by rw [mul_assoc, i.e', mul_one]⟩
  have k1_2 := i.h (g' *ᵥ x)
  have k2 : ad L ℝ (g' *ᵥ x) * realSquareMatrix ω = realSquareMatrix ω * ad L ℝ (g' *ᵥ x) := w' _
  rw [i.symm.mulVec_mulVec_cancel2] at k1_2
  change ad L' ℝ x * _ = _ * ad L' ℝ x
  rw [← mul_assoc, ← mul_assoc, ← k1_2, mul_assoc g, k2, mul_assoc (g * realSquareMatrix ω), i.symm.h]
  simp only [mul_assoc]

end PureShimura2.SubdataAndModularForms.A
