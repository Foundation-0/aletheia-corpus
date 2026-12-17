/- Reading edition
Studies homogeneous coefficients across congruence levels and slash actions, showing
compatible rational automorphisms differ by congruence elements, and assembles the
dominance statement from disc lifting inputs.
-/

import P.PureShimura.G.GaloisCorrespondenceOperations
import P.PureShimura.P.PoincareSeriesLocalApproximation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.DominatesLogIterates
open Matrix Complex Filter Topology PureShimura2.scaleFactor5.Ab
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.P (arithmeticAction_mem_of_terms arithmeticAction_mul_apply)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
variable {D : Datum2} {K : LocalAlgebraicChart D} (H : PointCountHypotheses) (lv : F.CanonicalHeights2) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (bs : IntertwinerEntryBound) {k w r N M : ℕ} {x y : Vec2 D.n ℝ} {c d : HasBoundedDuplicationModel D}
  {β γ : IntGL D.n} {e : SquareMatrix D.n ℝ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {a a' g : SquareMatrix D.n ℚ} {f f' : ComplexFunction2 D}

theorem principal_anti_of_dvd (v : M ∣ N) : D.level2 N ≤ D.level2 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 v).trans (h.2 i j)⟩
theorem homogeneous_mono_level (v : M ∣ N) (m : D.IsAutomorphicForm M w f) : D.IsAutomorphicForm N w f := ⟨m.1, fun γ h => m.2 γ (principal_anti_of_dvd v h)⟩
theorem map_mul7 (β γ : IntGL D.n) : castMap2 (β * γ) = castMap2 β * castMap2 γ := L.cast_integral_matrix_mul β γ
def eligible (K : LocalAlgebraicChart D) (k : ℕ) (θ : Vec2 D.n ℝ → Fin r → ℂ) (c : HasBoundedDuplicationModel D) (N : ℕ) (d : HasBoundedDuplicationModel D) : Prop := d.σ = c.σ ∧ K.IsComponentwiseRelated d k θ θ ∧
  ∀ w f f', k ∣ w → TaggedMatrixRank D w f → D.IsAutomorphicForm N w f' → K.J c w f f' → K.J d w f f'
def DegreeCompatible (K : LocalAlgebraicChart D) (k : ℕ) (c : HasBoundedDuplicationModel D) (N : ℕ) (g a : SquareMatrix D.n ℚ) : Prop := padicGL D a ∧
  ∀ w f f', k ∣ w → TaggedMatrixRank D w f → D.IsAutomorphicForm N w f' → K.J c w f f' → K.J c w (certificateBoxes D (realMatrix g) w f) (certificateBoxes D (realMatrix a) w f')
theorem DegreeCompatible.le (v : M ∣ N) (h : DegreeCompatible K k c N g a) : DegreeCompatible K k c M g a := ⟨h.1, fun w f f' p q m => h.2 w f f' p q (homogeneous_mono_level v m)⟩

theorem inj (hEmbedding6 : IsCompactFactorProjection D e) (q : padicGL D a) (q' : padicGL D a') (h : e.map ofReal * ratMatrixToComplex D a = e.map ofReal * ratMatrixToComplex D a') : a = a' := by
  replace h : e * realMatrix a = e * realMatrix a' := Matrix.map_injective ofReal_injective
    ((Matrix.map_mul (f := ofRealHom)).trans (h.trans (Matrix.map_mul (f := ofRealHom)).symm))
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) (Matrix.ext fun i j => ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = realMatrix a *ᵥ countable_algebraicClosure_rat (Pi.single j 1) - realMatrix a' *ᵥ countable_algebraicClosure_rat (Pi.single j 1) := ⟨_, rfl⟩
  have z : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ u = 0 := fun y hy => by
    have := (hEmbedding6.2 u).2 y hy
    rwa [show e *ᵥ u = 0 by rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self], sub_zero] at this
  have hUAsColumnDiff : u = countable_algebraicClosure_rat (a *ᵥ Pi.single j 1 - a' *ᵥ Pi.single j 1) := by
    rw [hu, L.realMatrix_mulVec_cast, L.realMatrix_mulVec_cast]
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have key : ∀ b, padicGL D b → ∀ v, (realMatrix b *ᵥ v) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ u = v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ u := fun b p v => by
    have : realMatrix b *ᵥ u = u := by rw [hUAsColumnDiff, L.realMatrix_mulVec_cast, p.2 _ (hUAsColumnDiff ▸ z)]
    conv_rhs => rw [← L.harm.killingMatrix2 (scaleFactor5.K.isGood_realMatrix_of_rational p.1).1.2 (scaleFactor5.K.realMatrix_mul_realMatrix_inv p.1), ← mulVec_mulVec, this, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  have u0 : u = 0 := by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ EntrywiseAnalyticAt.P.base_point_mem_domain,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, neg_eq_zero]
    nth_rw 1 [hu]
    rw [sub_dotProduct, key a q, key a' q', sub_self])
  have := congrFun (hUAsColumnDiff.symm.trans u0) i
  simpa [countable_algebraicClosure_rat, sub_eq_zero] using this

include H
theorem modular_eq_iff_slash_fixed (m : γ ∈ D.level2 N) (hy : y ∈ D.X) :
    f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w * f y ↔ EntrywiseAnalyticAt.certificateBoxes D γ w f y = f y :=
  (mul_comm (f y) _ ▸ div_eq_iff (pow_ne_zero w (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one H.cn (isAut_of_mem_congruence m) hy).1)).symm
theorem slash_slash_eq_mul (q : padicGL D a') (hx : x ∈ D.X) : certificateBoxes D (realMatrix a') w (certificateBoxes D (realMatrix a) w f) x = certificateBoxes D (realMatrix (a * a')) w f x := by
  rw [scaleFactor5.K.slash_slash_eq_slash_mul H.cn _ (hZero5 H q) hx, L.ratMatrixToReal_mul]
theorem mul_mem7 (q : padicGL D a) (q' : padicGL D a') : padicGL D (a * a') := ((H.el D).2.1 a q).2.2.1 a' q'
include finiteIndex in
theorem tagged_of_homogeneous (hPos13 : 0 < N) (m : D.IsAutomorphicForm N w f) : TaggedMatrixRank D w f := by
  obtain ⟨Δ, a1, a2, a3⟩ := scaleFactor5.K.exists_finite_coset_reps (Γ := D.level2 N) (Λ := D.level2 3) fun z => ((finiteIndex D).1 _ hPos13).2.index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right ((finiteIndex D).1 3 three_pos).1 z)
  refine ⟨m.1, (a1.image fun γ (y : D.X) => EntrywiseAnalyticAt.certificateBoxes D γ w f y).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, b1, b2⟩ := a3 γ b
  refine ⟨δ, b1, funext fun y => (slash_congr_on_domain (fun x hx => (modular_eq_iff_slash_fixed H b2 hx).1 (m.2 _ b2 x hx)) (a2 b1) y.2).symm.trans ?_⟩
  rw [certificateBoxes_comp H.cn (a2 b1) y.2, inv_mul_cancel_right]
include lv
theorem mem_level_of_compatible {r : ℕ} {ξ η : Vec2 D.n ℝ → Fin r → ℂ} (B : ExpansionTermIndex N w η) (v : 3 ∣ N) (s : d.σ = c.σ) (p : d.y = c.y) (hRowCurrent : K.IsComponentwiseRelated c w ξ η)
    (hRowNext : K.IsComponentwiseRelated d w ξ η) (m : β ∈ D.level2 3) (z : d.y' = act2 β c.y') : β ∈ D.level2 N := by
  obtain ⟨⟨_, b, -⟩, -⟩ := B
  have s0 := pow_ne_zero w d.ok.2.2.2.1
  obtain ⟨γ, n, t⟩ := (b.sep _ c.ok.2.1 _ d.ok.2.1).1 ⟨c.s ^ w / d.s ^ w, div_ne_zero (pow_ne_zero w c.ok.2.2.2.1) s0,
    funext fun i => mul_left_cancel₀ s0 (by
      rw [← (properties_and_iff H (hRowNext i)).2.2.1, s, p, (properties_and_iff H (hRowCurrent i)).2.2.1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ s0])⟩
  have := EntrywiseAnalyticAt.P.linear_combination_not_torsion lv dvd_rfl c.ok.2.1 ⟨β⁻¹ * γ, mul_mem (inv_mem m) (principal_anti_of_dvd v n)⟩ (by rw [arithmeticAction_mul_apply, ← t, z, arithmeticAction_inv_apply])
  rwa [inv_mul_eq_one.1 (congrArg Subtype.val this)]

variable (B : ExpansionTermIndex 3 k θ) (hEmbedding6 : IsCompactFactorProjection D e)
include B
include finiteIndex K in
theorem exists_level_homogeneous_action (q : padicGL D a) (hPos13 : 0 < N) : ∃ d, 0 < d ∧ ∀ w f, k ∣ w → D.IsAutomorphicForm N w f → D.IsAutomorphicForm (N * d) w (certificateBoxes D (realMatrix a) w f) := by
  obtain ⟨d, d0, h⟩ := scaleFactor5.K.conj H.cn lv q.1
  refine ⟨d, d0, fun w f v m => ⟨(taggedRank_action (K := K) H B v (tagged_of_homogeneous H finiteIndex hPos13 m) q).1, fun γ n y hy => (modular_eq_iff_slash_fixed H n hy).2 ?_⟩⟩
  obtain ⟨β, b, z⟩ := h N γ n
  rw [scaleFactor5.K.intSlash_eq_realSlash_cast, scaleFactor5.K.slash_slash_eq_slash_mul H.cn _ (scaleFactor5.K.realAut_of_intAut H.cn n) hy, ← z, ← scaleFactor5.K.slash_slash_eq_slash_mul H.cn _ (hZero5 H q) hy, ← scaleFactor5.K.intSlash_eq_realSlash_cast]
  exact congrArg (· / _) ((modular_eq_iff_slash_fixed H b ((hZero5 H q).2 y hy)).1 (m.2 β b _ ((hZero5 H q).2 y hy)))
include hEmbedding6
include K in
theorem exists_congruence_relating (c : HasBoundedDuplicationModel D) (q : padicGL D a) (q' : padicGL D a') (hx : x ∈ D.X)
    (h : ∀ i, certificateBoxes D (realMatrix a) k (θ · i) =ᶠ[𝓝[D.X] x] certificateBoxes D (realMatrix a') k (θ · i)) : ∃ β ∈ D.level2 3, a = castMap2 β * a' ∧
      ∀ N w r (η : Vec2 D.n ℝ → Fin r → ℂ), ExpansionTermIndex N w η → 3 ∣ N →
        (∀ i, certificateBoxes D (realMatrix a) w (η · i) =ᶠ[𝓝[D.X] x] certificateBoxes D (realMatrix a') w (η · i)) → β ∈ D.level2 N := by
  obtain ⟨m, m1, hMSpec, -, hMRelation, -, hMConclusion⟩ := sigma_equivariant K H c q hx
  obtain ⟨n, n1, hNSpec, -, hNRelation, -, hNConclusion⟩ := sigma_equivariant K H c q' hx
  have p : ∀ w f, f ∈ D.polynomialGrowthFunctions → certificateBoxes D (realMatrix a) w f =ᶠ[𝓝[D.X] x] certificateBoxes D (realMatrix a') w f →
      K.J n w (certificateBoxes D (realMatrix a') w f) f ∧ K.J m w (certificateBoxes D (realMatrix a') w f) f := fun w f z y => ⟨hNConclusion w f (holomorphic H z ((hZero5 H q').2 x hx)),
    (j_left_iff_eventuallyEq K H.hBlockEnd (hMConclusion w f (holomorphic H z ((hZero5 H q).2 x hx)))).2 (hMSpec ▸ y)⟩
  obtain ⟨β, b1, b2, hBetaRelation, -⟩ := exists_congruence_relating_pairs H B hEmbedding6 (η := translateFamily D a' k θ) (fun i => (p _ _ (B.2.2.1 i).1 (h i)).1) (m1.trans n1.symm)
    (hMSpec.trans hNSpec.symm) fun i => (p _ _ (B.2.2.1 i).1 (h i)).2
  have hTransformedCondition := mul_mem7 H (congruence_mem_admissible H b1) q'
  exact ⟨β, b1, inj hEmbedding6 q hTransformedCondition (by rw [← expMap K H c hEmbedding6 q, ← expMap K H c hEmbedding6 hTransformedCondition, map_mul9, complexMatrix_intMatrix_eq, ← hMRelation, ← hNRelation, hBetaRelation n1]),
    fun N w r η C v h => mem_level_of_compatible H lv (ξ := translateFamily D a' w η) C v (m1.trans n1.symm) (hMSpec.trans hNSpec.symm)
      (fun i => (p _ _ (C.2.2.1 i).1 (h i)).1) (fun i => (p _ _ (C.2.2.1 i).1 (h i)).2) b1 b2⟩
include bs finiteIndex
variable (hRowCurrent : K.IsComponentwiseRelated c k θ θ) (t : ParameterFiberPair c.σ (K.IsComponentwiseRelated · k θ θ)) (hPos13 : 0 < N) (v : 3 ∣ N)
include hRowCurrent t hPos13 v
theorem sector_and_auxiliary_inputs (q : padicGL D a) (q' : padicGL D a') (h : ∀ w f f', k ∣ w → TaggedMatrixRank D w f → D.IsAutomorphicForm N w f' → K.J c w f f' →
    ∃ F, K.J d w F (certificateBoxes D (realMatrix a) w f') ∧ K.J d w F (certificateBoxes D (realMatrix a') w f')) : ∃ β ∈ D.level2 N, a = castMap2 β * a' := by
  have p : ∀ w f', k ∣ w → D.IsAutomorphicForm N w f' → certificateBoxes D (realMatrix a) w f' =ᶠ[𝓝[D.X] d.y'] certificateBoxes D (realMatrix a') w f' := fun w f' u m => by
    obtain ⟨f, z, -⟩ := exists_conjugate_family_matching H B hRowCurrent t (ι := Unit) (fun _ => u) fun _ => tagged_of_homogeneous H finiteIndex hPos13 m
    obtain ⟨F, j, j'⟩ := h w _ f' u (z ()).1 m (z ()).2
    exact ((properties_and_iff H j).2.2.2 _).1 j'
  obtain ⟨β, -, b, z⟩ := exists_congruence_relating (K := K) H lv B hEmbedding6 c q q' d.ok.2.1 fun i => p _ _ dvd_rfl (homogeneous_mono_level v (B.2.2.1 i))
  obtain ⟨j, r, η, C⟩ := bs D N k hPos13 v B.2.1
  exact ⟨β, z _ _ _ η C v fun i => p _ _ (dvd_mul_right k j) (C.2.2.1 i), b⟩
theorem degreeCompatible_unique_mod (h : DegreeCompatible K k c N g a) (h' : DegreeCompatible K k c N g a') : ∃ β ∈ D.level2 N, a = castMap2 β * a' :=
  sector_and_auxiliary_inputs H lv finiteIndex bs B hEmbedding6 hRowCurrent t hPos13 v h.1 h'.1 fun w f f' p q m j => ⟨_, h.2 w f f' p q m j, h'.2 w f f' p q m j⟩
theorem isActiveSlot (hx : x ∈ D.X) : (∃ d, eligible K k θ c N d ∧ d.y = x) ∧ ∃ d, eligible K k θ c N d ∧ d.y' = x := by
  obtain ⟨j, r, η, C⟩ := bs D N k hPos13 v B.2.1
  have R := fun i => tagged_of_homogeneous H finiteIndex hPos13 (C.2.2.1 i)
  obtain ⟨ξ, x1, hXiSpec⟩ := exists_conjugate_family_matching H B hRowCurrent t (fun _ => dvd_mul_right k j) R
  have key : ∀ d : HasBoundedDuplicationModel D, d.σ = c.σ → K.IsComponentwiseRelated d k θ θ → (∀ i, K.J d (k * j) (ξ i) (η · i)) → eligible K k θ c N d :=
    fun d s hRowNext p => ⟨s, hRowNext, fun w f f' u m m' J => by
      obtain ⟨F, f1, f2⟩ := exists_conjugate_family_matching H B hRowCurrent t (w := fun o : Option (Fin r) => o.elim w fun _ => k * j)
        (f' := fun o => o.elim f' fun i => (η · i)) (Option.forall.2 ⟨u, fun _ => dvd_mul_right k j⟩)
        (Option.forall.2 ⟨tagged_of_homogeneous H finiteIndex hPos13 m', R⟩)
      obtain ⟨d', d1, d2, d3, hDegree17⟩ := f2 _ d.ok.1
      obtain ⟨β, b1, b2, -, hBetaSpec⟩ := exists_congruence_relating_pairs H B hEmbedding6 d3 (s.trans d1.symm) d2.symm hRowNext
      have b := mem_level_of_compatible H lv (ξ := fun y i => ξ i y) C v (s.trans d1.symm) d2.symm (fun i => congr_eqOn2 H (hDegree17 (some i)) (eqOn_of_eventuallyEq3 H
        (f1 _).1.1 (x1 i).1.1 c.ok.1 ((j_left_iff_eventuallyEq K H.hBlockEnd (f1 (some i)).2).1 (x1 i).2)) fun _ _ => rfl) p b1 b2
      exact (hBetaSpec w f f' u).2 (congr_eqOn2 H (hDegree17 none) (eqOn_of_eventuallyEq3 H (f1 _).1.1 m.1 c.ok.1 ((j_left_iff_eventuallyEq K H.hBlockEnd (f1 none).2).1 J))
        fun y hy => ((modular_eq_iff_slash_fixed H b hy).1 (m'.2 β b y hy)).symm)⟩
  obtain ⟨η', hEtaPrimeSpec, y2⟩ := up H B hRowCurrent (fun x hx => (t x hx).2) (fun _ => dvd_mul_right k j) fun i => (x1 i).1
  exact ⟨(hXiSpec x hx).imp fun d h => ⟨key d h.1 h.2.2.1 h.2.2.2, h.2.1⟩, (y2 x hx).imp fun d h => ⟨key d h.1.1 h.1.2.2 fun i =>
    congr_eqOn2 H (h.2 i) (fun _ _ => rfl) (eqOn_of_eventuallyEq3 H (hEtaPrimeSpec i).1.1 (R i).1 c.ok.2.1 (((properties_and_iff H (hEtaPrimeSpec i).2).2.2.2 _).1 (x1 i).2)), h.1.2.1⟩⟩

omit B hEmbedding6 hRowCurrent t hPos13 v in
theorem hkReal (hRowConsistency : discLiftingCriterion) : LevelTransport := by
  intro D K k r θ B e c hEmbedding6 he hRowCurrent t
  classical
  have ex : ∀ N g, ∃ a, padicGL D g → padicGL D a ∧ (0 < N → 3 ∣ N → DegreeCompatible K k c N g a) := fun N g => by
    by_cases h : padicGL D g ∧ 0 < N ∧ 3 ∣ N
    · obtain ⟨d, ⟨d1, d2, d3⟩, hDegree17⟩ := (isActiveSlot H lv finiteIndex bs B hEmbedding6 hRowCurrent t h.2.1 h.2.2 ((hZero5 H h.1).2 _ c.ok.1)).1
      obtain ⟨a, q, -, -, p⟩ := (hRowConsistency D K k r θ B e c hEmbedding6 he hRowCurrent t).2 g d h.1 d1 hDegree17 d2
      exact ⟨a, fun _ => ⟨q, fun _ _ => ⟨q, by
        rintro _ f f' ⟨j, rfl⟩ m m' J
        exact p j f f' (d3 _ f f' (dvd_mul_right k j) m m' J)⟩⟩⟩
    · exact ⟨g, fun q => ⟨q, fun a b => (h ⟨q, a, b⟩).elim⟩⟩
  choose ν hν using ex
  have U := fun N g a a' (hPos13 : 0 < N) (v : 3 ∣ N) => degreeCompatible_unique_mod (g := g) (a := a) (a' := a') H lv finiteIndex bs B hEmbedding6 hRowCurrent t hPos13 v
  refine ⟨ν, ⟨fun N g q => ⟨(hν N g q).1, fun N' hPos13 v u => U N g _ _ (Nat.pos_of_dvd_of_pos u hPos13) v
      (((hν N' g q).2 hPos13 (v.trans u)).le u) ((hν N g q).2 (Nat.pos_of_dvd_of_pos u hPos13) v)⟩, fun N g g' hPos13 v q q' => ?_,
    fun N hPos13 v γ m => ⟨?_, ?_⟩, fun δ p hp q z => ?_⟩,
    fun N j f f' g hPos13 v q => ((hν N g q).2 hPos13 v).2 _ f f' (dvd_mul_right k j)⟩
  · obtain ⟨d, d0, h⟩ := exists_level_homogeneous_action (K := K) H lv finiteIndex B (hν N g q).1 hPos13
    refine ⟨_, mul_pos hPos13 d0, dvd_mul_right N d, fun M M0 u => ?_⟩
    have p := (hν M g' q').2 M0 ((v.mul_right d).trans u)
    simp only [mul_assoc]
    exact U N _ _ _ hPos13 v ((hν N _ (mul_mem7 H q q')).2 hPos13 v) ⟨mul_mem7 H (hν N g q).1 p.1, fun w f f' s m m' J =>
      congr_eqOn2 H (p.2 w _ _ s (taggedRank_action (K := K) H B s m q) (homogeneous_mono_level u (h w f' s m')) (((hν N g q).2 hPos13 v).2 w f f' s m m' J))
        (fun _ => slash_slash_eq_mul H q') fun _ => slash_slash_eq_mul H p.1⟩
  · have p := (hν N _ (congruence_mem_admissible H m)).2 hPos13 v
    have s : ∀ i, ∀ x ∈ D.X, certificateBoxes D (realMatrix (castMap2 γ)) k (θ · i) x = θ x i := fun i x hx => by rw [action_realMatrix_cast, slash_eq_of_invariant H.cn (B.2.2.1 i) m hx]
    obtain ⟨β, b, z, -⟩ := exists_congruence_relating (K := K) H lv B hEmbedding6 c p.1 (congruence_mem_admissible H m) c.ok.2.1 fun i => ((properties_and_iff H (p.2 _ _ _ dvd_rfl (theta_coord_isModular H B i)
      (homogeneous_mono_level v (B.2.2.1 i)) (hRowCurrent i))).2.2.2 _).1 (congr_eqOn2 H (hRowCurrent i) (fun x hx => (s i x hx).symm) fun x hx => (s i x hx).symm)
    exact ⟨_, mul_mem b m, z.trans (map_mul7 β γ).symm⟩
  · obtain ⟨u, u1, -, hUSpec, -, hUConclusion⟩ := post K H c (congruence_mem_admissible H m)
    obtain ⟨d, ⟨d1, d2, d3⟩, hDegree17⟩ := (isActiveSlot H lv finiteIndex bs B hEmbedding6 hRowCurrent t hPos13 v u.ok.2.1).2
    obtain ⟨-, β, b, -, -, p⟩ := H.un D K k r θ B e u d θ hEmbedding6 (fun i => (hUConclusion _ _ _ (B.2.2.1 i).1).2 (congr_eqOn2 H (hRowCurrent i)
      (fun _ _ => rfl) fun x hx => by rw [action_realMatrix_cast, slash_eq_of_invariant H.cn (B.2.2.1 i) m hx])) (d1.trans u1.symm) hDegree17 d2
    simp only [map_mul7]
    refine ⟨β, b, U N _ _ _ hPos13 v ((hν N _ (congruence_mem_admissible H b)).2 hPos13 v) ⟨congruence_mem_admissible H m, ?_⟩⟩
    rintro _ f f' ⟨j, rfl⟩ n n' J
    exact (hUConclusion _ _ _ n'.1).1 (action_realMatrix_cast (γ := β) ▸ (p j f f').1 (d3 _ f f' (dvd_mul_right k j) n n' J))
  obtain ⟨d, d1, rfl, d3⟩ := (t p hp).1
  have hSigmaFixesEntries : ∀ i j, d.σ (e i j) = e i j := d1 ▸ he
  obtain ⟨δ', q', -, p1, p2⟩ := (hRowConsistency D K k r θ B e d hEmbedding6 hSigmaFixesEntries d3 (d1 ▸ t)).2 δ d q rfl z.symm d3
  have ch := (H.compact_projection_laws D e hEmbedding6).2.2.1 d hSigmaFixesEntries
  refine ⟨δ', d.h, q', d.ok.2.2.1, ch, ?_, fun N hPos13 v => ?_⟩
  · rw [show (e * realMatrix δ').map ofReal = e.map ofReal * ratMatrixToComplex D δ' from Matrix.map_mul (f := ofRealHom),
      show (e * realMatrix δ).map ofReal = e.map ofReal * ratMatrixToComplex D δ from Matrix.map_mul (f := ofRealHom), ← expMap K H c hEmbedding6 q, ← expMap K H c hEmbedding6 q',
      mul_assoc, ← ch, ← mul_assoc, p1, mul_assoc]
  have p := (hν N δ q).2 hPos13 v
  obtain ⟨n, n0, h⟩ := exists_level_homogeneous_action (K := K) H lv finiteIndex B p.1 hPos13
  obtain ⟨d', ⟨e1, e2, hDPrimeSpec⟩, hDPrimeRelation⟩ := (isActiveSlot H lv finiteIndex bs B hEmbedding6 hRowCurrent t (mul_pos hPos13 n0) (v.mul_right n) hp).1
  obtain ⟨κ, hKappaMem, -, -, hKappaRelation⟩ := exists_congruence_relating_pairs H B hEmbedding6 d3 (e1.trans d1.symm) hDPrimeRelation e2
  have hKappaProperty := congruence_mem_admissible H hKappaMem
  obtain ⟨β, b, y⟩ := sector_and_auxiliary_inputs (d := d) H lv finiteIndex bs B hEmbedding6 hRowCurrent t hPos13 v (mul_mem7 H p.1 hKappaProperty) (mul_mem7 H hKappaProperty q') fun w f f' s m m' J =>
    ⟨certificateBoxes D (realMatrix δ) w f, congr_eqOn2 H ((hKappaRelation _ _ _ s).1 (hDPrimeSpec _ _ _ s (taggedRank_action (K := K) H B s m q) (h w f' s m') (p.2 w f f' s m m' J)))
      (fun _ _ => rfl) fun x hx => by rw [← action_realMatrix_cast, slash_slash_eq_mul H hKappaProperty hx], by
      obtain ⟨j, rfl⟩ := id s
      exact congr_eqOn2 H (p2 j _ _ ((hKappaRelation _ _ _ s).1 (hDPrimeSpec _ _ _ s m (homogeneous_mono_level (dvd_mul_right N n) m') J))) (fun _ _ => rfl)
        fun x hx => by rw [← action_realMatrix_cast, slash_slash_eq_mul H q' hx]⟩
  exact ⟨κ, hKappaMem, β, b, by rw [map_mul7, mul_assoc (castMap2 β), ← y, mul_assoc, show castMap2 κ * castMap2 κ⁻¹ = 1 from (L.cast_integral_matrix_inv_products κ).1, mul_one]⟩

omit H B hEmbedding6 hRowCurrent t hPos13 v in
theorem hkBound6 (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hcLe2 : torsionLevelFromThreeBounds) (hBlockEnd : ConjugationDataLaws) (hCompactProjection : CompactProjectionLaws) (it : ChartAnalyticityLaws) (rk : ModularAlgebraicityLaws) (un : PolyGrowthCongruentIsUnipotent) (ignoreExtra : ContinuationAlongContractible) (shiftedVertexProduct : TraceBallsContractibleAndCovering) (el : SpecialPointStructure2)
    (hRowConsistency : discLiftingCriterion) : LevelTransport := hkReal ⟨cn, hcLe2, hBlockEnd, hCompactProjection, it, rk, un, ignoreExtra, shiftedVertexProduct, el⟩ lv finiteIndex bs hRowConsistency

end PureShimura2.scaleFactor5.DominatesLogIterates
