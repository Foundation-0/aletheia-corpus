/- Reading edition
Shows rational projections commute with admissible matrices and produces unipotent twists
intertwining them, then builds the ring of convergent complex families modulo eventually
vanishing ones to pass matrix identities to limits.
-/

import P.PureShimura.I.IntertwiningUnitsForProjectedActions
import P.PureShimura.R.RationalStructureOfDomainProjection
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ProjectionLimits
open Matrix Complex Filter Topology PureShimura2.L ProjectionAlgebra
variable {D : Datum2} {e : SquareMatrix D.n ℝ}

theorem slotOf (hProjLaws : CompactProjectionLaws) (h : IsCompactFactorProjection D e) : IsAdCompatible e := ⟨(hProjLaws D e h).1, fun v => Matrix.map_injective ofReal_injective (by
    have := ((hProjLaws D e h).2.1 (permutationTags v)).1
    rw [← complexify_mulVec2, ad_complexify, ad_complexify] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this), RationalProjection2.ad_mul_proj_eq hProjLaws h⟩
theorem hull2 (minLie : F.MinimalLieDomainProperties) (D : Datum2) : ∃ V, D.IsMinimalLie V D.y₀ ∧ D.subspaceSlice V D.y₀ = D.X := by
  obtain ⟨V, -, t, s⟩ := (minLie D ⊤ D.y₀).1 ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
  exact ⟨V, t, s.trans (Set.ext fun _ => ⟨And.left, fun m => ⟨m, mem_realSpan_top⟩⟩)⟩
theorem hFlatRep (el : SpecialPointStructure2) (h : IsCompactFactorProjection D e) {V} (t : D.IsMinimalLie V D.y₀) (s : D.subspaceSlice V D.y₀ = D.X) (x) : e *ᵥ x ∈ project2 V :=
  Submodule.span_le.2 (fun y hy => realSpan_le_realSpan_iff.2 ((el D).2.2.2.2 V t s y hy).1 (admissible_minimal_subspace hy).2.2) (h.2 x).1
theorem adjoin_eq_ev (h : IsCompactFactorProjection D e) : Algebra.adjoin ℝ (Set.range fun x => ad D.L ℝ (e *ᵥ x)) = Algebra.adjoin ℝ (ad D.L ℝ '' D.X) :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (adLinear D.L ℝ)) |>.2
      (fun y hy => Algebra.subset_adjoin (R := ℝ) ⟨y, hy, rfl⟩) (h.2 x).1))
    (Algebra.adjoin_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, congrArg _ (h.1 y hy)⟩))
theorem fourPermutations (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (h : IsCompactFactorProjection D e) (K : Type) [CommRing K] [Algebra ℝ K] [Algebra ℚ K] {g} (a : padicGL D g) :
    ratMatrixMap K g * e.map (algebraMap ℝ K) = e.map (algebraMap ℝ K) * ratMatrixMap K g := by
  obtain ⟨e', i, -, b, -⟩ := hIdempotentExists D
  have := congrArg (algebraMap ℝ K).mapMatrix (b _ ((el D).2.1 g a).2.1)
  rwa [map_mul, map_mul, ← RationalProjection2.proj_unique flip_conjugate_holds h i, show realMatrix g = ratMatrixMap ℝ g from rfl, algebraMap_mapMatrix_ratMap] at this

theorem exists_twist_commuting_projection (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (fx : CommutationCriterion) (slotDegree : LiftingStatement3) (minLie : F.MinimalLieDomainProperties) (he : IsCompactFactorProjection D e) {K : Type} [CommRing K] [Algebra ℝ K]
    [Algebra ℚ K] {c U} (cm : D.IsSpecialPoint c) (hU : U ∈ 𝓝[D.X] c) {p} (hp : p = e.map (algebraMap ℝ K)) (η : Vec2 D.n ℝ → SquareMatrix D.n K)
    (h1 : ∀ q ∈ U, N.isAutomorphismMatrix D (η q) ∧ η q * p = p * η q) (h2 : ∀ g, padicGL D g → ∀ q ∈ U, realMatrix g *ᵥ q ∈ U → realMatrix g *ᵥ c ∈ U →
      η (realMatrix g *ᵥ q) * ratMatrixMap K g * (η q)⁻¹ * p = η (realMatrix g *ᵥ c) * ratMatrixMap K g * (η c)⁻¹ * p) :
    ∃ u, N.isAutomorphismMatrix D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, padicGL D g → U ∈ 𝓝[D.X] (realMatrix g *ᵥ c) → η (realMatrix g *ᵥ c) * ratMatrixMap K g * (η c)⁻¹ * u * p = u * ratMatrixMap K g * p := by
  obtain ⟨V, t, s⟩ := hull2 minLie D
  have hCMem4 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have slot6 := slotOf flip_conjugate_holds he
  have hProp : IsAdCompatible p := hp ▸ slot6.map (algebraMap ℝ K)
  have G : ∀ g, padicGL D g → ratMatrixMap K g * p = p * ratMatrixMap K g := fun g a => hp ▸ fourPermutations hIdempotentExists flip_conjugate_holds el he K a
  have C : ∀ g, padicGL D g → ∀ q ∈ U, ∀ q' ∈ U, η q' * ratMatrixMap K g * (η q)⁻¹ * p = p * (η q' * ratMatrixMap K g * (η q)⁻¹) := fun g a q m q' m' => by
    rw [mul_assoc, inv_commute_of_commute (h1 q m).1 (h1 q m).2, ← mul_assoc, mul_assoc (η q'), G g a, ← mul_assoc, (h1 q' m').2]
    simp only [mul_assoc]
  refine exists_unit_intertwining_projection el slotDegree fx t s slot6 (hFlatRep el he t s) cm hU hp G {1} (fun b hb k => ?_) (fun g => η (realMatrix g *ᵥ c) * ratMatrixMap K g * (η c)⁻¹) fun g a m =>
    ⟨mul_mem6 (mul_mem6 (h1 _ m).1 (mapMatrix_mem (algebraMap ℚ K) (isAutomorphism_of_arithmetic el a))) (inv_mem2 (h1 c hCMem4).1), C g a c hCMem4 _ m, fun g' a' m' m'' => ?_,
      fun q hq f => ?_⟩
  · obtain ⟨e', i, -, -, n⟩ := hIdempotentExists D
    rw [← RationalProjection2.proj_unique flip_conjugate_holds he i, ← adjoin_eq_ev he] at n
    refine (n V t s).2 b hb fun b' hb' => ?_
    have := k 1 rfl b' hb'
    rwa [one_mul, slot6.stabilizer_proj_eq_of_cond_indep (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hb'), mul_assoc, trace_mul_comm] at this
  · rw [ratMatrixToReal_mul, ← mulVec_mulVec] at m'' ⊢
    rw [mul_assoc _ _ p, mul_assoc (_ * _ * _) _ p, C g' a' c hCMem4 _ m', ← mul_assoc _ p, ← h2 g a _ m' m'' m, mul_assoc _ p,
      ← C g' a' c hCMem4 _ m', map_mul]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (h1 _ m').1.1]
  · have k := h2 g a q hq (f.symm ▸ hq) m
    rw [f] at k
    refine ⟨fun ε i => ?_, fun x _ => ⟨_, AdPolynomialCompatible.conj hProp (h1 q hq).1 (h1 q hq).2 (by rw [mul_assoc, G g a]) (by
      rw [mul_assoc _ _ p, C g a c hCMem4 _ m]) ?_ (AdPolynomialCompatible.self hProp (G g a).symm)⟩⟩
    · rw [i, Matrix.map_one _ (map_zero _) (map_one _), one_mul, one_mul, ← k, C g a q hq q hq, ← mul_assoc, ← mul_assoc,
        ← (h1 q hq).2, trace_mul_comm, mul_assoc (η q), nonsing_inv_mul_cancel_left _ _ (h1 q hq).1.1, hp, ← algebraMap_mapMatrix_ratMap (F := ℝ),
        AddMonoidHom.map_trace (algebraMap ℝ K)]
      exact congrArg trace (map_mul (algebraMap ℝ K).mapMatrix _ _).symm
    · rw [← C g a c hCMem4 _ m, ← k, C g a q hq q hq, mul_assoc, nonsing_inv_mul_cancel_right _ _ (h1 q hq).1.1, ← mul_assoc,
        ← (h1 q hq).2, mul_assoc]

variable {ι : Type} (𝓕 : Filter ι)
def ApproximableFamily : Subalgebra ℝ (ι → ℂ) where
  carrier := {f | ∃ a, Tendsto f 𝓕 (𝓝 a)}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  algebraMap_mem' := fun r => ⟨r, tendsto_const_nhds⟩
def negligibleIdeal : Ideal (ApproximableFamily 𝓕) where
  carrier := {f | ∀ᶠ i in 𝓕, f.1 i = 0}
  add_mem' := fun a b => (a.and b).mono fun i k => (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c _ a => a.mono fun i k => (congrArg (c.1 i * ·) k).trans (mul_zero _)
def convergentEval (i : ι) : ApproximableFamily 𝓕 →+* ℂ := (Pi.evalRingHom _ i).comp (ApproximableFamily 𝓕).val.toRingHom
abbrev mk := Ideal.Quotient.mk (negligibleIdeal 𝓕)
variable {𝓕} {n : ℕ}
theorem mapMatrix_mk_eq_iff (A B : SquareMatrix n (ApproximableFamily 𝓕)) : (mk 𝓕).mapMatrix A = (mk 𝓕).mapMatrix B ↔
    ∀ᶠ i in 𝓕, (convergentEval 𝓕 i).mapMatrix A = (convergentEval 𝓕 i).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all]
  exact forall₂_congr fun a b => Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun i => sub_eq_zero))
theorem lift {M : ι → SquareMatrix n ℂ} {a} (h : Tendsto M 𝓕 (𝓝 a)) : ∃ A : SquareMatrix n (ApproximableFamily 𝓕), ∀ i, (convergentEval 𝓕 i).mapMatrix A = M i :=
  ⟨of fun j k => ⟨(M · j k), _, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) k⟩, fun _ => rfl⟩
theorem ultralimitFiltration (A : SquareMatrix n (ApproximableFamily 𝓕)) : ∃ a, Tendsto (fun i => (convergentEval 𝓕 i).mapMatrix A) 𝓕 (𝓝 a) :=
  ⟨of fun j k => (A j k).2.choose, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => (A j k).2.choose_spec⟩
theorem exists_mapMatrix_lift (a : SquareMatrix n (ApproximableFamily 𝓕 ⧸ negligibleIdeal 𝓕)) : ∃ A, (mk 𝓕).mapMatrix A = a :=
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
theorem homogeneous_mapMatrix_iff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : SquareMatrix D.n R) : harm D.L (f.mapMatrix A) ↔ ∀ j,
    f.mapMatrix (A * ad D.L R (Pi.single j 1)) = f.mapMatrix (ad D.L R (A *ᵥ Pi.single j 1) * A) := by
  simp only [map_mul, ad_map_ringHom, ← mapMatrix_mulVec_comp, comp_single_one2]
  refine ⟨fun h j => h _, fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem homogeneous_mk_iff_eventually (A : SquareMatrix D.n (ApproximableFamily 𝓕)) : harm D.L ((mk 𝓕).mapMatrix A) ↔ ∀ᶠ i in 𝓕, harm D.L ((convergentEval 𝓕 i).mapMatrix A) := by
  simp only [homogeneous_mapMatrix_iff, mapMatrix_mk_eq_iff, eventually_all]
theorem mapMatrix_ratCast {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (g : SquareMatrix n ℚ) :
    f.mapMatrix (ratMatrixMap R g) = ratMatrixMap S g := Matrix.ext fun _ _ =>
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
theorem tendsto_inv_one {M : ι → SquareMatrix n ℂ} (h : Tendsto M 𝓕 (𝓝 1)) : Tendsto (fun i => (M i)⁻¹) 𝓕 (𝓝 1) := by
  have := (continuousAt_matrix_inv (1 : SquareMatrix n ℂ) (by rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℂˣ))).tendsto.comp h
  rwa [inv_one] at this

theorem arg (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (fx : CommutationCriterion) (slotDegree : LiftingStatement3) (minLie : F.MinimalLieDomainProperties) : CocycleCorrection := by
  intro D e ι 𝓕 h c he cm U hU UX h1 h2
  rcases eq_or_neBot 𝓕 with rfl | nb
  · exact ⟨fun _ => 1, tendsto_bot, eventually_bot, fun _ _ _ => eventually_bot⟩
  have hCMem4 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  choose! H hH using fun q m => lift (h1 q m).1
  choose! H' hInvEq7 using fun q m => lift (tendsto_inv_one (h1 q m).1)
  obtain ⟨E, e1, e2⟩ : ∃ E : SquareMatrix D.n (ApproximableFamily 𝓕), (∀ i, (convergentEval 𝓕 i).mapMatrix E = e.map ofReal) ∧
    (mk 𝓕).mapMatrix E = e.map (algebraMap ℝ _) := ⟨e.map (algebraMap ℝ _), fun _ => rfl, rfl⟩
  have hCastEq : ∀ g, ratMatrixMap ℂ g = ratMatrixToComplex D g := fun g => Matrix.ext fun _ _ => (ofReal_ratCast _).symm
  have hMulInv : ∀ q ∈ U, (mk 𝓕).mapMatrix (H q) * (mk 𝓕).mapMatrix (H' q) = 1 := fun q m => by
    rw [← map_mul, ← map_one (mk 𝓕).mapMatrix, mapMatrix_mk_eq_iff]
    exact (h1 q m).2.mono fun i k => by rw [map_mul, map_one, hH q m, hInvEq7 q m, mul_nonsing_inv _ k.1.1]
  obtain ⟨u, u1, hU2, hU3, u4⟩ := exists_twist_commuting_projection hIdempotentExists flip_conjugate_holds el fx slotDegree minLie he cm hU e2 (fun q => (mk 𝓕).mapMatrix (H q))
    (fun q m => ⟨⟨isUnit_det_of_right_inverse (hMulInv q m), (homogeneous_mk_iff_eventually _).2 ((h1 q m).2.mono fun i k => (hH q m i).symm ▸ k.1.2)⟩, by
      rw [← map_mul, ← map_mul, mapMatrix_mk_eq_iff]
      exact (h1 q m).2.mono fun i k => by rw [map_mul, map_mul, hH q m, e1, k.2]⟩) fun g a q m m' m'' => by
      rw [inv_eq_right_inv (hMulInv q m), inv_eq_right_inv (hMulInv c hCMem4), ← mapMatrix_ratCast (mk 𝓕)]
      simp only [← map_mul, mapMatrix_mk_eq_iff]
      exact (h2 g a q m m' m'').mono fun i k => by simp only [map_mul, hH _ m', hH _ m'', hInvEq7 q m, hInvEq7 c hCMem4, e1, mapMatrix_ratCast, hCastEq, k]
  obtain ⟨v, hInvEq⟩ := exists_mapMatrix_lift u⁻¹
  obtain ⟨u, rfl⟩ := exists_mapMatrix_lift u
  obtain ⟨a, ha⟩ := ultralimitFiltration u
  obtain ⟨b, hb⟩ := ultralimitFiltration v
  have v0 := mul_nonsing_inv _ u1.1
  rw [← hInvEq, ← map_mul, ← map_one (mk 𝓕).mapMatrix, mapMatrix_mk_eq_iff] at v0
  rw [← map_mul, ← map_mul, mapMatrix_mk_eq_iff] at hU2
  rw [← map_one (mk 𝓕).mapMatrix, ← map_sub, ← map_mul, mapMatrix_mk_eq_iff] at hU3
  have v1 := (homogeneous_mk_iff_eventually _).1 u1.2
  simp only [map_mul, map_sub, map_one, e1] at v0 hU2 hU3
  have hEventuallyEq : ∀ g, padicGL D g → U ∈ 𝓝[D.X] (realMatrix g *ᵥ c) → ∀ᶠ i in 𝓕, h (realMatrix g *ᵥ c) i * ratMatrixToComplex D g * (h c i)⁻¹ * (convergentEval 𝓕 i).mapMatrix u *
      e.map ofReal = (convergentEval 𝓕 i).mapMatrix u * ratMatrixToComplex D g * e.map ofReal := fun g k m => by
    have := u4 g k m
    rw [inv_eq_right_inv (hMulInv c hCMem4), ← mapMatrix_ratCast (mk 𝓕)] at this
    simp only [← map_mul, mapMatrix_mk_eq_iff] at this
    simpa only [map_mul, hH _ (mem_of_mem_nhdsWithin (((el D).2.1 g k).2.1.2 c cm.1) m), hInvEq7 c hCMem4, e1, mapMatrix_ratCast, hCastEq] using this
  refine ⟨_, ?_, (v0.and (v1.and hU2)).mono fun i k => ⟨⟨isUnit_det_of_right_inverse k.1, k.2.1⟩, k.2.2⟩, hEventuallyEq⟩
  have a2 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (ha.const_mul _) hU2
  have a3 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) tendsto_const_nhds hU3
  obtain ⟨V, t, s⟩ := hull2 minLie D
  have slot6 := slotOf flip_conjugate_holds he
  have hFixed : a * e.map ofReal = e.map ofReal := (slotDegree D V ℝ ℂ e t s slot6.id (fun x => ⟨slot6.l x, slot6.r x, hFlatRep el he t s x⟩) c cm.1 _
    self_mem_nhdsWithin _ (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 c (one_mulVec c)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_mem_nhdsWithin_iff.2 hU)))).1 a
    ⟨isUnit_det_of_right_inverse (tendsto_nhds_unique_of_eventuallyEq (ha.mul hb) tendsto_const_nhds v0), fun x =>
      tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (((((adLinear D.L ℂ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)).tendsto a).comp ha).mul ha) (v1.mono fun i k => k x)⟩
    (fun α ⟨⟨y, _, x, k⟩, o⟩ => by
      have x1 := ((el D).2.1 α k.1).2.1.2 c cm.1
      have := tendsto_nhds_unique_of_eventuallyEq (((((h1 _ (mem_of_mem_nhdsWithin x1 (o x1))).1.mul_const _).mul
        (tendsto_inv_one (h1 c hCMem4).1)).mul ha).mul_const _) ((ha.mul_const _).mul_const _) (hEventuallyEq α k.1 (o x1))
      have g : ratMatrixMap ℂ α * e.map ofReal = e.map ofReal * ratMatrixMap ℂ α := fourPermutations hIdempotentExists flip_conjugate_holds el he ℂ k.1
      show a * (e.map ofReal * ratMatrixMap ℂ α) = e.map ofReal * ratMatrixMap ℂ α * a
      rw [← g, mul_assoc, ← a2, hCastEq, ← mul_assoc, ← this, one_mul, mul_one, mul_assoc]) a2
  rwa [show a = 1 by rw [mul_sub, mul_one, hFixed] at a3; exact sub_left_injective a3] at ha

end PureShimura2.scaleFactor5.ProjectionLimits
