/- Reading edition
Produces finite families of cusp data covering a rational subdomain up to congruence
translates and lifts rational automorphisms congruent to one into integral congruence
subgroups.
-/

import P.PureShimura.R.RationalSubdatumEmbeddings
import P.PureShimura.T.TransportOfCuspDataByGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.Y
open Matrix
open PureShimura2.L (hgZero2 cast_integral_matrix_inv_products cast_integral_matrix_mul)
theorem exists_finite_cusp_cover (red : AdaptedPolynomialBasis) (periodLinearMap : F.FiniteTranslatesMeetingReducedSet) (cn : ProjectiveThetaImageInvariance) (homogeneous4 : automorphicFormsClosure) (bp : finiteCover) (D : Datum2) (M : ℕ) (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) (M0 : 0 < M)
    (h : D.TorsionMatrixCompatibility U y) : ∃ 𝒞 : Set D.NilpotentConeData, 𝒞.Finite ∧ (∀ x ∈ D.subspaceSlice U y, ∃ γ ∈ D.level2 M, act2 γ '' D.subspaceSlice U y = D.subspaceSlice U y ∧
      ∃ a ∈ 𝒞, act2 γ x ∈ a.set) ∧ ∀ a ∈ 𝒞, a.K ⊆ D.subspaceSlice U y ∧ (∀ j, matrixCentralizer (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.IsAutomorphicForm M k f ∧ ActiveKeysBounded a k f := by
  have hLData := L.domain_automorphism_properties3
  have lv := L.canonical_heights_holds3
  have hReduce := L.lie_domain_transport_by_isomorphism2
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.level2 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.level2 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : IntGL D.n, (realMatrix (castMap2 γ)).mulVec = act2 γ := fun γ => by
    rw [show realMatrix (castMap2 γ) = hgZero2 ℝ γ by ext; simp [realMatrix, castMap2]]; rfl
  have hGammaAction := fun γ : D.level2 3 => hReduce D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 hCombined3 using fun p : IntGL D.n × D.level2 3 => bp D M p.1 c _ _ M0 c0 (hGammaAction p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, hTFinite, hImageEq⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : IntGL D.n × D.level2 3 | p.1 ∈ PP ∧ (act2 p.2.1 '' D.subspaceSlice U y ∩ {x | D.IntegralChangeOfBasis p.1 c x}).Nonempty})
    (f := fun p => (p.1, act2 p.2.1 '' D.subspaceSlice U y, hgZero2 (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => periodLinearMap D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, transportCuspData hLData (ib _ p.2.2) '' 𝒞 p, hTFinite.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := hImageEq.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ act2 p.2.1 '' D.subspaceSlice U y = act2 γ '' D.subspaceSlice U y ∧ hgZero2 (ZMod M) p.2.1 = hgZero2 (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (act2 γ x) (by rw [← (hGammaAction p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, by rw [L.arithmeticAction_mul_apply, ← e1, ← L.arithmeticAction_mul_apply, inv_mul_cancel, L.arithmeticAction_one_apply], _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := cast_integral_matrix_mul (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (cast_integral_matrix_inv_products _).2, ← L.cast_integral_matrix_one] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← arithmeticAction_mul2]
      exact (congrArg (D.IsAdjointDomainShift · _ _) (transport_shift_eq hLData (ib _ p.2.2) a _)).mpr (shift_transport_automorph hLData (ib _ p.2.2) a _ (a.hCompact2.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨hScaledLe, hTagCapacity, k, f, hTraceLift, hf, l⟩ := hCombined3 p a ha
    refine ⟨?_, fun j => ?_, k, _, hTraceLift, ((homogeneous4 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      transport_activeKeys hLData cn homogeneous4 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (hGammaAction p.2).2.1.ge (hScaledLe hx)
      rwa [q, arithmeticAction_mul2, inv_mul_cancel, arithmeticAction_one5]
    · obtain ⟨x, hx, e⟩ := hTagCapacity j
      have : matrixCentralizer ((transportCuspData hLData (ib _ p.2.2) a).N j) = hgZero2 ℚ p.2.1⁻¹ *ᵥ matrixCentralizer (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (castMap2 p.2.1).mulVecLin x = hgZero2 ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (cast_integral_matrix_inv_products _).2, one_mulVec]
end PureShimura2.EntrywiseAnalyticAt.Y
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (FrameworkConditions isIrreducibleDatum AdmissibleExtension)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open scaleFactor5.SpanProjection (IsAdCompatible)

variable {H D : Datum2} {z : Vec2 D.n ℝ} {q : ℝ} {x : Vec2 H.n ℝ}
theorem IsEquivariantEmbedding2.twistMatrix {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : IsEquivariantEmbedding2 H D φ z q) (y : Vec2 H.n ℝ) : twistMatrix D.L (φ *ᵥ y + z) * φ = φ * twistMatrix H.L y :=
  intertwines_add intertwines_one2 (intertwines_smul _ (intertwines_sq (h.ad_affine_intertwines y)))
theorem IsEquivariantEmbedding2.extendModuli {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : IsEquivariantEmbedding2 H D φ z q) (y : Vec2 H.n ℝ) :
    φᵀ * extendModuli D.L (φ *ᵥ y + z) * φ = q • extendModuli H.L y := by
  rw [L.extendModuli, L.extendModuli, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, h.twistMatrix, ← Matrix.mul_assoc, h.killingMatrix2,
    smul_neg, smul_mul_assoc]
theorem IsEquivariantEmbedding2.eq_of_comp_equiv_symm_eq {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : IsEquivariantEmbedding2 H D φ z q) (q0 : 0 < q) (m : φ *ᵥ x + z ∈ D.X) : x ∈ H.X := by
  have hMemAux := mem_periods_of_mem_domain (h.mem _ base_point_mem_domain)
  obtain ⟨b, k, e⟩ := (cayley_param_bijection _ D.L _ hMemAux).1.surjOn ((component_eq_domain (h.mem _ base_point_mem_domain)).ge m)
  obtain ⟨b, rfl⟩ := (((cayley_param_bijection _ D.L _ hMemAux).2.2.2.2.2.2 b k).2.2 (LinearMap.range φ.mulVecLin)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, (intertwines_mulVec (h.hom u) v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (intertwines_mulVec (h.ad_affine_intertwines _) v).symm⟩)).1
    ⟨x - H.y₀, by rw [e, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  rw [lie_ball_eq_shifted hMemAux, mulVecLin_apply] at k
  have k' : b ∈ shiftedVertexProduct H.L H.y₀ := ⟨h.inj (by rw [← intertwines_mulVec (h.twistMatrix _), mulVec_neg]; exact k.1), by
    have := (k.2.conjTranspose_mul_mul_same h.inj).smul (inv_pos.2 q0)
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, intertwines_sub intertwines_one2 (h.hom b), ← Matrix.mul_assoc,
      h.extendModuli, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
  refine (hermitianDomain_complexModel_eq_image H.mem).1.ge ⟨b, k', ((cayley_eq_iff k').2 (h.inj ?_)).symm⟩
  have := (cayley_eq_iff k).1 e.symm
  rwa [mulVec_add, mulVec_add, intertwines_mulVec (intertwines_sub intertwines_one2 (h.hom b)), intertwines_mulVec (intertwines_add intertwines_one2 (h.hom b)), sub_mulVec _ _ z, add_mulVec _ _ z, h.domainActionMatrix,
    sub_zero, add_zero, add_left_inj] at this
theorem top (s : isIrreducibleDatum H) {U : RationalSubspace H.n} (h : ∀ y ∈ H.X, y ∈ project2 U) : U = ⊤ := by
  have a : scaleFactor5.SpanProjection.fourPermutations H ≤ project2 (sInf {U | ∀ y ∈ H.X, y ∈ project2 U}) := Submodule.span_le.2 fun y m => mem_realSpan_sInf_iff.2 fun _ k => k y m
  have b : ∀ V, (∀ y ∈ H.X, y ∈ project2 V) → sInf {U | ∀ y ∈ H.X, y ∈ project2 U} ≤ V := fun _ k => sInf_le k
  refine top_unique ((((s.2 _ fun x => b (Submodule.comap (ad H.L ℚ x).mulVecLin _) fun y m => mem_realSpan_comap_iff.2
    (ad_rat_cast_real (L := H.L) x ▸ a (scaleFactor5.SpanProjection.ideal_bounded _ (Submodule.subset_span m)))).resolve_left fun e => s.1 ?_).ge).trans (b _ h))
  have := a (Submodule.subset_span base_point_mem_domain)
  rw [e] at this
  exact (realSpan_le_iff (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this
theorem exists_congruence_lift_of_rational {A A' : SquareMatrix H.n ℚ} {M : ℕ} (e : A * A' = 1) (a : H.Hom H A) (a' : H.Hom H A') (c : ∀ i j, ∃ m : ℤ, (A - 1) i j = M * m)
    (c' : ∀ i j, ∃ m : ℤ, (A' - 1) i j = M * m) : ∃ γ ∈ H.level2 M, queryKey γ = A := by
  choose B b using c
  choose B' b' using c'
  let f : SquareMatrix H.n ℤ →+* SquareMatrix H.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have i : Function.Injective f := Matrix.map_injective Int.cast_injective
  have t : ∀ (A : SquareMatrix H.n ℚ) (B : SquareMatrix H.n ℤ), (∀ i j, (A - 1) i j = M * B i j) → f (1 + (M : ℤ) • B) = A := fun A B b => by
    rw [map_add, map_one]
    exact (eq_add_of_sub_eq' (Matrix.ext fun i j => (b i j).trans (Int.cast_mul (M : ℤ) _).symm)).symm
  have u := i (by rw [map_mul, t A (of B) b, t A' (of B') b', e, map_one] : f ((1 + (M : ℤ) • of B) * (1 + (M : ℤ) • of B')) = f 1)
  let γ : IntGL H.n := ⟨_, _, u, mul_eq_one_comm.1 u⟩
  have g : queryKey γ = A := t A B b
  have g' : ∀ y, act2 γ y = realMatrix A *ᵥ y := fun y => by rw [← g, cast_intGL_eq]; rfl
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => i ?_, Set.Subset.antisymm (Set.image_subset_iff.2 fun y m => Set.mem_preimage.2 (Set.mem_of_eq_of_mem (g' y) (a.2 y m)))
    fun y m => ⟨_, a'.2 y m, (g' _).trans (show realMatrix A *ᵥ realMatrix A' *ᵥ y = y by
      rw [mulVec_mulVec, ← ratMatrixToReal_mul, e, realMatrix_one, one_mulVec])⟩⟩, fun i j => ⟨B i j, by
        rw [show γ.1 = 1 + (M : ℤ) • of B from rfl, add_sub_cancel_left]; rfl⟩⟩, g⟩
  rw [map_mul, map_mul, ← EntrywiseAnalyticAt.Y.ad_intCast3, ← EntrywiseAnalyticAt.Y.ad_intCast3, show f γ.1 = A from g, a.1, ← g]
  exact congrArg (ad H.L ℚ · * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) _ x i).symm)
theorem combine_coordinate_and_torsion_bounds {a b : ℕ} (φ : Matrix (Fin a) (Fin b) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : ℚ) * φ i j ∈ (⊥ : Subring ℚ) :=
  (GaloisTransferData.den_dvd_iff_mul_mem_range.1 ⟨∏ p : Fin a × Fin b, (φ p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.pos _, le_rfl, fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (φ p.1 p.2).den) (Finset.mem_univ (i, j))⟩).imp fun _ h => ⟨h.1, h.2.2⟩
variable {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem exists_congruence_level_lift (s : isIrreducibleDatum H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) : ∃ K, 0 < K ∧ ∀ γ ∈ D.level2 K,
    act2 γ '' ((realMatrix φ).mulVec '' H.X) = (realMatrix φ).mulVec '' H.X → ∃ γ' ∈ H.level2 3, queryKey γ * φ = φ * queryKey γ' := by
  obtain ⟨ψ, i⟩ := exists_leftInverse_of_rank_eq r
  obtain ⟨⟨d, d0, hd⟩, d', d1, hd'⟩ := combine_coordinate_and_torsion_bounds ψ, combine_coordinate_and_torsion_bounds φ
  have c : ∀ A B : SquareMatrix H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ γ ∈ D.level2 (3 * (d * d')), act2 γ '' ((realMatrix φ).mulVec '' H.X) = (realMatrix φ).mulVec '' H.X → queryKey γ * φ = φ * (ψ * (queryKey γ * φ)) ∧
      H.Hom H (ψ * (queryKey γ * φ)) ∧ ∀ i j, ∃ m : ℤ, (ψ * (queryKey γ * φ) - 1 : SquareMatrix H.n ℚ) i j = (3 : ℕ) * m := fun γ m e => by
    obtain ⟨m1, hm1⟩ := ((canonical_heights_holds3 D _).1 γ).1 m
    replace e : ∀ y ∈ H.X, ∃ x ∈ H.X, realMatrix φ *ᵥ x = realMatrix (queryKey γ * φ) *ᵥ y := fun y p => by
      rw [ratMatrixToReal_mul, cast_intGL_eq, ← mulVec_mulVec]; exact e.le ⟨_, ⟨y, p, rfl⟩, rfl⟩
    have w : queryKey γ * φ = φ * (ψ * (queryKey γ * φ)) := mulVec_injective (funext fun v => by
      obtain ⟨u, -, p⟩ := (top s (U := ((⊤ : RationalSubspace H.n).map φ.mulVecLin).comap (queryKey γ * φ).mulVecLin) fun y p => mem_realSpan_comap_iff.2
        (map_real_span_mem φ ▸ (e y p).imp fun _ t => ⟨mem_realSpan_top, t.2⟩)).ge (Submodule.mem_top (x := v))
      rw [← mulVec_mulVec _ φ, ← mulVec_mulVec _ ψ, ← show φ *ᵥ u = (queryKey γ * φ) *ᵥ v from p, mulVec_mulVec u ψ, i, one_mulVec])
    refine ⟨w, ⟨fun x => c _ _ ?_, fun y p => ?_⟩, fun i j => ?_⟩
    · rw [← mul_intertwine3 w (a x).symm, ← mul_intertwine3 (a _).symm w, ← intertwines_mulVec w]
      exact congrArg (· * φ) (cast_matrix_intertwines_ad m1 _)
    · obtain ⟨x, hx, t⟩ := e y p
      change realMatrix _ *ᵥ y ∈ _
      rwa [ratMatrixToReal_mul, ← mulVec_mulVec, ← t, mulVec_mulVec, ← ratMatrixToReal_mul, ‹ψ * φ = 1›, realMatrix_one, one_mulVec]
    choose B b using hm1
    obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hd i u) (sum_mem (t := Finset.univ) fun v _ =>
      mul_mem (intCast_mem _ (B u v)) (hd' v j)))
    refine ⟨m, ?_⟩
    rw [t, ← ‹ψ * φ = 1›, ← Matrix.mul_sub, ← Matrix.one_mul φ, ← Matrix.mul_assoc, mul_one, ← Matrix.sub_mul, Matrix.one_mul]
    simp only [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show (queryKey γ - 1) u v = ((γ.1 - 1) u v : ℤ) by simp [queryKey, one_apply], b]
    push_cast; ring
  refine ⟨3 * (d * d'), by positivity, fun γ m e => ?_⟩
  obtain ⟨⟨p1, p2, hp3⟩, r1, r2, hr3⟩ := k γ m e, k γ⁻¹ (inv_mem m) (by rw [← congrArg (act2 γ⁻¹ '' ·) e, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply])
  obtain ⟨γ', g, t⟩ := exists_congruence_lift_of_rational (c _ _ (by rw [← mul_intertwine3 p1 r1, show queryKey γ * queryKey γ⁻¹ = 1 from (cast_integral_matrix_inv_products γ).1, intertwines_one2])) p2 r2 hp3 hr3
  exact ⟨γ', g, t ▸ p1⟩
variable {N X : ℕ} (s' : isIrreducibleDatum H) (s : isIrreducibleDatum D) (b : AdmissibleExtension H D φ N X)
include s' s b
theorem basis_change_eval_wronskian : IsEquivariantEmbedding2 H D (realMatrix φ) 0 (D.n / H.n : ℕ) ∧ 0 < D.n / H.n ∧ ∀ A : SquareMatrix D.n ℝ, (∀ T, IsAdCompatible D T → A * T = T * A) → A * realMatrix φ = 0 → A = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, k⟩ := transportModel s' s b
  have n0 := GaloisTransferData.hNormLeR s
  have : NeZero D.n := ⟨n0.ne'⟩
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne one_ne_zero)
  have d : H.n ∣ D.n := ⟨_, (k _ (S i).pm).symm.trans (mul_comm _ _)⟩
  have h := fun x => (realMatrix_mul_ad_eq_ad_mul (α := φ) ⟨b.2.2.1, b.2.2.2.1⟩ x).symm
  obtain ⟨ψ, l⟩ := exists_leftInverse_of_rank_eq b.2.1
  refine ⟨⟨h, by rw [ad_zero, Matrix.zero_mul], fun y m => (add_zero (realMatrix φ *ᵥ y)).symm ▸ b.2.2.2.1 y m, Function.LeftInverse.injective
    (g := (realMatrix ψ).mulVec) fun v => by rw [mulVec_mulVec, ← ratMatrixToReal_mul, l, realMatrix_one, one_mulVec], matrix_ext_of_dot_mul_vec fun u v => ?_⟩,
    Nat.div_pos (Nat.le_of_dvd n0 d) (GaloisTransferData.hNormLeR s'), fun A c z => ?_⟩
  · have n1 : (H.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (GaloisTransferData.hNormLeR s').ne'
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul,
      Nat.cast_div d n1, smul_eq_mul, div_mul_eq_mul_div, ← GaloisTransferData.trace_transfer s' s b (mul_intertwine3 (h u) (h v)) fun P c => by
        rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc], mul_div_cancel_left₀ _ n1]
  · rw [← mul_one A, ← e1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← (S j).hOrderAux, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c _ (p j).1, Matrix.mul_assoc _ A, z]; simp
end PureShimura2.ModularFunctionBounds.logDisc
