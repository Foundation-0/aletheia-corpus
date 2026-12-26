/- Reading edition
Tracks denominator levels of rational matrices under inverses, divisibility, and ℓ-adic
norm bounds, transporting lattice data and congruence elements between data sets and
projecting near-identity elements into stabilizer subgroups.
-/

import P.PureShimura.P.PadicExponentialsAndCocharacters

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module PureShimura2.LinearGroup IsUltrametricDist Filter Topology
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
open Transfer4 (Lower2)
variable {n N : ℕ} {D₀ D : Datum2} {ι α : SymplecticGrowth D₀ D} {β : SquareMatrix n ℚ}
theorem ratCastMatrix_smul {K : Type} [Field K] [CharZero K] {a b : Type} (c : ℚ) (A : Matrix a b ℚ) : hqMem3 K (c • A) = (c : K) • hqMem3 K A :=
  Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem lower_inv (h : Lower2 N β) : Lower2 N β⁻¹ :=
  let ⟨a, b, A, B, c, d⟩ := h
  ⟨a, (isUnit_nonsing_inv_det β b.isUnit).ne_zero, B, A, d, by rwa [nonsing_inv_nonsing_inv β b.isUnit]⟩
theorem lower_of_dvd {M : ℕ} (h : Lower2 N β) (d : N ∣ M) (p : 0 < M) : Lower2 M β := by
  obtain ⟨k, rfl⟩ := d
  have e : Transfer4.queryKey ((k : ℤ) • 1) = (k : ℚ) • (1 : SquareMatrix n ℚ) := (map_zsmul2 _ _).trans (by rw [map_one, Int.cast_natCast])
  exact mul_one β ▸ mul39 h ⟨Nat.pos_of_mul_pos_left p, by simp, _, _, e, by rwa [inv_one]⟩
theorem lattice_data_of_lower_mul (x : CentralizerExtensionData ι) {Y : ℕ} (b : AdmissibleExtension D₀ D ι 1 Y)
    (s : ∀ a, matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, E.boundedIntegralGeneratorData D ⊤ z ∧ v = Transfer4.queryKey z *ᵥ ι *ᵥ matrixCentralizer x}) {β : SquareMatrix D.n ℚ} (a : D.Hom D β)
    (l : β ∈ linearCombo D.L ℚ) (d : Lower2 N β) : AdmissibleExtension D₀ D (β * ι) N Y ∧ (∀ i j, ((β * ι) i j).den ∣ N) ∧
      (∀ ω ∈ W.boundedIntegralGeneratorData D₀, ∃ ω' ∈ W.boundedIntegralGeneratorData D, β * ι * ω = ω' * (β * ι) ∧ ι * ω = ω' * ι) ∧
      ∀ a, (N : ℚ) • matrixCentralizer a ∈ Submodule.span ℤ {v | ∃ z x, E.boundedIntegralGeneratorData D ⊤ z ∧ v = Transfer4.queryKey z *ᵥ (β * ι) *ᵥ matrixCentralizer x} := by
  obtain ⟨p, z, A, B, e, e'⟩ := d
  have i := mul_nonsing_inv β z.isUnit
  have c : ∀ X ∈ adCentralizer D.L ℚ, ∀ v, β *ᵥ X *ᵥ ι *ᵥ v = X *ᵥ (β * ι) *ᵥ v := fun X q v => by
    rw [mulVec_mulVec _ β, mem_filtration_iff2.1 l X q, ← mulVec_mulVec, mulVec_mulVec v]
  have hDenDvd : ∀ i j, ((β * ι) i j).den ∣ N := fun i j => by
    have : LinearGroup.queryKey (A * x.J) = (N : ℚ) • (β * ι) := (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) e x.j).trans (Matrix.smul_mul _ _ _))
    rw [eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.ne') ((mul_comm _ _).trans (congrFun₂ this i j).symm), ← Int.natCast_dvd_natCast]
    exact (show Rat.divInt ((A * x.J) i j) N = _ from Rat.divInt_eq_div _ _) ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨N, p, le_rfl, hDenDvd⟩, (rank_mul_eq_right_of_isUnit_det _ _ z.isUnit).trans b.2.1, x.ad_intertwine.mul a.1, fun y u =>
    reindexRat_mul β ι y ▸ a.2 _ (b.2.2.2.1 y u), b.2.2.2.2.1, fun v _ => ?_⟩, hDenDvd, fun ω w => (x.lieCenter w).imp fun ω' q => ⟨q.1, by
      rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, mem_rat_centralizer_iff.1 l _ q.1, Matrix.mul_assoc], q.2⟩, fun v => ?_⟩
  · rw [← one_mulVec v, ← i, ← mulVec_mulVec, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine x.top (fun X q v => ?_) _
    exact Submodule.subset_span ⟨X, v, mem_centralizer_iff3.1 q, c X q v⟩
  · rw [show (N : ℚ) • matrixCentralizer v = β.mulVecLin.restrictScalars ℤ (matrixCentralizer (B *ᵥ v)) from show _ = β *ᵥ _ by
      rw [int_cast_mulVec_rat, show LinearGroup.queryKey B = _ from e', mulVec_mulVec, mul_smul_comm, i, smul_mulVec, one_mulVec], ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (s _)
    rintro _ ⟨z, v, q, rfl⟩
    exact Submodule.subset_span ⟨z, v, q, c _ (integral_endo_cast_mem q) _⟩
theorem exists_pos_mul_pow_lt_pow {l : ℕ} (h : 1 < l) (K Q c : ℕ) : ∃ m, 0 < m ∧ K * (Q * m) ^ c < l ^ m := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt c (Nat.one_lt_cast (α := ℝ).2 h)).const_mul (K * Q ^ c : ℝ)
  obtain ⟨m, a, b⟩ := ((eventually_gt_atTop 0).and (this.eventually_lt_const (u := 1) (by simp))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_assoc, ← mul_pow] at b
  exact ⟨m, a, by exact_mod_cast b⟩
variable {l : ℕ} [Fact l.Prime] {C₀ : D₀.ThetaFamilyData} {C : D.ThetaFamilyData} {k : ComplexSubfield} {m : ℕ} {𝔥 : centralizerSet D.n ℚ_[l]} {ε : SquareMatrix D.n ℚ_[l]}
theorem lower_of_padic_norm_bound {d j c : ℕ} (h : Lower2 (d * l ^ j) β) (a : ‖ratMatrixCastHom ℚ_[l] β‖ ≤ l ^ c) (b : ‖ratMatrixCastHom ℚ_[l] β⁻¹‖ ≤ l ^ c) : Lower2 (d * l ^ c) β := by
  have q : ∀ (β : SquareMatrix n ℚ) A, Transfer4.queryKey A = ((d * l ^ j : ℕ) : ℚ) • β → ‖ratMatrixCastHom ℚ_[l] β‖ ≤ l ^ c → ∃ A, Transfer4.queryKey A = ((d * l ^ c : ℕ) : ℚ) • β :=
    fun β A e a => LAdicBoundedSubgroup.int (l := l) (entries_mem_of_eq_pow_smul LAdicBoundedSubgroup.integerLogHeight (j := j) (A := (l ^ c : ℤ) • A) ((map_zsmul2 _ _).trans (by
      rw [show domainActionMatrix ℚ A = _ from e, smul_smul, smul_smul]; congr 1; push_cast; ring))) (by
        rw [cast_matrix_smul, norm_smul, Rat.cast_natCast, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, mul_assoc]
        exact mul_le_one₀ (norm_natCast_le_one _ d) (by positivity) (inv_mul_le_one_of_le₀ a (by positivity)))
  obtain ⟨p, z, A, B, e, e'⟩ := h
  obtain ⟨A', f⟩ := q _ A e a
  obtain ⟨B', f'⟩ := q _ B e' b
  exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right p) (integerLogHeight c), z, A', B', f, f'⟩
theorem exists_hom_of_galois_transport (hGaloisTransport2 : GaloisTransportOfHomomorphisms) (a : D₀.Hom D α) {σ y u u'} {g : SquareMatrix D₀.n ℚ_[l]} {g' : SquareMatrix D.n ℚ_[l]} (p : C₀.GaloisCompatibleData σ y y u) (q : C.GaloisCompatibleData σ (reindexRat α y) (reindexRat α y) u')
    (t : HasTaggedMatrixLimit u g) (t' : HasTaggedMatrixLimit u' g') : ∃ β : SymplecticGrowth D₀ D, D₀.Hom D β ∧ reindexRat α y = reindexRat β y ∧ g' * hqMem3 ℚ_[l] α = hqMem3 ℚ_[l] β * g := by
  obtain ⟨β, b, ⟨d, A, B, d0, e, e', c⟩, r⟩ := hGaloisTransport2 D₀ D C₀ C σ α y y _ u u' a p q
  have := (HasAdicLimit.mul t' (.const A)).eq ((HasAdicLimit.const B).mul t) fun j => c _ (integerLogHeight j)
  rw [← ratCast_intMap_eq_padicCast, ← ratCast_intMap_eq_padicCast, e, e', ratCastMatrix_smul, ratCastMatrix_smul, Matrix.smul_mul, Matrix.mul_smul] at this
  exact ⟨β, b, r, smul_right_injective _ (by simpa using d0.ne') this⟩
theorem exists_source_of_target_point (hGaloisTransport2 : GaloisTransportOfHomomorphisms) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (x : CentralizerExtensionData ι) (a : D₀.Hom D ι) {y} (coordForm : Top.CoordDual D₀ (D₀.partner y)) (h : C₀.Support2 k y) {g' : SquareMatrix D.n ℚ_[l]}
    (m : g' ∈ hImageMem4 l C k (reindexRat ι y)) : ∃ g ∈ hImageMem4 l C₀ k y, x.ex _ g = g' := by
  obtain ⟨u', ⟨σ, f, q⟩, t'⟩ := id m
  obtain ⟨u, p⟩ := (zilber_pink_of_orthogonal_to_both D₀ C₀ k y h).2.1 σ f
  obtain ⟨g, t⟩ := exists_padic_limit_of_galois_action (l := l) p
  have m' : g ∈ hImageMem4 l C₀ k y := ⟨u, ⟨σ, f, p⟩, t⟩
  obtain ⟨β, b, r, e⟩ := exists_hom_of_galois_transport hGaloisTransport2 a p q t t'
  obtain rfl := eq_of_eq_on_subspace coordForm (mulVec_eq_of_reindex_eq a.1 b.1 r) fun ω w => (x.lieCenter w).imp fun ω' s => ⟨s.2, Matrix.map_injective Rat.cast_injective
    (show hqMem3 ℚ_[l] _ = hqMem3 ℚ_[l] _ by
      have : hqMem3 ℚ_[l] (β * ω) * g = hqMem3 ℚ_[l] (ω' * β) * g :=
        calc hqMem3 ℚ_[l] (β * ω) * g = hqMem3 ℚ_[l] β * (g * hqMem3 ℚ_[l] ω) := by
              rw [castMatrix_mul6, Matrix.mul_assoc, show g * hqMem3 _ ω = hqMem3 _ ω * g from padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj m' ω w]
          _ = g' * hqMem3 ℚ_[l] (ι * ω) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, castMatrix_mul6]
          _ = _ := by rw [s.2, castMatrix_mul6, ← Matrix.mul_assoc, show g' * hqMem3 _ ω' = hqMem3 _ ω' * g' from padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj m ω' s.1, Matrix.mul_assoc, e,
              ← Matrix.mul_assoc, ← castMatrix_mul6]
      simpa only [Matrix.mul_assoc, (isAutomorphismMatrix_inv (padicGaloisImage_integral_automorphism m').1).1, Matrix.mul_one] using congrArg (fun A : weights5 D.n D₀.n ℚ_[l] => A * g⁻¹) this)⟩
  exact ⟨g, m', x.ex_eq_exp_value (uniformizationHoms_iff_mem.1 (padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj m')) (uniformizationHoms_iff_mem.1 (padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj m)) e⟩
theorem norm2 (m0 : FrobeniusNorm) {y} (h : ∀ g ∈ hImageMem4 l C k y, ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) (p : 0 < N) (d : 3 ∣ N) (d' : l ^ m ∣ N) (u) (q : absoluteGaloisGroup C k y u) :
    ∀ γ ∈ levelSubgroup2 m 𝔥, ∃ γ' ∈ levelSubgroup2 m 𝔥, sameValueAt N (u N * γ.1) (γ'.1 * u N) := fun γ w => by
  obtain ⟨σ, f, r⟩ := id q
  obtain ⟨g, t⟩ := exists_padic_limit_of_galois_action (l := l) r
  obtain ⟨x', v, r', c⟩ := (correspondenceOfDatum C).tot N σ y y u p d r _ (arithmeticAction_mem_of_terms w.1 (C.wf _ _ _ _ r).1)
  obtain ⟨β, b, -, c'⟩ := (m0 D (correspondenceOfDatum C) σ y y u r).2.1 γ w.1 x' v r'
  have e := sameValueAt_trans (sameValueAt_mul2 (sameValueAt_symm c) congr_refl2) (c' N p)
  obtain ⟨g, k, rfl⟩ := exists_unit_of_integralAut (padicGaloisImage_integral_automorphism ⟨u, q, t⟩)
  have gp : g ∈ SubmoduleModel m D.L 𝔥 := ⟨k, approxPreserves_of_preserves (h _ ⟨u, q, t⟩)⟩
  have s := (matrix_norm_le_iff (by positivity)).2 (limit_close_of_congr_at_level r t p d' congr_refl2)
  have o : (toPadicGL l β * g)⁻¹ * (g * toPadicGL l γ) ∈ SubmoduleModel m D.L 𝔥 := inv_mul_mem_of_close (mul_mem (congruence_mem_boundedAut b) k) (mul_mem k (congruence_mem_boundedAut w.1)) (by
    rw [Units.val_mul, Units.val_mul, toPadicGL_val, toPadicGL_val]
    refine degree_blockSum_ge (degree_blockSum_ge ?_ ((matrix_norm_le_iff (by positivity)).2 (congr_pow_iff_norm_sub_le.1 (sameValueAt_of_dvd d' e)))) ?_
    · rw [padicCast_mul, ← sub_mul]; exact (hProd5 (nz γ.1) _).trans s
    · rw [padicCast_mul, ← mul_sub]; exact (norm_mul_le_of_norm_le_one (nz β.1) _).trans ((norm_sub_rev _ _).trans_le s))
  have := mul_mem (mul_mem (mul_mem gp (show toPadicGL l γ ∈ _ from w.2)) (inv_mem o)) (inv_mem gp)
  rw [show g * toPadicGL l γ * ((toPadicGL l β * g)⁻¹ * (g * toPadicGL l γ))⁻¹ * g⁻¹ = toPadicGL l β by group] at this
  exact ⟨β, ⟨b, this⟩, e⟩
theorem conj_mem_of_congruence_translate {γ : IntGL D.n} (w : γ ∈ D.level2 3) {x} (h : x ∈ D.X) {g} (m : g ∈ hImageMem4 l C k (act2 γ x)) :
    intMatrixCastLinearMap l γ⁻¹.1 * (g * intMatrixCastLinearMap l γ.1) ∈ hImageMem4 l C k x :=
  let ⟨_, ⟨_, f, r⟩, t⟩ := m
  ⟨_, ⟨_, f, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ ((C.one x h _ fun _ => γ.1).2 ⟨γ, w, rfl, fun _ _ => congr_refl2⟩) r)
    ((C.one _ (arithmeticAction_mem_of_terms w h) x fun _ => γ⁻¹.1).2 ⟨γ⁻¹, inv_mem w, by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply], fun _ _ => congr_refl2⟩)⟩,
    (HasAdicLimit.const _).mul (HasAdicLimit.mul t (.const _))⟩
variable (l) in
theorem exists_lift_of_congruence (ul : CongruenceElementsCommuteWithEndos) (x : CentralizerExtensionData ι) (a : D₀.Hom D ι) {γ : IntGL D₀.n} (w : γ ∈ D₀.level2 3) : ∃ γ' : IntGL D.n, PadicLevelBounds.std_properties γ' ∈ PadicLevelBounds.Q D ∧
    (PadicLevelBounds.std_properties γ').1 * ι = ι * Transfer4.queryKey γ.1 ∧ (toPadicGL l γ').1 = x.ex _ (intMatrixCastLinearMap l γ.1) := by
  have q := intCast_mem_doubleCentralizer ul w
  have i := x.exp_mul_exp_neg2 q (cast_integral_matrix_inv_products γ).1
  have e := fun A => x.ex_map (Int.castRingHom ℚ) A
  have i' : x.ex ℤ γ.1 * x.ex ℤ γ⁻¹.1 = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int
    (show Matrix.map _ _ = Matrix.map _ _ by rw [Matrix.map_mul, e, e, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  have hY0Mem : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have r : x.ex ℚ (Transfer4.queryKey γ.1) * ι = ι * Transfer4.queryKey γ.1 := x.ex_mul_embedding_eq q
  have e' : (PadicLevelBounds.std_properties ⟨_, _, i', mul_eq_one_comm.1 i'⟩).1 = x.ex ℚ (Transfer4.queryKey γ.1) := e _
  refine ⟨_, mem_degreeBlock2 (e' ▸ hom_of_preserves_domain (x.ex_preserves_lieHom q (intCast_mem_residues_of_congruence two_pos w).1.1) i (a.2 _ hY0Mem) ?_) (e' ▸ x.ex_mem_centralizer q), e' ▸ r,
    (toPadicGL_val _).trans (x.ex_map (Int.castRingHom ℚ_[l]) γ.1)⟩
  rw [show ι.map _ *ᵥ _ = reindexRat ι D₀.y₀ from rfl, ← reindexRat_mul, r, reindexRat_mul, reindexRat_integral_action]
  exact a.2 _ (arithmeticAction_mem_of_terms w hY0Mem)
theorem proj_mem_of_close_norm {c : ε ∈ adCentralizer D.L ℚ_[l]} {i : ε * ε = ε} (z : 0 < m) {u : tracedHeight l D.L} (d : ‖ε * (u.1.1 - 1)‖ ≤ ‖(l : ℚ_[l])‖ ^ m) :
    AlgebraicIdempotentExists c i u ∈ SubmoduleModel m D.L 𝔥 := by
  rw [show ε * (u.1.1 - 1) = (AlgebraicIdempotentExists c i u).1 - 1 from show _ = cornerExtend ε _ - 1 by rw [cornerExtend]; noncomm_ring] at d
  obtain ⟨g', j, a, b⟩ := exists_inverse_norm_le_one (d.trans_lt (pow_lt_one₀ hrZeroCond.le trace_duality_and_real_span z.ne'))
  exact ⟨⟨cornerExtend_isAut c i u.2.1, a, Units.inv_eq_of_mul_eq_one_right j ▸ b⟩, approxPreserves_of_close (SubmoduleModel m D.L 𝔥).one_mem.2 d⟩
set_option maxHeartbeats 800000 in
theorem conj_mem3 (c : ε ∈ adCentralizer D.L ℚ_[l]) (i : ε * ε = ε) (e1 : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) {b t : PadicLevelBounds.FiniteGrowthAlgebra D.n} {γ : IntGL D.n}
    {ν g W v : QuadraticFieldExtensionBound D.n l} {κ G : SquareMatrix D.n ℚ_[l]} {j d s : ℕ} (hBMem10 : b ∈ PadicLevelBounds.Q D) (hT7 : t ∈ PadicLevelBounds.Q D) (hGamma3 : PadicLevelBounds.std_properties γ ∈ PadicLevelBounds.Q D) (t1 : t ≠ 1)
    (hBDenom : Lower2 (l ^ j) b.1) (nb : ‖ratMatrixCastHom ℚ_[l] b.1‖ ≤ l ^ j ∧ ‖ratMatrixCastHom ℚ_[l] b.1⁻¹‖ ≤ l ^ j) (dt : Lower2 d t.1) (z : 0 < m) (hMLeJ3 : m ≤ j)
    (k1_2 : ‖κ - 1‖ < ‖(l : ℚ_[l])‖ ^ m) (k2 : ratMatrixCastHom _ b.1 = κ * G) (hLower8 : ratMatrixCastHom _ b.1 * ε = κ * ε) (e : toPadicGL l γ = ν * g * W * v)
    (hν : ν ∈ tracedHeight l D.L) (n : ‖ν.1 - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (3 * j)) (hg : g ∈ tracedHeight l D.L) (hGMemSystem : g ∈ SubmoduleModel m D.L 𝔥) (hCommute28 : Commute v (PadicLevelBounds.shiftedCoordEval l t))
    (rowSchedule : ∀ T ∈ ({W * PadicLevelBounds.shiftedCoordEval l t * W⁻¹, (W * PadicLevelBounds.shiftedCoordEval l t * W⁻¹)⁻¹} : Set _), ‖G * g.1 * T.1 * (G * g.1)⁻¹‖ ≤ l ^ s) :
    b * PadicLevelBounds.std_properties γ * t * (b * PadicLevelBounds.std_properties γ)⁻¹ ∈ productOperator m 𝔥 (W * PadicLevelBounds.shiftedCoordEval l t * W⁻¹).1 c i (d * l ^ s) := by
  obtain ⟨κ', hKappa, -⟩ := exists_inverse_norm_le_one (k1_2.trans_le norm_prime_pow_le_one)
  obtain ⟨κ, rfl⟩ := IsUnit.of_mul_eq_one _ hKappa
  obtain rfl : G = (κ⁻¹ * PadicLevelBounds.shiftedCoordEval l b).1 := ((Units.inv_mul_eq_iff_eq_mul κ).2 k2).symm
  have q : PadicLevelBounds.shiftedCoordEval l (b * PadicLevelBounds.std_properties γ * t * (b * PadicLevelBounds.std_properties γ)⁻¹) = PadicLevelBounds.shiftedCoordEval l b * ν * g * (W * PadicLevelBounds.shiftedCoordEval l t * W⁻¹) * (PadicLevelBounds.shiftedCoordEval l b * ν * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_mul, show PadicLevelBounds.shiftedCoordEval l (PadicLevelBounds.std_properties γ) = _ from e, mul_assoc _ _ (PadicLevelBounds.shiftedCoordEval l t), mul_assoc _ v, hCommute28.eq]
    group
  have n1 : ‖(PadicLevelBounds.shiftedCoordEval l b * ν * (PadicLevelBounds.shiftedCoordEval l b)⁻¹).1 - 1‖ < 1 := by
    rw [show (PadicLevelBounds.shiftedCoordEval l b * ν * (PadicLevelBounds.shiftedCoordEval l b)⁻¹).1 - 1 = ratMatrixCastHom _ b.1 * (ν.1 - 1) * ratMatrixCastHom _ b.1⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← coe_units_inv, b.mul_inv, map_one]; rfl]
    refine ((norm_mul₃_le).trans (mul_le_mul (mul_le_mul nb.1 n (norm_nonneg _) (by positivity)) nb.2 (norm_nonneg _)
      (by positivity))).trans_lt (lt_of_eq_of_lt ?_ (pow_lt_one₀ (hrZeroCond (l := l)).le trace_duality_and_real_span (z.trans_le hMLeJ3).ne'))
    have := (LAdicBoundedSubgroup.one_lt_prime_real2 (l := l)).trans' one_pos
    rw [Padic.norm_p, inv_pow, inv_pow, pow_mul']
    field_simp
  obtain ⟨κ₁, hKappaSpec, a1, a2⟩ := exists_inverse_norm_le_one (norm_mul_sub_one_lt le_rfl n1 (k1_2.trans_le norm_prime_pow_le_one))
  rw [← Units.val_mul] at hKappaSpec a1
  rw [← Units.inv_eq_of_mul_eq_one_right hKappaSpec] at a2
  have hGens : ∀ T ∈ ({W * PadicLevelBounds.shiftedCoordEval l t * W⁻¹, (W * PadicLevelBounds.shiftedCoordEval l t * W⁻¹)⁻¹} : Set _),
      ‖(PadicLevelBounds.shiftedCoordEval l b * ν * g * T * (PadicLevelBounds.shiftedCoordEval l b * ν * g)⁻¹).1‖ ≤ l ^ s := fun T u => by
    have := rowSchedule T u
    rw [← Units.val_mul, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at this
    rw [show PadicLevelBounds.shiftedCoordEval l b * ν * g * T * (PadicLevelBounds.shiftedCoordEval l b * ν * g)⁻¹ = PadicLevelBounds.shiftedCoordEval l b * ν * (PadicLevelBounds.shiftedCoordEval l b)⁻¹ * κ * (κ⁻¹ * PadicLevelBounds.shiftedCoordEval l b * g * T *
      (κ⁻¹ * PadicLevelBounds.shiftedCoordEval l b * g)⁻¹) * (PadicLevelBounds.shiftedCoordEval l b * ν * (PadicLevelBounds.shiftedCoordEval l b)⁻¹ * κ)⁻¹ by group]
    exact (hProd5 a2 _).trans ((norm_mul_le_of_norm_le_one a1 _).trans this)
  have d1 := mul39 hBDenom (lower_one_intCast γ)
  refine ⟨mul_mem (mul_mem (mul_mem hBMem10 hGamma3) hT7) (inv_mem (mul_mem hBMem10 hGamma3)), fun z => t1 (conj_eq_one_iff.1 z),
    lower_of_padic_norm_bound (j := j + j) ?_ ((congrArg (‖·.1‖) q).trans_le (hGens _ (.inl rfl))) ?_, ⟨_, toPadic_mem_centralGroup hBMem10⟩ * ⟨ν, hν⟩ * ⟨g, hg⟩,
    congrArg Units.val ((congrArg (· * _) q).trans (inv_mul_cancel_right _ _)), ?_⟩
  · have := mul39 (mul39 d1 dt) (lower_inv d1)
    rwa [mul_one, mul_comm _ d, mul_assoc d, ← pow_add, ← Units.val_mul, ← coe_units_inv] at this
  · have := hGens _ (.inr rfl)
    rw [← conj_inv, ← q, ← map_inv] at this
    rwa [← coe_units_inv]
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (proj_mem_of_close_norm z ?_) (proj_mem_of_close_norm z ((norm_mul_le_of_norm_le_one e1 _).trans (n.trans (pow_le_pow_of_le_one hrZeroCond.le trace_duality_and_real_span.le (by omega))))))
      ⟨proj_mem_boundedAut e1 (norm_mul_le_one3 e1 hGMemSystem.1.2.1) (norm_mul_le_one3 e1 hGMemSystem.1.2.2), (approxPreserves_proj_iff h).2 hGMemSystem.2⟩
    rw [mul_sub, ← mem_filtration_iff2.1 (toPadic_mem_centralGroup hBMem10).2 ε c, show (PadicLevelBounds.shiftedCoordEval l b).1 * ε = _ from hLower8, mul_one, ← sub_one_mul]
    exact (hProd5 e1 _).trans k1_2.le
end PureShimura2.E7
