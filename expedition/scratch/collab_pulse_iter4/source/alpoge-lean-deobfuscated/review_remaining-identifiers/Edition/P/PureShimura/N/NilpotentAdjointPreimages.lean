/- Reading edition
Shows that a rational matrix X with [X,H] = X is nilpotent, and that nilpotent adjoint
elements lie in the image of their own adjoint. These combine with canonical heights to
give a Lie-theoretic statement.
-/

import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.A.ArithmeticQuotientAxiomChain
import P.PureShimura.I.IntegralSubalgebraEmbedding
import P.PureShimura.C.CompatibleLiftComposition
import P.PureShimura.E.ExponentialOrbitDescriptions
import P.PureShimura.C.CentralizerKillingOrthogonality

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.ForwardStep2
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.DomainOrbitGeometry PureShimura2.Top.KernelBound Submodule
open normProduct (isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace)

theorem lie_statement_of_inputs (lv : F.CanonicalHeights2) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (c2 : F.hTwoLeC) (sp : LinearGroup.BoundedSymplecticDiagonalization) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) : BaseCaseAndSquaring := fun D d α Λ h l a b => by
  obtain ⟨U, c, u1, hLeMul3⟩ := (sp D).1
  have := (ch D).2.2.1.completeSpace_coe
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  obtain ⟨⟨γ, g⟩, y, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun γ : Λ => {x : D.X | realMatrix (α - castMap2 γ.1) *ᵥ x.1 = 0})
    (fun γ => isClosed_eq (continuous_const.matrix_mulVec continuous_subtype_val) continuous_const)
    (Set.eq_univ_of_forall fun x => let ⟨γ, g, e⟩ := b x x.2; Set.mem_iUnion.2 ⟨⟨γ, g⟩, show realMatrix (α - castMap2 γ) *ᵥ x.1 = 0 by
      rw [show realMatrix (α - castMap2 γ) = realMatrix α - realMatrix (castMap2 γ) from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mulVec, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]
      exact sub_eq_zero.2 e⟩)
  obtain ⟨_, s, ⟨O, o, rfl⟩, m⟩ := mem_interior.1 m
  have hRootCond := (((lv D 3).1 γ).1 (l g)).1
  have k : ∀ x ∈ D.X, x ∈ O → x ∈ project2 ((⊥ : RationalSubspace D.n).comap (α - castMap2 γ).mulVecLin) := fun x p q =>
    mem_realSpan_comap_iff.2 ((show realMatrix (α - castMap2 γ) *ᵥ x = 0 from s (a := ⟨x, p⟩) q) ▸ zero_mem _)
  have i : ∀ x, x ∈ (⊥ : RationalSubspace D.n).comap (α - castMap2 γ).mulVecLin ↔ α *ᵥ x = castMap2 γ *ᵥ x := fun x => by simp [sub_eq_zero]
  have n := compatible_of_admissible ⟨y.2, fun x p x' q => (i _).2 (by
    rw [harm.monoElt h.2.1.1, harm.monoElt ((lv D 3).2 γ hRootCond).2.2.1, (i x).1 p, (i x').1 q]), k y y.2 m⟩
  obtain ⟨t, theta_mem_projective_cone, -⟩ := hLeMul3 y y.2
  obtain ⟨_, rfl, w⟩ := (energyBounds D U y t.1).2.2 O {_} o m (Set.finite_singleton _) (fun _ e => ⟨_, _, n, e⟩) fun x p =>
    ⟨_, rfl, p.2.1, sub_mem (k x p.2.1 p.1) (k y y.2 m)⟩
  have e : D.subspaceSlice U y = D.X := Set.sep_eq_self_iff_mem_true.2 fun x p => sub_mem (hLeMul3 x p).2.1 theta_mem_projective_cone
  exact ⟨γ, g, ext_iff_mulVec.2 fun x => (i x).1 (sup_le (((minLie D U y).2 t).2.2 _ _ n w) (fun z p => (i z).2
    ((a z ((u1 z).1 p)).trans ((c2 D U y γ (l g) t (e.symm ▸ hRootCond.2)).2 z p).symm)) (c.sup_eq_top.ge trivial))⟩

theorem empty2 {n : ℕ} {X H : SquareMatrix n ℚ} (h : X * H - H * X = X) : IsNilpotent X := by_contra fun z =>
  Module.Finite.not_linearIndependent_of_infinite _ (End.eigenvectors_linearIndependent'
    (LinearMap.mulRight ℚ H - LinearMap.mulLeft ℚ H) (fun k : ℕ => (k : ℚ)) Nat.cast_injective (X ^ ·) fun k =>
      ⟨End.mem_eigenspace_iff.2 (show X ^ k * H - H * X ^ k = _ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← smul_mul_assoc, ← ih]
          linear_combination (norm := noncomm_ring) X ^ k * h), fun e => z ⟨k, e⟩⟩)
theorem exists_ad_preimage_of_nilpotent (D : Datum2) {x} (h : IsNilpotent (ad D.L ℚ x)) : ∃ y, ad D.L ℚ x *ᵥ y = x := by_contra fun z => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad D.L ℚ x).mulVecLin) z inferInstance
  have d := killing_det_ne_zero (R := ℚ) D.mem
  obtain ⟨w, e⟩ : ∃ w, ∀ y, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ y = f y := ⟨(fun i => f (Pi.single i 1)) ᵥ* (killingMatrix2 D.L ℚ)⁻¹, fun y => by
    rw [← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, f.pi_apply_eq_sum_univ y]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (y i * f ·) (funext fun j => by
      simp [Pi.single_apply, eq_comm]))⟩
  have c : ad D.L ℚ x *ᵥ w = 0 := eq_zero_of_mulVec_eq_zero d (funext fun i => by
    have := killing_ad_mulVec_left (L := D.L) x w (Pi.single i 1)
    rwa [e, show f (ad D.L ℚ x *ᵥ Pi.single i 1) = 0 from f2.le ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩, neg_zero, killing_symm,
      single_one_dotProduct] at this)
  have := ad_bracket_eq_commutator (L := D.L) x w
  rw [c, ad_zero, eq_comm, sub_eq_zero] at this
  exact f1 (by rw [← e, killing_eq_trace_ad_mul, (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left this.symm h)).eq_zero])

theorem bounded_subspace_datum (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (sp : LinearGroup.BoundedSymplecticDiagonalization) : ExistsBoundedSubdomainData := fun D c 𝔱 U b r => by
  have t := r.1
  have hSpec := ((minLie D U c).2 t).2.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := exists_sub_domain_embedding overflow_le_bucket_capacity sp t.1 hSpec
  have iq := LinearMap.ker_eq_bot.1 (ker_ratCast_eq_bot inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := lieHom_cast hom ℝ
  have hq := lieHom_cast hom ℚ
  have hLift := eq_map_of_mem_iff la
  have hRange := realCast_intToRat φ
  rw [← hRange] at z hr
  refine ⟨D₁, 𝔱.comap (φ.map Int.cast).mulVecLin, φ, c - φ.map Int.cast *ᵥ D₁.y₀, ?_⟩
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → ModPFrobenius.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.HasCompatibleGaloisLift D₁ D α (c - realMatrix α *ᵥ D₁.y₀) ∧
      D.subspaceSlice U c = (realMatrix α *ᵥ · + (c - realMatrix α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨k1_2, k2, hLower8, hPowEq19⟩ := k _ rfl
    ⟨⟨k1_2, b, r⟩, ⟨hRange ▸ k2, inj, la⟩, ⟨(add_sub_cancel _ _).symm, hRange ▸ hLower8⟩, hPowEq19⟩
  intro α eα
  simp only [← eα] at iq hq hr hLift z
  clear eα hRange la hom inj φ
  have monoElt : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ realMatrix α *ᵥ v = realMatrix α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [ad_sub, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have hMemIff : ∀ x, x ∈ project2 U ↔ ∃ z, realMatrix α *ᵥ z = x := fun x => by
    rw [hLift, map_real_span_mem]; exact exists_congr fun z => and_iff_right mem_realSpan_top
  have hData : UniformPowerComparison D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨top_compatible x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => monoElt x x', by rw [← realMatrix_mulVec_cast, e]⟩⟩
    refine (map_injective_of_injective iq ((hLift.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, monoElt x x'⟩
    · obtain ⟨v, rfl⟩ := (hMemIff w).1 c.1
      rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg t.1.1 c.2, e, e, map_real_span_mem]
      exact ⟨_, b ⟨mem_realSpan_top, _, rfl⟩, rfl⟩
  have hCenterEq : D.lieCenter 𝔱 = 𝔱 := Submodule.ext fun a => mem_centralizer_iff2.trans
    ((forall₂_congr fun x _ => by rw [ad_mul_vec_antisymm, neg_eq_zero]).trans (b.2.1 a).symm)
  have hAbsorb : ∀ y ∈ project2 𝔱, ∀ a ∈ project2 U, y - a ∈ project2 (D.lieCenter U) → a ∈ project2 𝔱 := fun y p a q o => hCenterEq ▸ mem_realSpan_centralizer_iff.2 fun s w => by
    have n := bracket_mem_of_generators (L := D.L) (W := project2 U) (fun x a x' b => cast_mem_realSpan (r.2.1 x a x' b)) s w
    refine eq_zero_of_mem_and_center sp t.1 hSpec (n a q) (mem_realSpan_centralizer_iff.2 fun u m => ?_)
    have := base_scale_input (L := D.L) s u (y - a)
    rwa [mem_realSpan_centralizer_iff.1 o u m, mem_realSpan_centralizer_iff.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, mem_realSpan_centralizer_iff.1 (hCenterEq.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have theta_mem_projective_cone := hAbsorb c b.1.2.2 _ ((hMemIff _).2 ⟨_, rfl⟩) (mem_realSpan_centralizer_iff.2 fun u m => by
    obtain ⟨v, rfl⟩ := (hMemIff u).1 m
    rw [ad_mul_vec_antisymm, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, hLift, Submodule.map_top]
  have fr := fun V : RationalSubspace D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : isAdaptedTripleBlock D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨hData.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← hLift, r.2.2.1],
    fun x _ n => (exists_ad_preimage_of_nilpotent D₁ n).elim fun y q => iq ((r.2.2.2 _ (hLift.ge ⟨x, trivial, rfl⟩) (empty2 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← ad_bracket_eq_commutator, ← monoElt, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, realMatrix α *ᵥ x + (c - realMatrix α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (reduction_holds _ _ _ _ _ _ hData x ⟨p, mem_realSpan_top⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from monoElt x x' ▸ b.1.2.1 _ p _ q, mem_realSpan_comap_iff.2 theta_mem_projective_cone⟩, fun a => ⟨fun p x q =>
    iq ((monoElt a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 mem_realSpan_top)⟩, r1⟩, ⟨hq, ⟨z, Top.U.shiftDerivation_eq_bot_iff.2 fun φ ψ =>
        have := mem_real_span_iff_rho_add_central.1 (sub_mem b.1.2.2 theta_mem_projective_cone); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (hMemIff _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, hLeMul3⟩ := exists_killing_orthogonal_projection U (fun w => PrimeFiltrationFamily.trace_form_nondegenerate t.1) s
    have o : s - u ∈ D.lieCenter U := mem_centralizer_iff2.2 fun x m => PrimeFiltrationFamily.trace_form_nondegenerate t.1 (by
      rw [mulVec_sub, ad_mul_vec_antisymm]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [killing_ad_mulVec_left, hLeMul3 _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, cast_mem_realSpan_iff.1 (hAbsorb _ (cast_mem_realSpan w) _ (cast_mem_realSpan u1)
      ((congrArg (· ∈ project2 (D.lieCenter U)) (funext fun _ => Rat.cast_sub _ _)).mp (cast_mem_realSpan o)))⟩
    have := mem_centralizer_iff2.1 o _ (hLift.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← monoElt, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show countable_algebraicClosure_rat 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (orbit_eq_exp_image D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (hMemIff Y).1 a
    refine ⟨_, exp_ad_mem_hermitianDomain Y x0, ?_⟩
    have := intertwine_exp_sub (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := realMatrix α) (A' := ad D.L ℝ (realMatrix α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [ad_mul_vec_antisymm, ad_mul_vec_antisymm (realMatrix α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end PureShimura2.Lattice3.ForwardStep2
