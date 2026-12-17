/- Reading edition
Proves admissibility is stable under powers, factors matrices through kernels, transfers
commutation through polynomial subalgebras, and shows conductor height bounds are
preserved under left multiplication of frames.
-/

import P.PureShimura.F.FormRelationEquivalenceProperties
import P.PureShimura.U.UnipotentGroupFromNilpotentExponentials
import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra
import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Db
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.Witness PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K Filter
open PureShimura2.LatticeModel.A hiding coe_add_le_add2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {C : D.ThetaFamilyData} {n p d : ℕ} {α : SquareMatrix D.n ℚ}

theorem branchSelector {A B : SquareMatrix n ℚ} (h : ∀ a, B *ᵥ a = 0 → A *ᵥ a = 0) : ∃ X, A = X * B := by
  obtain ⟨s, hs⟩ := B.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective B.mulVecLin.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨A * LinearMap.toMatrix' g, mulVec_injective (funext fun v => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  refine h _ ?_
  rw [mulVec_sub, sub_eq_zero]
  exact ((congrArg (B *ᵥ ·) (LinearMap.congr_fun hg ⟨_, v, rfl⟩)).trans (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, v, rfl⟩))).symm
theorem commute_of_mem_adjoin3 {R : Type} [CommRing R] (φ : ℚ →+* R) {X θ : SquareMatrix n ℚ} (h : θ ∈ Algebra.adjoin ℚ {X}) {M : SquareMatrix n R}
    (c : Commute M (φ.mapMatrix X)) : Commute M (φ.mapMatrix θ) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h ▸ c
  | algebraMap q => exact (show φ.mapMatrix (algebraMap ℚ (SquareMatrix n ℚ) q) = scalar (Fin n) (φ q) from diagonal_map (map_zero φ)) ▸
      (scalar_commute _ (Commute.all _) M).symm
  | add _ _ _ _ a b => rw [map_add]; exact a.add_right b
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
theorem admissible_pow (h : IsBoundedIsogeny D D d α) (m : ℕ) : IsBoundedIsogeny D D (d ^ m) (α ^ m) := by
  induction m with
  | zero => simpa using absoluteHeight_self
  | succ m ih => rw [pow_succ, pow_succ]; exact isogeny_trans ih h
theorem productCoeff_zero_iff_frame {s : TaggedSlotIndex} {E : Frame2 s D} {y} : productCoeff s E 0 y ↔ y ∈ D.X ∧ normProduct.Frame s.s y E := by
  rw [productCoeff, neg_zero, show ex s.H (0 : Vec2 s.s.N ℂ) = 1 by simp [ex, L.ad_zero], Matrix.one_mul]
section
variable [Fact p.Prime] {e : Environment D C p} {P : CoordinateFamily e} {b : SquareMatrix e.s.N e.K} {γ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
theorem conductor_bound_left_mul {c x k} (u : FieldInequalityAt P c x k) (g : SquareMatrix e.s.N ℂ) : FieldInequalityAt (⟨P.y, P.a, g * P.E⟩ : CoordinateFamily e) c x (g * k) :=
  let ⟨_, _, _, ⟨d, c, α, w, a, b, f⟩, k, o⟩ := chartPoint_exists_witness u
  heightBound_of_chart u.1 ⟨d, c, α, w, a, b, by rw [← f]; simp only [Matrix.mul_assoc]⟩ k o
theorem base_rel_of_expansion (E : StructuralHypotheses e) (h : ExpansionTermIndex P b γ) : HasCompatibleGaloisLift P 1 ∧ HasLocalFactorNetwork 3 1 P P.y P.E := by
  obtain ⟨a, ⟨h, m, -, f, -, c, x, u, -⟩, -⟩ := h
  obtain ⟨j, hjMem, rfl⟩ := E.levelProduct.1 m
  exact ⟨⟨isUnit_one, c, _, j.map e.ι, (map_ringHom2 (E.isAut_unipotent_real (.id _) hjMem).1 _).1, fun i k l => Subtype.ext (congrArg Subtype.val (f i k l) :),
    by rwa [one_mul]⟩, one_mem_levelSet, 1, one_mem_levelSet, by rw [one_mul, ← a]; exact eq_refl2⟩
end
variable (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) (output : boundedFiberWitnesses) (red : LatticeModel.AdaptedPolynomialBasis)

include ty nat hgZero2 fb idealUnit output red in
theorem continuous_quadraticForm (hFirstInput7 : CoprimeTorsionKernelCriterion) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (rat : RationalImageAndCanonicalHeightBound) (pos : GlobalPositivityFromOnePoint) : AdKernelInvariantUnderLift := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := holds_of_components ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c, cp, h2⟩ := inner_frame_apply_eq_matrix_sum D C g s
  obtain ⟨ratConst, -, h3⟩ := rat D C g s
  obtain ⟨posConst, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + ratConst + posConst, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (base_rel_of_expansion E bs).1).1 _ _ _ _ (base_rel_of_expansion E bs).2
  rw [inv_one, Matrix.one_mul, productCoeff_zero_iff_frame] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := hFirstInput7 D p fact_prime P.y f.1 t hd
  have gi := adelic_map_pow (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (mem_gen_of_admissible hk)).2
  replace hk := admissible_pow hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := branchSelector (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := branchSelector (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : translateWitt θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (matrixCentralizer t)) = _ from
      (L.ad_rat_cast_real _).symm, L.ad_mul_vec_antisymm, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (matrixCentralizer t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.ad_map_ringHom _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.exists_rightInverse_intertwining (L.killing_det_ne_zero D.mem) e.hH.1.killingMatrix2 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have hCommute : S * P.E * ratMatrixToComplex θ = ratMatrixToComplex θ * (S * P.E) := commute_of_mem_adjoin3 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (ratMatrixToComplex θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * ratMatrixToComplex θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show ratMatrixToComplex θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : ratMatrixToComplex θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCommute, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : LatticeModel.Eq (⟨P.y, P.a, P.E * ratMatrixToComplex θ * S * P.E⟩ : CoordinateFamily e) (P.rightMulA (auxWidth p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * ratMatrixToComplex θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hCommute, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := chartPoint_exists_witness u
    trans_eq3 (cartan_embedding (Q := ⟨P.y, P.a, P.E * ratMatrixToComplex θ * S * P.E⟩) (related_of_eq w) (related_of_eq w :) k (hRNonneg3.refl2 (inChart_of_onChart o))) q)
  have z := E.height_degree_relation st.2.2 (eq_of_heightBound (conductor_bound_left_mul u _) q) (Witness.survives_mul2 u j') (.refl2 E.v (E.K ⊤) (bounded_descent_of_flatness u.1) _)
  rw [map_one, mul_one] at z
  have cm : complexMatrixEmbedding e j * complexMatrixEmbedding e j' = complexMatrixEmbedding e j' * complexMatrixEmbedding e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (commute_of_mem_adjoin3 (diagonalRatCastHom p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (mem_auxGenerators_of_mem_admissible pp.1.1)).1.2 (alpha_coroot p (matrixCentralizer t))
      rwa [fx, show ad D.L (HasBoundedProjectiveCoords p) (alpha_coroot p (matrixCentralizer t)) = _ from (B.ad_map_ringHom (diagonalRatCastHom p) _).symm] at this))]
  rw [key, key, (hu.map (complexMatrixEmbedding e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.isAut_unipotent_real e.W.subtype pp.1.2.1).1.1.1.map (complexMatrixEmbedding e))).eq_iff.symm

open TensorProduct in
theorem fin {R : Type} [CommRing R] (S : Subring R) (h : S.subtype.Etale) (x₀ : R →+* ℂ) : {x : R →+* ℂ | ∀ s ∈ S, x s = x₀ s}.Finite := by
  letI := (x₀.comp S.subtype).toAlgebra
  have : Algebra.Etale S R := RingHom.etale_algebraMap.1 h
  have := Algebra.FormallyUnramified.finite_of_free ℂ (ℂ ⊗[S] R)
  exact Finite.of_injective (fun x => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (⟨x.1, fun s => x.2 s s.2⟩ : R →ₐ[S] ℂ) fun _ _ => .all _ _)
    fun x y e => Subtype.ext (RingHom.ext fun r => by
      have := DFunLike.congr_fun e (1 ⊗ₜ r)
      simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
      exact this)
open MvPolynomial NumberField in
theorem gen (fib : Top.RelativeScaledBasisBound) {s K N} (g : normProduct.GlobalChartModel C s K N) [FiniteDimensional ℚ K] {ζ : ℂ} (z : IsAlgebraic ℚ ζ) :
    ∃ (n c : ℕ) (r : Fin n → g.R), (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.On2 x y E → C.Support2 k y →
      C.HasIntegralHeightBound k y η → ∃ k' : H.ComplexSubfield, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ HasBoundedDenominator2 (c * (η + 1)) (i.elim ζ (x ∘ r)) := by
  have : NumberField K := {}
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := g.R)).1 (RingHom.finiteType_algebraMap.1
    (RingHom.ext_int _ (algebraMap ℤ g.R) ▸ (RingHom.FiniteType.of_finitePresentation g.intervalProjection2.finitePresentation).comp
      ((RingHom.finiteType_algebraMap (A := 𝓞 K).2 inferInstance).comp (RingHom.finiteType_algebraMap (A := ℤ).2 inferInstance))))
  have hNormSmul : ∀ S : Subring g.R, (∀ i, φ (X i) ∈ S) → ∀ a, a ∈ S := fun S h a => by
    obtain ⟨a, rfl⟩ := hφ a
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => exact map_add φ _ _ ▸ add_mem a b
    | mul_X _ i a => exact map_mul φ _ _ ▸ mul_mem a (h i)
  obtain ⟨r, hNormSmul⟩ : ∃ r : Fin n → g.R, ∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S := ⟨_, hNormSmul⟩
  let ι : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap _ K)
  obtain ⟨c, h⟩ := fib _ _ {F | (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ ∀ x : g.R →+* ℂ, x.comp g.o = ι →
      eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0} (fun _ h => h.1) fun p => by
    have hAlgebraicCoeffs : ∀ q, (∀ F : MvPolynomial _ ℂ, (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ (∀ x : g.R →+* ℂ, x.comp g.o = ι →
        eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0) → eval (Sum.elim p q) F = 0) →
        ∃ x : g.R →+* ℂ, (x.comp g.o = ι ∧ x ∘ g.f = p) ∧ (fun i : Option _ => i.elim ζ (x ∘ r)) = q := fun q h => by
      have ev : ∀ p q P, eval (Sum.elim p q) (map ι (rename (Sum.map id some) P)) =
          eval₂Hom ι (Sum.elim p (q ∘ some) : Fin (C.r 3) ⊕ Fin n → ℂ) P := fun p q P => by
        rw [eval_map, eval₂_rename, Sum.elim_comp_map]; rfl
      obtain ⟨x, hx⟩ := EtaleLifting.branchSelector (eval₂Hom g.o (Sum.elim g.f r)) (hNormSmul (RingHom.range _) fun i => ⟨X (.inr i), eval₂Hom_X' _ _ _⟩)
        (eval₂Hom ι (Sum.elim p (q ∘ some))) fun P e => ev p q P ▸ h _ ⟨fun μ => coeff_map ι _ μ ▸
          (Algebra.IsAlgebraic.isAlgebraic _).algHom K.val, fun x u => by
            have := congrArg x e
            rw [map_eval₂Hom, u, map_zero, show (fun i => x (Sum.elim g.f r i)) = _ from Sum.comp_elim x g.f r] at this
            exact (ev _ _ P).trans this⟩
      refine ⟨x, ⟨RingHom.ext fun a => by simpa using hx (.C a), funext fun i => by simpa using hx (X (.inl i))⟩, funext fun i => ?_⟩
      cases i with
      | some i => simpa using hx (X (.inr i))
      | none =>
        have := h (map (algebraicClosure ℚ ℂ).val.toRingHom (.C ⟨ζ, mem_algebraicClosure_iff.2 z⟩ - X (.inr none)))
          ⟨fun μ => by rw [coeff_map]; exact mem_algebraicClosure_iff.1 (Subtype.property _), fun x _ => by simp⟩
        simpa [sub_eq_zero] using this
    refine (Set.Finite.subset (Set.Finite.image _ (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)) hAlgebraicCoeffs).countable
    obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
    · exact Set.finite_empty.subset e.le
    obtain ⟨u, u1, hEtaSpec⟩ := g.eta
    refine (fin _ hEtaSpec x₀).subset fun x m => ?_
    have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
      (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
    exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
      ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)
  refine ⟨n, c, r, hNormSmul, fun x y E k η o i ⟨hxMem, s, s0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', s', a1, a2, a3, hsBound, hsSpec⟩ := h (x ∘ g.f) _ k (s * C.θ 3 y g.i) η (fun F h => h.2 x (RingHom.ext ((g.all x).1 ⟨y, E, o⟩))) i.2.1
    (mul_ne_zero s0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl)) hxMem
    (Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show s * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = s * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩)
  have b := hsSpec none
  rw [Option.elim_none, mul_one] at b
  exact ⟨k', a1, a2, a3, fun j => ⟨inv_mul_cancel_left₀ hsBound (j.elim ζ (x ∘ r)) ▸ mul_mem (inv_mem b.1) (hsSpec (some j)).1, s', hsBound, b.2,
    (hsSpec (some j)).2⟩⟩

end PureShimura2.TangentSymplecticCorrespondence.Db
