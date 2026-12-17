/- Reading edition
Proves lifting and algebraicity lemmas for p-adically complete rings, including that
algebraic entries of a product with an invertible matrix give algebraic entries, and
defines regularity of unit subobject elements.
-/

import P.PureShimura.E.EtaleChartsDensityAndFiniteCovers
import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ChartAmalgamation
open Matrix LatticeModel LatticeModel.TriBits centralizerSet
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : degreeFactor2 p W m}
  {β : A →+* B}

theorem exists_bounded_algebraic_lift (s : IsSaturated2 p β) (q : (pIdeal p B).IsPrime) : (pIdeal p A).IsPrime :=
  (le_antisymm (fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) (PureShimura2.IsPrimrecBoundedIndex.span_le_comap β) : (pIdeal p B).comap β = pIdeal p A) ▸ q.comap β
theorem congruence_level_transfer (el : liftingProperty) (hp : p.Prime) {η : R →+* S} (k : TorsionApproximation p S) (intervalProjection2 : isEtaleModP p η) (s : IsSaturated2 p β) (a : IsAdicComplete (pIdeal p A) A)
    (b : IsAdicComplete (pIdeal p B) B) {x : R →+* A} {F : S →+* B} (e : F.comp η = β.comp x)
    (h : ∀ v, ∃ u, mk (pIdeal p B) (F v) = mk _ (β u)) : ∃ f : S →+* A, f.comp η = x ∧ β.comp f = F := by
  obtain ⟨g, hg⟩ := branchSelector s ((mk _).comp F) h
  have i : Function.Injective (mapModP (p := p) β) :=
    Ideal.quotientMap_injective' fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))
  obtain ⟨f, ⟨rfl, f2⟩, -⟩ := el p R S A η hp k intervalProjection2 _ a (mem_span_singleton_self _) x g
    (RingHom.ext fun r => i ((DFunLike.congr_fun hg _).trans (congrArg (mk _) (DFunLike.congr_fun e r))))
  exact ⟨f, f2, (el p R S B η hp k intervalProjection2 _ b (mem_span_singleton_self _) (β.comp x) ((mk _).comp F) (congrArg (mk _).comp e)).unique
    ⟨RingHom.ext (DFunLike.congr_fun hg), congrArg β.comp f2⟩ ⟨rfl, e⟩⟩
theorem homogeneous_trans {τ π l} (a : harm U T τ) (b : harm U V π) (e : RingHom.comp l τ = π) : harm T V l :=
  ⟨(a.comp_j_eq l).symm.trans (e ▸ b.1), fun i => by rw [← a.2, ← b.2, ← e]; rfl⟩
theorem powerConstraints_singleton {π : U.S →+* V.S} {z s u} (k : u ∈ s) : PowerOfTwoConstraints π z s → PowerOfTwoConstraints π z {u} := fun ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, h⟩ =>
  ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, fun _ e => e ▸ h u k⟩
theorem firstErrorBound {n : ℕ} {x x' : R →+* A} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1) (d : ∀ r, (p : A) ∣ x r - x' r) :
    (p : A) ∣ ∑ l, x (u l) * x' (u' l) - 1 := by
  convert dvd_sub (p_dvd_map_of_p_dvd x h) (Finset.dvd_sum (s := Finset.univ) fun l _ => (d (u' l)).mul_left (x (u l))) using 1
  simp only [map_sub, map_sum, map_mul, map_one, mul_sub, Finset.sum_sub_distrib]
  ring
theorem cast_val_of_dvd (w : IsPadicHenselRing p W) (el : liftingProperty) (ex : liftExists4) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (hPt : ChartSectionDensityFacts) {π} (a : harm U V π) (d : U.Db) (y : R →+* V.S)
    {ι : Type} [Fintype ι] (c : ι → R) {C : Subring (R ⧸ pIdeal p R)} (intervalProjection2 : C.subtype.Etale)
    (le : C ≤ .closure (Set.range fun i => mk _ (c i))) (s : IsSaturated2 p β) (hCompleteA : IsAdicComplete (pIdeal p A) A)
    (hCompleteB : IsAdicComplete (pIdeal p B) B) [Nontrivial B] (q : (pIdeal p A).IsPrime) {f : U.S →+* A} {F : V.S →+* B} (e : F.comp π = β.comp f)
    (h : ∀ r, ∃ u, (p : B) ∣ F (y r) - β u) (k : ∀ i, ∃ t r, IsUnit (f t) ∧ (p : V.S) ∣ π t * y (c i) - π r) :
    ∃ (U' V' : degreeFactor2 p W m) (τ : U.S →+* U'.S) (ρ : V.S →+* V'.S) (ω : U'.S →+* V'.S) (f' : U'.S →+* A), harm U U' τ ∧ harm V V' ρ ∧
      harm U' V' ω ∧ U'.Db ∧ Nontrivial V'.S ∧ ρ.comp π = ω.comp τ ∧ f'.comp τ = f ∧ ∀ r, ∃ v, (p : V'.S) ∣ ρ (y r) - ω v := by
  choose t r t1 t2 using k
  have hMapProdUnit : IsUnit (f (∏ i, t i)) := by rw [map_prod]; exact IsUnit.prod_univ_iff.2 t1
  obtain ⟨U₁, π₁, a1, d1, u1, x1⟩ := compare_of_coordinate_dependence w e1 (∏ i, t i) d (fun n => q.ne_top (Ideal.eq_top_of_isUnit_mem _ (PureShimura2.IsPrimrecBoundedIndex.span_le_comap f n) hMapProdUnit))
    (mem_span_singleton_self _) fun _ n => (mem_span_singleton.1 n).mul_left _
  obtain ⟨f₁, rfl⟩ := x1 A f hCompleteA hMapProdUnit
  obtain ⟨V₁, ρ₁, ω₁, hRhoOneSpec, hOmegaOneSpec, hPairOneRelation, hPairOneConclusion⟩ := pairing5 w quarterMin e3 a a1
  obtain ⟨F₁, rfl, c1⟩ := hPairOneConclusion B F (β.comp f₁) hCompleteB e.symm
  have j : ∀ x, ω₁ (π₁ x) = ρ₁ (π x) := DFunLike.congr_fun hPairOneRelation
  obtain ⟨T, τ, l, g1, g2, hLRelation, hLCompat⟩ := exists_int_lift_of_reduction w ex el hOmegaOneSpec (((hPt p W m U₁ w).2 V₁ ω₁ hOmegaOneSpec).2.2.1 d1 F₁.domain_nontrivial).1 C intervalProjection2
    (mapModP (ρ₁.comp y)) fun v n => ((Subring.closure_le (t := ((mk _).comp ω₁).range.comap (mapModP (ρ₁.comp y)))).2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨o, ho⟩ := (isUnit_of_dvd_unit (map_dvd π₁ (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) u1).exists_left_inv
      have := (p_dvd_map_of_p_dvd ρ₁ (t2 i)).mul_left (ω₁ o)
      rw [map_sub, map_mul, ← j, ← j, mul_sub, ← mul_assoc, ← map_mul, ho, map_one, one_mul, ← map_mul] at this
      exact ⟨_, (mk_eq_mk_iff_dvd.2 this).symm⟩) (le n)).imp fun _ => Eq.symm
  obtain ⟨f₂, rfl, hFTwoSpec⟩ := congruence_level_transfer el w.1 T.pad ((e3 p W m U₁ w).1 T τ g1) s hCompleteA hCompleteB (x := f₁) (F := F₁.comp l)
    (by rw [RingHom.comp_assoc, g2, c1]) fun v => (hLCompat (((mk _).comp β).range.comap (mapModP F₁))
      (fun u => ⟨f₁ u, congrArg (mk _) (DFunLike.congr_fun c1 u).symm⟩) (fun u => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact (h u).imp fun _ n => (mk_eq_mk_iff_dvd.2 n).symm) v).imp fun _ => Eq.symm
  obtain ⟨U₂, π₂, f₃, hPiTwoSpec, hFThreeSpec, rfl⟩ := composeLeft w e1 hCompleteA q f₂
  obtain ⟨V₂, ρ₂, ω, hRhoTwoSpec, hOmegaSpec, hPairTwoRelation, hPairTwoConclusion⟩ := pairing5 w quarterMin e3 (homogeneous_trans g1 hOmegaOneSpec g2) hPiTwoSpec
  obtain ⟨F₂, -⟩ := hPairTwoConclusion B F₁ (β.comp f₃) hCompleteB hFTwoSpec
  have j' : ∀ x, ω (π₂ x) = ρ₂ (l x) := DFunLike.congr_fun hPairTwoRelation
  exact ⟨U₂, V₂, π₂.comp (τ.comp π₁), ρ₂.comp ρ₁, ω, f₃, (a1.comp g1).comp hPiTwoSpec, hRhoOneSpec.comp hRhoTwoSpec, hOmegaSpec, hFThreeSpec, F₂.domain_nontrivial,
    RingHom.ext fun u => ((j' _).trans (congrArg ρ₂ ((DFunLike.congr_fun g2 _).trans (j u)))).symm, rfl,
    fun u => (hLRelation (mk _ u)).elim fun v n => ⟨π₂ v, by rw [j']; exact map_sub ρ₂ _ _ ▸ p_dvd_map_of_p_dvd ρ₂ (mk_eq_mk_iff_dvd.1 n)⟩⟩
theorem isAlgebraic_of_injective_algebraMap [Algebra A B] (i : Function.Injective (algebraMap A B)) {Z : Subring A} {x : R →+* A} (h : ∀ r, x r ∈ Z) {u : A}
    (k : IsAlgebraic ((algebraMap A B).comp x).range (algebraMap A B u)) : IsAlgebraic Z u := by
  obtain ⟨θ, e⟩ := exists_factor_of_range (algebraMap Z B) (i.comp Subtype.val_injective) ((algebraMap A B).comp x).range.subtype
    (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, h r⟩, rfl⟩)
  exact (isAlgebraic_algebraMap_iff i).1 (k.ringHom_of_comp_eq θ (RingHom.id B) (.of_comp (f := algebraMap Z B) (by
    rw [← RingHom.coe_comp, e]; exact Subtype.val_injective)) e)
theorem algebraic_of_mul_algebraic [IsDomain B] {n : ℕ} {Z : Subring B} (h : ∀ a, β a ∈ Z) {g : SquareMatrix n B} {k : SquareMatrix n A} (d : β k.det ≠ 0)
    (a : ∀ i j, IsAlgebraic Z ((g * k.map β) i j)) (i j) : IsAlgebraic Z (g i j) := by
  have u : ∀ a, IsAlgebraic Z (β a) := fun a => isAlgebraic_algebraMap (⟨_, h a⟩ : Z)
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero d) (u _) ?_
  rw [show β k.det * g i j = (g * k.map β * k.adjugate.map β) i j by
    rw [mul_assoc, show k.adjugate.map β = (k.map β).adjugate from β.map_adjugate k, mul_adjugate, mul_smul_comm, mul_one, β.map_det]
    rfl, Matrix.mul_apply]
  exact sum_mem (S := Subalgebra.algebraicClosure Z B) fun l _ => (a i l).mul (u _)
theorem finite_coord_valuations_below_one {n l : ℕ} {H : Transfer4.WeightedLieData n l} {μ} {g : SquareMatrix n A} (h : ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ FiniteGrowthAlgebra.hPrimeCase ⊤ μ) : isWeightTriangular H μ g :=
  fun i j c => by_contra fun z => c.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (h i j z).2))
def regularityProp : Prop := ForAllLargePrimes fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], TorsionApproximation p A → LatticeModel.TriBits.TaggedIndex H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ PeriodData p H μ σ N,
  isWeightTriangular H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem regularity4 : regularityProp := fun _ _ H s => (curve_point_gives_solution s).imp fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : FiniteGrowthAlgebra.TaggedIndex H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.six_isUnit),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.six_isUnit), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.ResidueVector i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from FiniteGrowthAlgebra.coeff_operator_eigen_eq i] at this
      rw [FiniteGrowthAlgebra.coeff_operator_eigen_eq]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (finite_coord_valuations_below_one fun i j => not_imp_comm.1 ((γ.G_le_heightSubmodule h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, map_weightPowerDiagonal, diagScale, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (isUnit_det2 ((γ.mem_lieAut_of_mem_G h).1.map j.mapMatrix)).isRegular⟩

end PureShimura2.FrobeniusChartsAndTransfer.ChartAmalgamation
