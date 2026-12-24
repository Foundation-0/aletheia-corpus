/- Reading edition
Proves closure of integral group elements under maps, products and inverses, then lifts
congruence relations along étale maps to obtain scaling elements realizing higher
congruences.
-/

import P.PureShimura.U.UniformizationAndWeightDiagonalLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : SquareMatrix n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : LocalAlgebraicChart n m R} {U J : degreeFactor2 p W m}

theorem map16 (h : isFiberwiseGroupValued H g) (f : A →+* B) : isFiberwiseGroupValued H (g.map f) := ⟨isAutomorphism_map h.1 f, fun F _ f' => h.2 F (f'.comp f)⟩
theorem mul23 (h : isFiberwiseGroupValued H g) (h' : isFiberwiseGroupValued H g') : isFiberwiseGroupValued H (g * g') := ⟨(bounded_mul4 (supported_top_iff_automorph.2 h.1) (supported_top_iff_automorph.2 h'.1)).1, fun F _ f => by
  rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem inv5 (γ : IsGoodRing H A) (h : isFiberwiseGroupValued H g) : isFiberwiseGroupValued H g⁻¹ := ⟨(nonsing_inv (supported_top_iff_automorph.2 h.1)).1, fun F _ f => by
  rw [inv_map (bounded_det2 (supported_top_iff_automorph.2 h.1))]; exact inv_mem7 (γ.map f).toTaggedIndex (h.2 F f)⟩
theorem map_map_comm_of_intertwine {φ : A →+* A} {ψ : B →+* B} {f : A →+* B} (e : ψ.comp f = f.comp φ) : (g.map φ).map f = (g.map f).map ψ :=
  Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem map_frobenius2 {φ : A →+* A} {ψ : B →+* B} {f : A →+* B} (e : ψ.comp f = f.comp φ) (h : tailComplementSum p k (g.map φ * g') g) :
    tailComplementSum p k ((g.map f).map ψ * g'.map f) (g.map f) := by
  rw [← map_map_comm_of_intertwine e, ← Matrix.map_mul]; exact map23 h f
theorem exists_liftingInputData_mul_left (hSpec56 : ChartDerivationBasis) (hTransport13 : IsPadicHenselRing p W) (γ : IsGoodRing H J.S) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (I : LiftingInputData p H μ σ 0 a J) {u h : SquareMatrix n J.S}
    (hUBound15 : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) u) (e : I.c.G = hCofWeight p H μ _ * u) (hHBound7 : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) h) (ih : isFiberwiseGroupValued H h)
    (s : tailComplementSum p k (h.map I.c.φ * u) h) : ∃ I' : LiftingInputData p H μ σ k a J, I'.x = I.x ∧ I'.e = h * I.e := by
  obtain ⟨-, d, -, ch, -⟩ := hSpec56 p W m J hTransport13
  have ht : ∀ i, J.t i = I.c.t i := fun i => (I.guardedPhi i).2.symm
  have hd : ∀ i f, I.c.d i f = d i f := fun i f =>
    (ch _ (.id _) _ J.pad.2.toIsHausdorff f).trans (by simp [ht, I.ok.1.dt])
  have a' := bounded_mul4 (bounded_mul4 (map_ringHom2 hHBound7 I.c.φ) hUBound15) (nonsing_inv hHBound7)
  have e' := nonsing_inv_mul_cancel_right h (h.map I.c.φ * u) (bounded_det2 hHBound7)
  have cm : Intertwining2 I.c.φ I.c.G (hCofWeight p H μ _ * (h.map I.c.φ * u * h⁻¹)) h := by
    rw [Intertwining2, mul_assoc, e', e, ← mul_assoc, weight_diagonal_commute (map_ringHom2 hHBound7 _), mul_assoc]
  obtain ⟨A', ok, fl⟩ := exists_extension_chart γ w I.ok.1 (fun x δ f => by simpa only [hd, ← ht] using ch _ x δ J.pad.2.toIsHausdorff f) hHBound7.1
    (lowerTriangular_of_automorphism hHBound7) ⟨_, supported_top_iff_automorph.2 a'.1, rfl⟩ cm
  obtain ⟨G₀, fb, c⟩ := I.fr.2.2.2
  exact ⟨⟨I.x, ⟨I.c.t, I.c.d, A', I.c.φ, hCofWeight p H μ _ * (h.map I.c.φ * u * h⁻¹)⟩, h * I.e,
     I.guardedPhi, ⟨ok, I.ok.2.1, _, a', padic_congr_cancel_unit_right (bounded_det2 hHBound7) (by rw [e', one_mul]; exact s), rfl⟩, mul23 ih I.fr.1,
    isWeightTriangular_mul (lowerTriangular_of_automorphism hHBound7) I.fr.2.1, fun δ => (mul_left_gauge (I.fr.2.2.1 δ) h).trans ((congrArg (· * I.e) (fl (.id _) δ)).trans (mul_assoc _ _ _)),
    G₀, fb, by rw [Intertwining2, ← mul_assoc, show _ * h = _ from cm, mul_assoc, show _ * I.e = _ from c, Matrix.map_mul, mul_assoc]⟩, rfl, rfl⟩
theorem eq_zero_of_zsmul_eq_zero (el : liftingProperty) (quarterMin : AdmissibleExtension) (hc : c < p) (κ : isDefinedAtLevel H c) (hTransport13 : IsPadicHenselRing p W) (σ : W →+* W) {π : R →+* B} (intervalProjection2 : isEtaleModP p π) (Q : TorsionApproximation p B)
    {φ ψ} (l : Lift p ψ) (e : ψ.comp π = π.comp φ) {u : SquareMatrix n R} {h : SquareMatrix n B} (hHBound7 : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) h) (ih : isFiberwiseGroupValued H h)
    (s : tailComplementSum p (k + 1) (h.map ψ * u.map π) h) (P : TorsionApproximation p A) (q : (pIdeal p A).IsPrime) (j : W →+* A) {z z' : B →+* A}
    (x : z.comp π = z'.comp π) : ∃ g ∈ frobeniusFixedGroup H μ σ, tailComplementSum p (k + 1) (h.map z') (g.map j * h.map z) := by
  obtain ⟨T, _, i, i', PT, e1, y, hY⟩ := quarterMin p R B B π hTransport13.1 Q intervalProjection2 π Q.1
  obtain ⟨χ, l', c1⟩ := exists_compatible_frobenius_lift el hTransport13.1 PT e1 l
  have c2 : χ.comp i' = i'.comp ψ := frobenius_commutes_of_etaleModP el hTransport13.1 Q intervalProjection2 PT l l' e (by
    rw [y, ← RingHom.comp_assoc, c1, RingHom.comp_assoc, e, RingHom.comp_assoc])
  obtain ⟨w, ⟨rfl, rfl⟩, -⟩ := hY A z z' P.2 x.symm
  obtain ⟨f, hFMem, hFProp, hFMul⟩ : ∃ f, isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) f ∧ isFiberwiseGroupValued H f ∧ f * h.map i = h.map i' := ⟨_, bounded_mul4 (map_ringHom2 hHBound7 i') (nonsing_inv (map_ringHom2 hHBound7 i)),
    mul23 (map16 ih i') (inv5 (κ.std_properties T (factorial_isUnit_of_lt_prime hTransport13.1 hc (base_scale_input PT))).1 (map16 ih i)),
    nonsing_inv_mul_cancel_right _ _ (bounded_det2 (map_ringHom2 hHBound7 i))⟩
  have s2 := map_frobenius2 c2 s
  rw [← hFMul, Matrix.map_mul, mul_assoc, show (u.map π).map i' = (u.map π).map i from
    Matrix.ext fun _ _ => DFunLike.congr_fun y _] at s2
  have := padic_congr_cancel_unit_right (bounded_det2 (map_ringHom2 hHBound7 i)) (trans10 (mul22 padic_congr_refl (symm14 (map_frobenius2 c1 s))) s2)
  choose t ht using fun r r' => exists_int_congr_of_frobenius_fixed hTransport13.1 PT.1 l' w q (k + 1) _ (Ideal.mem_span_singleton.1 (this r r'))
  obtain ⟨g, hg, e⟩ := exists_frobenius_fixed_congr hTransport13.1 hc κ σ hTransport13.2.1 hTransport13.2.2.1 j P q (map_ringHom2 hFMem w) (map16 hFProp w) (z := of t)
    fun r r' => Ideal.mem_span_singleton.2 (ht r r')
  refine ⟨g, hg, trans10 ?_ (mul22 e padic_congr_refl)⟩
  rw [show h.map (w.comp i') = (h.map i').map w from rfl, ← hFMul, Matrix.map_mul]; exact padic_congr_refl

theorem congruence_lifting_assembly (h : FiniteGrowthAlgebra.domainAutomorphismProperties) (h' : FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity) (ex : liftExists4) (el : liftingProperty) (quarterMin : AdmissibleExtension) (cl : FrobeniusStructureExistence) (e1 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) (fb : factorization3) : LevelRaisingCoverExists :=
    fun n l H s => by
  obtain ⟨c, c0, κ, ignoreExtra⟩ := exists_factorial_bound h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U hTransport13 hU I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, padic_congr_zero⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, map_one9 σ⟩, padic_congr_zero⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U hTransport13 hU).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], TorsionApproximation p T → IsGoodRing H T := fun P => (κ.std_properties _ (factorial_isUnit_of_lt_prime hp hc (base_scale_input P))).1
  obtain ⟨u, hUBound15, -, hUnitMem⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := exists_frobenius_lift_all_levels ex el hp hc κ ignoreExtra U.pad I.ok.1.pad.2 hUBound15 (hu u hUnitMem) k
  let V : degreeFactor2 p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ comp9 U.intervalProjection2 b.intervalProjection2⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V hTransport13
  obtain ⟨η, hEta, hη⟩ := exists_idempotent_detecting hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, hLocalMap, hLocalControl, ub⟩ := loc η
  have hm' : harm U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have hCompEq : I'.c.φ.comp π = π.comp ψ := frobenius_commutes_of_etaleModP el hp b.pad b.intervalProjection2 J.pad b.ignoreExtra I'.ok.1.pad.2 b.stabilizer_proj_eq_of_cond_indep φ'
  have hMappedG : isFiberwiseGroupValued H (g.map π) := ⟨isAutomorphism_map b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := map_frobenius2 hCompEq b.eq
  obtain ⟨I₁, x₁, e₁⟩ := exists_liftingInputData_mul_left e3 hTransport13 (γ J.pad) w I' (map_ringHom2 (map_ringHom2 hUBound15 i) π) (by rw [G', hUnitMem, Matrix.map_mul, pScaling_map]; rfl)
    (map_ringHom2 b.aut π) hMappedG sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (finite_of_finite_mod_p π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f hSupported hMem ⟨v, hVector, hValuation, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := hLocalMap y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π hEta).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := hLocalControl (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U hTransport13).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := exists_algClosed_ker_eq Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.mulVec_surjective F f z
    have := map_eq_zero_of_mem z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := bounded_det2 (map_ringHom2 (supported_top_iff_automorph.2 hSupported.1) φ)
    have hConstraint := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ isWeightTriangular_mul (inv10 (isWeightTriangular_map hMem φ) d)
      (cm ▸ isWeightTriangular_mul (isWeightTriangular_mul weight_diagonal_lowerTriangular (lowerTriangular_of_automorphism hVector)) hMem))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (uniformization_map3 f₀ y hConstraint)
    have hPointData := map16 I.fr.1 y
    have de := bounded_det2 (supported_top_iff_automorph.2 hPointData.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', isFiberwiseGroupValued H θ' ∧ isWeightTriangular H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, mul23 hSupported (inv5 (γ P) hPointData),
      isWeightTriangular_mul hMem (inv10 (isWeightTriangular_map I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : Intertwining2 φ (hCofWeight p H μ A * u.map y) (hCofWeight p H μ A * v) θ := eq_of_mul_right_eq de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← map_map_comm_of_intertwine hConstraint.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, hUnitMem, Matrix.map_mul, Matrix.map_mul, pScaling_map, mul_assoc (θ.map φ)])
    have hTheta : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) θ := ⟨i'.1, subfamily_of_twisted_relation w P (map_ringHom2 hUBound15 y) hVector f' c₁⟩
    rw [Intertwining2, ← mul_assoc, ← weight_diagonal_commute (map_ringHom2 hTheta φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, hGram⟩, hUnique⟩ := b.un A φ y θ P l hConstraint.symm hTheta padic_congr_zero (by
      rw [← pScaling_mul_left_cancel P.1 c₁]; simpa only [one_mul] using mul22 hValuation (padic_congr_refl (g := θ)))
    obtain ⟨t, rfl, hTranslation⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := exists_algClosed_ker_eq M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (natCast_mem_maximal P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (map_eq_of_congr_succ_char_p hGram p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact mul22 hGram padic_congr_refl⟩, fun t' ⟨hPointEq, y2⟩ => hTranslation _ (hUnique _ ⟨hPointEq, ?_⟩)⟩
    rw [ev, hPointEq] at y2
    exact padic_congr_cancel_unit_right de y2
  · obtain ⟨f, hf, t⟩ := eq_zero_of_zsmul_eq_zero el quarterMin hc κ hTransport13 σ ((e3 p W m U hTransport13).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (map_ringHom2 b.aut π) hMappedG sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact mul22 t padic_congr_refl⟩

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
