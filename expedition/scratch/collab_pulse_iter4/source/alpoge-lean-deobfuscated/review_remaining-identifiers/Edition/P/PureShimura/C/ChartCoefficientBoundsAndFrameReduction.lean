/- Reading edition
Bounds filtration levels of chart coefficients from bounds on derivatives and jets,
descends chart data to a subring containing its coefficients, and assembles these into an
existence result for frame reductions.
-/

import P.SpecialPoints.L.LocalPolynomialAndAlgebraicBounds
import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.PureShimura.T.TransformedGrowthAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (ratMatrixToComplex GradedPairingData)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents)
open PureShimuraBounds2.C.LocalCoordinateBounds (ArithmeticBoundSystem)
section
variable {B B' : Type} [CommRing B] [CommRing B'] {N n R j : ℕ} {P : isChartPlace B N n}
theorem christoffel_structure_level_bounds {S : ℕ → B → Prop} (k : ArithmeticBoundSystem R S) (hNPos4 : N ≤ R) (n1 : n ≤ R) (ok : P.withinBounds) (hStepDegree : ∀ i l a, j ≤ l → S l a → S (l + 3) (P.d i a))
    (aevalTower_aeval_scaled : ∀ u a, u.length ≤ 3 → ∀ q, S j (P.jets u a q))
    (bs : ∀ b p q, (P.l b ᵥ* P.c p) q = ∑ i, (P.l i q * P.jets [i] b p - P.l i p * P.jets [i] b q))
    (h : ∀ i, ∃ w b, w.length ≤ 2 ∧ P.jets w b = Pi.single i 1) : (∀ i p q, S j (P.Γ i p q)) ∧ ∀ p i q, S (j + 12) (P.c p i q) := by
  replace hNPos4 := (Fintype.card_fin N).trans_le hNPos4
  have e : ∀ i u a, P.jets (i :: u) a = P.d i ∘ P.jets u a + P.jets u a ᵥ* P.Γ i := fun _ _ _ => rfl
  have g : ∀ i p q, S j (P.Γ i p q) := fun i p q => by
    obtain ⟨w, b, l, s⟩ := h p
    simpa [e, s, Pi.single_apply, apply_ite (P.d i)] using aevalTower_aeval_scaled (i :: w) b (Nat.succ_le_succ l) q
  have x : ∀ a u p q, S (j + 4 * u.length + 4) ((P.jets u a ᵥ* P.c p) q) := fun a u => by
    induction u with
    | nil => exact fun p q => (congrArg (S _) (bs a p q)).mpr (k.adjustedPlaceLogSum ((Fintype.card_fin n).trans_le n1) fun i =>
        k.sub2 (k.mul (aevalTower_aeval_scaled [] i (by simp) q) (aevalTower_aeval_scaled _ _ (by simp) p)) (k.mul (aevalTower_aeval_scaled [] i (by simp) p) (aevalTower_aeval_scaled _ _ (by simp) q)))
    | cons i u ih =>
      intro p q
      have : (P.jets (i :: u) a ᵥ* P.c p) q = P.d i ((P.jets u a ᵥ* P.c p) q) + (∑ l, (P.jets u a ᵥ* P.c p) l * P.Γ i l q +
          ∑ l, P.Γ i l p * (P.jets u a ᵥ* P.c l) q) := by
        rw [e, add_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.shiftDerivation i p), vecMul_add, vecMul_add, ← vecMul_vecMul, continuous_ad, vecMul_sum]
        simp only [vecMul_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
        simp only [vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, map_apply, Function.comp_apply,
          mul_comm (P.c p _ q)]
        ring
      rw [this]
      exact k.add (hStepDegree i _ _ (by omega) (ih p q)) (k.add (k.ofReal_dotProduct hNPos4 (ih p) fun l => k.le (g i l q)) (k.ofReal_dotProduct hNPos4 (fun l => k.le (g i l p)) fun l => ih l q))
  refine ⟨g, fun p i q => ?_⟩
  obtain ⟨w, b, l, s⟩ := h i
  simpa [s] using k.le (x b w p q) (j := j + 12)
theorem exists_descended_chart (ok : P.withinBounds) (𝒬) {φ : B' →+* B} (inj : Function.Injective φ) (a : ∀ b, P.t b ∈ φ.range ∧ ∀ i, P.l b i ∈ φ.range ∧
    ∀ j, P.Γ b i j ∈ φ.range) (a' : ∀ i, P.h i ∈ φ.range ∧ ∀ j k, P.c i j k ∈ φ.range) (q : ∀ Q ∈ 𝒬, ∀ e, (P.τ Q).coeff e ∈ φ.range)
    (st : ∀ i a, P.d i (φ a) ∈ φ.range) (g : ∀ i, ∃ w b, P.jets w b = Pi.single i 1) : ∃ P' : isChartPlace B' N n, P'.withinBounds ∧ P'.Upper φ 𝒬 P := by
  choose t ht using fun i => (a i).1
  choose c hc using fun i j k => (a' i).2 j k
  choose h hh using fun i => (a' i).1
  choose Γ hΓ using fun i j k => ((a i).2 j).2 k
  choose l hl using fun i j => ((a i).2 j).1
  choose! τ hτ using fun Q (u : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P.τ Q)).2 fun b p =>
    let ⟨e, _, v⟩ := MvPolynomial.mem_coeffs_iff.1 p; v ▸ q Q u e
  choose d hd using st
  let P' : isChartPlace B' N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P'.Upper φ 𝒬 P := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P', admissible_of_injective_and_span up inj ok fun i => ?_, up⟩
  obtain ⟨w, b, s⟩ := g i
  exact Submodule.subset_span ⟨w, b, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ])
    (congrFun ((jets_map_eq up w b).trans s) k).symm)⟩
end
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ψ : T.F →+* μ.M} {x : T.X}
theorem exists_frame_reduction (el : LinearGroup.SpecialPointFixingAutomorphism) (unipotentCriterion_holds : AlgebraicRelationProperty) (fs : BoundedFrameMatrixExists) (va : DiscreteValueAndLogHeightBounds) (pt : DomainPointsHaveHermitianLifts) (fr : LocalStructureStatement) (hk : equivariantFrameComparison) (hIgnore : hasSplitHeight μ o m ψ) {s : GradedPairingData} {l : ℕ}
    {H : Transfer4.WeightedLieData s.N l} {ν 𝒬 E₀} (sh : TaggedSlotIndex s H ν 𝒬) (adjugateTracePairing : CompatibleData D s E₀) {a : SubringExtensionData m s.m} {P : isChartPlace a.A s.N s.m} {c : FiniteCoords μ s.m} {𝓔}
    (dt : GaussianFiltrationData o ψ a P c 𝓔) (hFiltration6 : EquationsCompatible P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀) (hEvalNeZero29 : T.ev x a.u ≠ 0)
    (W : ∀ a : SubringExtensionData m s.m, isChartPlace a.A s.N s.m → Prop) (hW : W a P) :
    ∃ b : FrameReduction o m H 𝒬 E₀, GaussianFiltrationData o ψ b.toSubringExtensionData b.P c 𝓔 ∧ (b.E = fun y => 𝓔.map (μ.val y)) ∧ W b.toSubringExtensionData b.P := by
  classical
  obtain ⟨hPtSpec, ex, al⟩ := (pt T m s.m).1 a
  have ok := dt.ok
  have hFlatRep := dt.hFlatRep
  have f := fun x ε (h : a.FieldInequalityAt x ε) => fr D s l H ν 𝒬 E₀ sh adjugateTracePairing K μ c a.A P _ 𝓔 _ ε ok dt.re (hFlatRep x (chart_defined_of_unit_ne_zero a h.1)) (mem_lift2 hIgnore h)
  have iso : ∀ x ε, a.FieldInequalityAt x ε → ∃ g, EquivariantBasisChanges P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 hFiltration6).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.isUnit_of_commutesWithCalc, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q hFiltration6).1, fun γ p => ?_, fun hMem z hd => ?_⟩, fun x w u hwSpec hwAux => ?_⟩,
    dt, rfl, hW⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => hEvalNeZero29 (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ comp_map g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← map_substPoly, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := hkReal unipotentCriterion_holds va pt hk hIgnore dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (chartUnit_invariant a γ p ▸ (T.ev_smul_action γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => invariant_of_val q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.isUnit_of_commutesWithCalc b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (unipotentCriterion_holds _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : SquareMatrix s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, isChartPlace.localPairing]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((hIgnore.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (entrywiseSpecializes.one2 (pr_mem3 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (pr_mem3 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (exists_height2 a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := hkReal unipotentCriterion_holds va pt hk hIgnore dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := exists_right_inverse_of_full_rank rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have hIntertwine : ∀ Q : Polynomial ℚ, V * ratMatrixToComplex (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show ratMatrixToComplex _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine commute_of_fix (sh.standard_statement.1 ▸ sh.standard_statement.2.1.killingMatrix2) gi (fun f => hMem _ _ (val_bot4 (h.2 f))) (fun i j => hMem _ _ (v i j)) Q
      (gi.1.mul_left_cancel (eq_of_mul_right_inverse (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← hIntertwine, ← a3]
    exact congrArg (fun M : SquareMatrix D.n ℂ => g * (V * M)) (ad_map_ringHom (Rat.castHom ℂ) z).symm
  · have hTendsto : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := chart_coords_differentiable K hwSpec (Metric.mem_ball_self one_pos)
      hwAux ▸ ((scaleFactor5.Ab.tendsto_pt_nhdsWithin K.toThetaCoordinateChange (hwSpec.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (pr_mem3 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuousOn_ev_section K o a.hu.1 _
      (pr_mem3 o x)).tendsto.comp hTendsto).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (hwSpec.2.1 z p1)).1
    have r := e ▸ hFlatRep _ (chart_defined_of_unit_ne_zero a p2)
    have v := e ▸ mem_lift2 hIgnore h
    have hSpec := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (mem_lift2 hIgnore (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (hwSpec.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((hasDerivAt_val_chain hwSpec p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (hasDerivAt_val_chain hwSpec p1 r (hSpec i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (entrywiseSpecializes.mul r.1 (fun _ _ => v _) (fun i k => ⟨hSpec i k, rfl⟩) i k).2)

end PureShimura2.matrixSubring2.P
