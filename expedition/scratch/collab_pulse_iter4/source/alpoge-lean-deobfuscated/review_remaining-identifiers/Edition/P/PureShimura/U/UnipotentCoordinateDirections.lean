/- Reading edition
Defines coordinate directions from integer data and their span under conjugation, proves
membership, positivity of translates, periodicity of slash values along integer multiples,
and boundedness along imaginary directions.
-/

import P.PureShimura.B.BoundedShiftValueSets
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.P.PeriodicQExpansionGrowth
import P.PureShimura.W.WeightedUnitProjectionSums

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Matrix Complex Filter Topology Metric PureShimura2.L PureShimura2.EntrywiseAnalyticAt.Y PureShimura2.Z.Lattice5
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra mul_mem12 isAutomorphismMatrix_inv vector_mem_analyticAt_iff)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance certificateBoxes blockMinGram)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain integral_automorph_props)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} {ψ : Vec2 D.n ℝ → ℂ} {k : ℕ} {x : Vec2 D.n ℝ} {Z Z' n : Vec2 D.n ℂ} {P : ℕ} {𝒲 : Submodule ℂ (Vec2 D.n ℂ)}
open PureShimura2.E.Estimates31
open W (isIrreducibleDatum boundedIntegralGeneratorData)

def hNormHeight2 (a : D.NilpotentConeData) (j : Fin a.m) : Vec2 D.n ℂ := fun i => (a.N j i : ℂ)
def toFamily2 (a : D.NilpotentConeData) : Submodule ℂ (Vec2 D.n ℂ) := Submodule.span ℂ {Z | ∃ ω ∈ adCentralizer D.L ℂ, ∃ j, Z = ω *ᵥ hNormHeight2 a j}
variable (a : D.NilpotentConeData)
theorem coordinate_vector_mem_span (j : Fin a.m) : hNormHeight2 a j ∈ toFamily2 a := Submodule.subset_span ⟨1, one_mem _, j, (one_mulVec _).symm⟩
theorem exists_fourth_roots : Ab (toFamily2 a) := by
  have ind : ∀ A B A' B' : SquareMatrix D.n ℂ, (∀ ω ∈ adCentralizer D.L ℂ, ω * A = A * ω ∧ ω * A' = A' * ω) →
      (∀ j, A * ad D.L ℂ (hNormHeight2 a j) * B = A' * ad D.L ℂ (hNormHeight2 a j) * B') → ∀ Z ∈ toFamily2 a, A * ad D.L ℂ Z * B = A' * ad D.L ℂ Z * B' :=
    fun A B A' B' c h Z m => by
      induction m using Submodule.span_induction with
      | mem Z m =>
        obtain ⟨ω, o, j, rfl⟩ := m
        rw [ad_mulVec_of_mem o, ← mul_assoc A, ← mul_assoc A', ← (c ω o).1, ← (c ω o).2, mul_assoc ω, mul_assoc ω, mul_assoc ω, mul_assoc ω, h]
      | zero => rw [ad_zero, mul_zero, zero_mul, mul_zero, zero_mul]
      | add _ _ _ _ i i' => rw [ad_add, mul_add, add_mul, mul_add, add_mul, i, i']
      | smul _ _ _ i => rw [ad_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, i]
  have c : ∀ {ω}, ω ∈ adCentralizer D.L ℂ → ∀ x, Commute ω (ad D.L ℂ x) := mem_centralizer_iff3.1
  have e : ∀ j, ad D.L ℂ (hNormHeight2 a j) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ (a.N j)) := fun j => ad_intCast3 ℂ _
  have hCommute : ∀ x, (∀ j, ad D.L ℂ x * ad D.L ℂ (hNormHeight2 a j) = ad D.L ℂ (hNormHeight2 a j) * ad D.L ℂ x) → ∀ Z ∈ toFamily2 a,
      ad D.L ℂ Z * ad D.L ℂ x = ad D.L ℂ x * ad D.L ℂ Z := fun x h Z m => by
    simpa only [mul_one, one_mul] using ind 1 (ad D.L ℂ x) (ad D.L ℂ x) 1 (fun ω o => ⟨Commute.one_right ω, c o x⟩)
      (fun j => by rw [mul_one, one_mul, h]) Z m
  have i0 : ∀ A B : SquareMatrix D.n ℂ, (∀ ω ∈ adCentralizer D.L ℂ, ω * A = A * ω) → (∀ j, A * ad D.L ℂ (hNormHeight2 a j) * B = 0) → ∀ Z ∈ toFamily2 a,
      A * ad D.L ℂ Z * B = 0 := fun A B o h Z m =>
    (ind A B 0 0 (fun ω m => ⟨o ω m, Commute.zero_right ω⟩) (fun j => (h j).trans (mul_zero _).symm) Z m).trans (mul_zero _)
  refine fun Z m Z' m' => ⟨hCommute Z' (fun j => hCommute _ (fun i => ?_) Z' m') Z m, fun Z'' m'' => (mul_one _).symm.trans (i0 _ 1
    (fun ω o => (c o Z).mul_right (c o Z')) (fun l => (mul_one _).trans (i0 _ _ (fun ω o => c o Z) (fun j => ?_) Z' m')) Z'' m'')⟩
  · have := ad_bracket_eq_commutator (L := D.L) (a.N j) (a.N i)
    rw [(a.stabilizer_proj_eq_of_cond_indep j i i).1, ad_zero, eq_comm, sub_eq_zero] at this
    rw [e, e, ← map_mul, ← map_mul, this]
  · rw [mul_assoc, ← one_mul (ad D.L ℂ Z)]
    exact i0 1 _ (fun ω _ => Commute.one_right ω) (fun i => by
      rw [one_mul, ← mul_assoc, e, e, e, ← map_mul, ← map_mul, (a.stabilizer_proj_eq_of_cond_indep i j l).2, map_zero]) Z m
theorem hOneLeZ2 (j : Fin a.m) (ζ : ℂ) : a.coordVal (Pi.single j ζ) = ζ • hNormHeight2 a j := by
  rw [Datum2.NilpotentConeData.coordVal, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rfl
theorem im_single_nonneg (j : Fin a.m) {ζ : ℂ} (h : 0 ≤ ζ.im) (i : Fin a.m) : 0 ≤ ((Pi.single j ζ : Fin a.m → ℂ) i).im := by
  rw [Pi.single_apply]; split_ifs; exacts [h, le_rfl]
theorem within_bounds_smul_coordinate (j : Fin a.m) (hx : x ∈ D.X) {ζ : ℂ} (h : 0 ≤ ζ.im) : withinBounds x (ζ • hNormHeight2 a j) := by
  rw [← hOneLeZ2]; exact a.pos _ (im_single_nonneg a j h) x hx
variable (ψ k P) in
def ModularTransformationLaw : Prop := ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, ψ (act2 (γ ^ P) y) = D.idx5 (domainActionMatrix D (γ ^ P)) y ^ k * ψ y
variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem val_periodic_integer_shift (l : ModularTransformationLaw ψ k P) (j : Fin a.m) (hx : x ∈ D.X) (m : ℤ) : val ψ k x ((2 * (3 * P : ℕ) * m : ℂ) • hNormHeight2 a j) = ψ x := by
  obtain ⟨γ, g1, -, hGammaSpec⟩ := indicatorWeight domain_automorphism_properties3 a 3 (Pi.single j m)
  rw [show (fun i => (2 * (3 : ℕ) * (Pi.single j m : Fin a.m → ℤ) i : ℂ)) = Pi.single j (2 * (3 : ℕ) * m : ℂ) from funext fun i => by
    rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp, hOneLeZ2] at hGammaSpec
  have e : ∀ P : ℕ, D.e2 ((2 * (3 * P : ℕ) * m : ℂ) • hNormHeight2 a j) = domainActionMatrix D (γ ^ P) := fun P => by
    induction P with
    | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, e2_zero3, pow_zero]; exact (cast_integral_matrix_one (R := ℂ)).symm
    | succ P ih => rw [Nat.mul_succ, Nat.cast_add, mul_add, add_mul, add_smul, (exists_fourth_roots a).add (Submodule.smul_mem _ _ (coordinate_vector_mem_span a j))
        (Submodule.smul_mem _ _ (coordinate_vector_mem_span a j)), ih, ← hGammaSpec, pow_succ, EntrywiseAnalyticAt.P.action_mul6]
  have b := integral_automorph_props (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (pow_mem g1 P))
  rw [val, e, chosenPoint_eq domain_automorphism_properties3 hx b.1 (b.2.2 x hx), l γ g1 x hx, mul_div_cancel_left₀ _ (pow_ne_zero _ ((cn D).1 _ b.1 x hx _ (b.2.2 x hx)).1)]
variable (c : ThetaCoordinateChange D) (P0 : 0 < P) {k' : ℕ} {f g : Vec2 D.n ℝ → ℂ} (hψ : D.IsHolomorphicAtIdentity ψ) (hf : f ∈ D.polynomialGrowthFunctions) (hg : g ∈ D.polynomialGrowthFunctions) (hIndependent3 : ModularTransformationLaw ψ k P)
  (ignoreExtra : ModularTransformationLaw f (k + k') P) (size2 : ModularTransformationLaw g k' P) (e : ∀ y ∈ D.X, f y = ψ y * g y) (n0 : ∃ y ∈ D.X, g y ≠ 0)
include c P0 hψ hf hg hIndependent3 ignoreExtra size2 e n0
theorem exists_periodic_growth_bound (j : Fin a.m) : ∃ C : ℝ, 0 ≤ C ∧ PeriodicExpGrowthBound ψ k (hNormHeight2 a j) (2 * (3 * P : ℕ)) C := by
  have ms := fun ζ : ℂ => (toFamily2 a).smul_mem ζ (coordinate_vector_mem_span a j)
  have up : ∀ u w, D.IsHolomorphicAtIdentity u → ModularTransformationLaw u w P → Upper c.Ω (3 * P) fun q => val u w (c.pt q.2) (q.1 • hNormHeight2 a j) := fun u w h l ζ z v hWitness => by
    have hx := (c.bij.1 v hWitness).1
    have o := within_bounds_smul_coordinate a j hx z
    refine ⟨val_analyticAt_chart_parameters cn h c (F := fun ζ : ℂ => ζ • hNormHeight2 a j) (analyticAt_id.smul analyticAt_const) (fun q => (exists_fourth_roots a).isAut_unipotent_real (ms q)) hWitness o, fun m => ?_⟩
    show val u w (c.pt v) ((2 * (3 * P : ℕ) * m + ζ) • hNormHeight2 a j) = val u w (c.pt v) (ζ • hNormHeight2 a j)
    rw [add_smul, (spliceComm cn (exists_fourth_roots a) hx (ms _) (ms _) o (within_bounds_smul_coordinate a j (movesTo_movedPoint o).1 (by simp))).2, val_periodic_integer_shift a cn l j (movesTo_movedPoint o).1]
    rfl
  have hContinuous : ∀ u w, u ∈ D.polynomialGrowthFunctions → LocallyPolynomiallyBounded c.Ω fun q => val u w (c.pt q.2) (q.1 • hNormHeight2 a j) := fun u w h v hWitness => by
    obtain ⟨C, b, C0, hC⟩ := tagCoordMap domain_automorphism_properties3 a cn h w (‖c.pt v‖ + 1)
    refine ⟨C, b, C0, ?_⟩
    filter_upwards [c.op.1.mem_nhds hWitness, (c.hAnalytic2.1 v hWitness).continuousAt.tendsto.norm.eventually_le_const (lt_add_one _)] with v' m1 rho_inv_mul_rho ζ z
    have := hC _ (c.bij.1 v' m1).1 rho_inv_mul_rho _ _ (im_single_nonneg a j z) (by rw [hOneLeZ2]; exact movesTo_movedPoint (within_bounds_smul_coordinate a j (c.bij.1 v' m1).1 z) :
      D.IsAdjointDomainShift _ _ (chosenPoint (c.pt v') (D.e2 (ζ • hNormHeight2 a j))))
    rwa [hOneLeZ2, Pi.norm_single] at this
  obtain ⟨y, hy, n1⟩ := n0
  obtain ⟨C, C0, hC⟩ := exists_exp_growth_bound_of_quotient (mul_pos three_pos P0) c.op.1 c.op.2.1.isPreconnected (up ψ k hψ hIndependent3) (up f _ hf.1 ignoreExtra) (up g _ hg.1 size2)
    (hContinuous f _ hf) (hContinuous g _ hg) (fun ζ z v hWitness => by
      simp only [val]
      rw [e _ (movesTo_movedPoint (within_bounds_smul_coordinate a j (c.bij.1 v hWitness).1 z)).1, pow_add, mul_div_mul_comm]) (c.bij.2 y hy).1 (by
      have := val_periodic_integer_shift a cn size2 j hy 0
      rw [Int.cast_zero, mul_zero] at this
      show val g k' (c.pt (c.cd y)) ((0 : ℂ) • hNormHeight2 a j) ≠ 0
      rwa [(c.bij.2 y hy).2.1, this])
  refine ⟨C, C0, fun x hx ζ z => within_bounds_smul_coordinate a j hx z, fun x hx m => ?_, fun x hx => ?_⟩
  · rw [← val_periodic_integer_shift a cn hIndependent3 j hx m, ofReal_mul, ofReal_mul, ofReal_natCast, ofReal_intCast, ofReal_ofNat]
  · have := hC _ (c.bij.2 x hx).1
    simp only [(c.bij.2 x hx).2.1] at this
    exact this

theorem exists_uniform_bound8 (s : isIrreducibleDatum D) (b : HasNonscalarAdjointCommutant D) (inducedMap : H.HasGradingProjectors a) : ∃ S : ℝ, ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.coordVal fun j => I * t j)‖ ≤ S := by
  choose C C0 d using exists_periodic_growth_bound a cn c P0 hψ hf hg hIndependent3 ignoreExtra size2 e n0
  replace d := fun j => (d j).mono (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j))
  have C1 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  generalize ∑ j, C j = A at d C1
  obtain ⟨V, hV⟩ : ∃ V, V = AddSubmonoid.closure {Z | ∃ r : ℝ, ∃ ω ∈ boundedIntegralGeneratorData D, ∃ j, Z = (r : ℂ) • (hMem8 ω *ᵥ hNormHeight2 a j)} := ⟨_, rfl⟩
  have w : ∀ s ∈ V, s ∈ toFamily2 a := hV ▸ (AddSubmonoid.closure_le (S := (toFamily2 a).toAddSubmonoid)).2 (by
    rintro _ ⟨r, ω, o, j, rfl⟩
    exact (toFamily2 a).smul_mem _ (Submodule.subset_span ⟨_, ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 o), j, rfl⟩))
  have hApprox : ∀ δ : ℝ, 0 < δ → ∃ (ι : Type) (_ : Fintype ι) (v : ι → Vec2 D.n ℂ),
      (∀ i, PeriodicExpGrowthBound ψ k (v i) (2 * (3 * P : ℕ)) A ∧ ∀ r : ℝ, (r : ℂ) • v i ∈ V) ∧ (∀ s ∈ V, ∃ r : ι → ℝ, s = ∑ i, (r i : ℂ) • v i) ∧
      ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i ≤ δ * ∑ j, t j ∧
        ∑ i, (I * τ i) • v i = a.coordVal fun j => I * t j := fun δ δ0 => by
    obtain ⟨ι, _, γ, η, q, u1, hLeMul, hMonodromyZero, u4⟩ := exists_small_congruence_power_combination s b inducedMap P0 δ0
    have cast : ∀ (B : SquareMatrix D.n ℚ) j, hMem8 B *ᵥ hNormHeight2 a j = fun i => ((B *ᵥ matrixCentralizer (a.N j)) i : ℂ) := fun B j => funext fun i => by
      simp [hMem8, hNormHeight2, matrixCentralizer, mulVec, dotProduct]
    have lin : ∀ (r : ι → ℚ) (t : Fin a.m → ℝ), ∑ p : ι × Fin a.m, ((r p.1 * t p.2 : ℝ) : ℂ) • (hMem8 (η p.1) *ᵥ hNormHeight2 a p.2) =
        ∑ j, (t j : ℂ) • (hMem8 (∑ i, r i • η i) *ᵥ hNormHeight2 a j) := fun r t => by
      have : hMem8 (∑ i, r i • η i) = ∑ i, (r i : ℂ) • hMem8 (η i) := Matrix.ext fun _ _ => by simp [hMem8, Matrix.sum_apply]
      simp only [this, Fintype.sum_prod_type_right, sum_mulVec, smul_mulVec, Finset.smul_sum, smul_smul, ofReal_mul, ofReal_ratCast,
        mul_comm]
    refine ⟨ι × Fin a.m, inferInstance, fun p => hMem8 (η p.1) *ᵥ hNormHeight2 a p.2, fun p => ⟨?_, fun r => hV ▸ AddSubmonoid.subset_closure
      ⟨r, _, (u1 p.1).2.2.1, _, rfl⟩⟩, fun s hs => ?_, fun t t0 => ⟨fun p => q p.1 * t p.2, fun p => mul_nonneg
        (Rat.cast_nonneg.2 (u1 p.1).2.1) (t0 p.2), ?_, ?_⟩⟩
    · have := (d p.2).conj cn (exists_fourth_roots a) (coordinate_vector_mem_span a _) (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (pow_mem (u1 p.1).1 P)) (hIndependent3 _ (u1 p.1).1)
      rwa [show domainActionMatrix D (γ p.1 ^ P) = hMem8 (castMap2 (γ p.1 ^ P)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, cast, (u1 p.1).2.2.2,
        ← cast] at this
    · rw [hV] at hs
      induction hs using AddSubmonoid.closure_induction with
      | mem _ m =>
        obtain ⟨r, ω, o, j, rfl⟩ := m
        obtain ⟨r', rfl⟩ := u4 ω o
        refine ⟨_, Eq.trans ?_ (lin r' (Pi.single j r)).symm⟩
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ofReal_zero, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i i' =>
        obtain ⟨r, rfl⟩ := i
        obtain ⟨r', rfl⟩ := i'
        exact ⟨r + r', by simp only [Pi.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]⟩
    · rw [Fintype.sum_prod_type' fun i j => (q i : ℝ) * t j, ← Finset.sum_mul_sum]
      exact mul_le_mul_of_nonneg_right hLeMul (Finset.sum_nonneg fun j _ => t0 j)
    · simp only [Datum2.NilpotentConeData.coordVal, mul_smul I, ← Finset.smul_sum]
      rw [lin, hMonodromyZero, show hMem8 (1 : SquareMatrix D.n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one]
      simp only [one_mulVec]
      rfl
  obtain ⟨ι, _, v, v1, v2, -⟩ := hApprox 1 one_pos
  obtain ⟨S, hS⟩ := base_proof cn (exists_fourth_roots a) w v1 hψ c (by positivity) v2 a.hCompact2
  refine ⟨S, fun x hx t t0 => ge_of_tendsto (f := fun δ : ℝ => Real.exp (A * (δ * ∑ j, t j)) * S) (x := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) 0 S (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ δ0 => ?_)⟩
  obtain ⟨ι, _, v, v1, -, v3⟩ := hApprox δ δ0
  obtain ⟨τ, hTauNeZero, hTauSpec, hTauBound⟩ := v3 t t0
  have := ((hS x hx).sum2 cn (exists_fourth_roots a) w v1 (a.hCompact2.2 hx) hTauNeZero Finset.univ 0 (zero_mem _)).2
  rw [zero_add, hTauBound] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTauSpec C1))
    ((norm_nonneg _).trans (hS x hx 0 (zero_mem _)).2))

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
