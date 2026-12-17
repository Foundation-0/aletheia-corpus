/- Reading edition
Establishes a common-multiplier basis lemma for graded modules, sum and difference height
bounds, cocycle and linear-combination properties of automorphic forms, and combines them
with gluing to prove bounded projective coordinate estimates.
-/

import P.PureShimura.G.GlobalAutomorphicFormGluing
import P.PureShimura.C.CramerKernelSpanAndIntegralBounds
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
open W.CramerKernelSpan (hSizeBound18)

theorem exists_basis_common_multiplier {O 𝓕 V : Type} [CommRing O] [IsDomain O] [Algebra ℂ O] [CommRing 𝓕] [Algebra ℂ 𝓕] [AddCommGroup V] [Module ℂ V]
    {E : ℕ → Submodule ℂ O} (o : 1 ∈ E 0) (mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)) (ρ : O →ₐ[ℂ] 𝓕) (Φ : V →ₗ[ℂ] 𝓕)
    {k Q : ℕ} [Module.Finite ℂ (E k)] (growthBound_scale : ∀ j ≤ 3 * Q + k, ∀ g ∈ E j, ρ g = 0 → g = 0) {S : Set V}
    (shiftedCoordEval : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ E k, ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0)
    (unitaryLieAlgebra : ∀ u ∈ E k, ∃ x ∈ Submodule.span ℂ S, Φ x = ρ u) : ∃ b : Module.Basis (Fin (Module.finrank ℂ (E k))) ℂ (E k),
      ∃ w ≤ Module.finrank ℂ (E k) * Q, ∃ v ∈ E w, v ≠ 0 ∧ ∀ i, ∃ x ∈ S, ρ v * (ρ (b i) - Φ x) = 0 := by
  let G := fun x (u : E k) => ∃ w ≤ Q, ∃ v ∈ E w, v ≠ 0 ∧ ρ v * (ρ u - Φ x) = 0
  have a : ∀ x ∈ Submodule.span ℂ S, ∃ u ∈ Submodule.span ℂ {u | ∃ x ∈ S, G x u}, G x u := fun x h => by
    induction h using Submodule.span_induction with
    | mem x m =>
      obtain ⟨u, p, q⟩ := shiftedCoordEval x (Submodule.subset_span m)
      exact ⟨⟨u, p⟩, Submodule.subset_span ⟨x, m, q⟩, q⟩
    | zero => exact ⟨0, zero_mem _, 0, Q.zero_le, 1, o, one_ne_zero, by simp⟩
    | smul c x _ p =>
      obtain ⟨u, p, w, l, v, m, n, e⟩ := p
      exact ⟨c • u, Submodule.smul_mem _ _ p, w, l, v, m, n, by
        rw [SetLike.val_smul, map_smul, map_smul, ← smul_sub, mul_smul_comm, e, smul_zero]⟩
    | add x y s t p q =>
      obtain ⟨⟨u, p, w, l, v, m, n, e⟩, u', p', w', l', v', m', n', e'⟩ := p, q
      obtain ⟨u₃, p₃, w₃, l₃, v₃, m₃, n₃, e₃⟩ := shiftedCoordEval _ (add_mem s t)
      obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 (growthBound_scale _ (by omega) _ (mul (mul (mul m m') m₃) (sub_mem p₃ (u + u').2)) (by
        simp only [map_mul, map_sub, map_add, AddMemClass.coe_add] at e₃ ⊢
        linear_combination ρ v * ρ v' * e₃ - ρ v' * ρ v₃ * e - ρ v * ρ v₃ * e'))).resolve_left (mul_ne_zero (mul_ne_zero n n') n₃))
      exact ⟨u + u', add_mem p p', w₃, l₃, v₃, m₃, n₃, e₃⟩
  have t : ⊤ ≤ Submodule.span ℂ {u | ∃ x ∈ S, G x u} := fun u _ => by
    obtain ⟨x, m, e⟩ := unitaryLieAlgebra u u.2
    obtain ⟨u', p, w, l, v, q, n, e'⟩ := a x m
    rwa [← show u' = u from Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (growthBound_scale _ (by omega) _ (mul q (sub_mem u'.2 u.2)) (by
      rwa [map_mul, map_sub, ← e]))).resolve_left n))]
  let b := (Module.Basis.ofSpan t).reindex ((Module.Basis.ofSpan t).indexEquiv (Module.finBasis ℂ (E k)))
  choose x x1 w l v m n e using fun i => Module.Basis.ofSpan_subset t ⟨_, (Module.Basis.reindex_apply _ _ i).symm.trans (rfl : _ = b i)⟩
  refine ⟨b, ∑ i, w i, (Finset.sum_le_card_nsmul _ _ Q fun i _ => l i).trans_eq (by simp), ∏ i, v i, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => ⟨x i, x1 i, ?_⟩⟩
  · exact Finset.cons_induction (motive := fun s => ∏ i ∈ s, v i ∈ E (∑ i ∈ s, w i)) o
      (fun i s _ h => by rw [Finset.prod_cons, Finset.sum_cons]; exact mul (m i) h) _
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc, e, mul_zero]
theorem isBoundedAlgebraic_sum2 {ι : Type} [Fintype ι] {B : ℝ} {f : ι → ℂ} (h : ∀ i, IsBoundedAlgebraic B (f i)) : IsBoundedAlgebraic (Fintype.card ι + B) (∑ i, f i) := by
  simpa using PureShimura2.W.CramerKernelSpan.ratio_scalar_descends Finset.univ 1 f (fun i _ => h i) (B' := Fintype.card ι) (by
    simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
theorem isBoundedAlgebraic_sub {B : ℝ} {x y : ℂ} (a : IsBoundedAlgebraic B x) (b : IsBoundedAlgebraic B y) : IsBoundedAlgebraic (2 + B) (x - y) := by
  simpa [sub_eq_add_neg] using isBoundedAlgebraic_sum2 (f := ![x, -y]) fun i => by
    fin_cases i; exacts [a, by simpa using PureShimura2.W.CramerKernelSpan.signOf b 1]
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {γ : IntGL D.n} {l : SquareMatrix D.n ℚ} {k : ℕ} {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ}
theorem localGrowth_comp_arithmeticAction (c : FunctionalTranscendence.ThetaCoordinateChange D) (h : γ ∈ D.level2 3) (m : AsympMonotone D (queryKey γ * l * queryKey γ⁻¹) f) : AsympMonotone D l fun y => f (act2 γ y) := by
  obtain ⟨a, C, j, b⟩ := m
  obtain ⟨K, K0, q⟩ := (LinearMap.toContinuousLinearMap (γ.1.map (Int.cast : ℤ → ℝ)).mulVecLin).bound
  refine ⟨(holomorphic_iff_chart c).2 ((((holomorphic_iff_chart c).1 a).comp (c.holomorphic γ (isAut_unipotent_real h)).differentiableOn fun v x =>
    (c.bij.2 _ (arithmeticAction_mem_of_terms (isAut_unipotent_real h) (c.bij.1 v x).1)).1).congr fun v x =>
      congrArg f (c.bij.2 _ (arithmeticAction_mem_of_terms (isAut_unipotent_real h) (c.bij.1 v x).1)).2.1.symm), |C| * (1 + K) ^ j, j, fun y x => (b _ (arithmeticAction_mem_conj_locus h x)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, show ‖act2 γ y‖ ≤ K * ‖y‖ from q y]) j) (by positivity) (abs_nonneg C)
theorem dotProduct_mem_coefficientSpace {m : ℕ} {φ : Vec2 D.n ℝ → Fin m → ℂ} (h : ∀ j, coefficientSpace D Γ l k (φ · j)) (x : Fin m → ℂ) : coefficientSpace D Γ l k fun y => x ⬝ᵥ φ y :=
  ⟨Finset.sum_fn Finset.univ (fun j => x j • fun y => φ y j) ▸ Finset.sum_induction _ (AsympMonotone D l) (fun _ _ => asympMonotone_add) asympMonotone_zero
    fun j _ => asympMonotone_smul (h j).1 _, fun γ g e y a => by
      beta_reduce
      rw [show φ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k • φ y from funext fun j => (h j).2 γ g e y a, dotProduct_smul]; rfl⟩
theorem automorphyFactor_mul2 (cn : ProjectiveThetaImageInvariance) (δ : IntGL D.n) (h : γ ∈ D.level2 3) (m : y ∈ D.X) :
    D.idx5 (domainActionMatrix D (δ * γ)) y = D.idx5 (domainActionMatrix D δ) (act2 γ y) * D.idx5 (domainActionMatrix D γ) y := by rw [action_mul6, (finite_coord_valuations_below_one cn (isAut_unipotent_real h) m).2.1]

theorem bounded_projective_inverse_polynomials (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (hbMem : AdaptedValuationEstimates) (hDim10 : coordinateDependenceTransfer) (growthBound_scale : boundedPointVanishingCriterion) (shiftedCoordEval : ModularApproximation) : boundedProjectiveInversePolynomials := fun η hEtaPos D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := hbMem D₀ y₀ t₀ C n, hDim10 D₀ C.chartData2.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := growthBound_scale D₀ y₀ t₀ C n, shiftedCoordEval η hEtaPos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : encodedChartWitness fun W => (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ := by pb
  obtain ⟨a₂, p2⟩ : encodedChartWitness fun W => 2 * (2 * W) ^ c₀ * W := by pb
  obtain ⟨a₃, hPolyBound⟩ : encodedChartWitness fun W => W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) := by pb
  beta_reduce at p1 p2 hPolyBound
  refine ⟨a₁ + c₁ + a₃ + 1, (), trivial, fun D ι X t s hn b E Γ Y B k β F L hB hSize hF => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have hTwoLeS : 2 ≤ S := by omega
  have q0 : ∀ c ≤ a₁ + c₁ + a₃ + 1, S ^ c ≤ B := fun c v => (Nat.pow_le_pow_right (by omega) v).trans hB
  have hSLeB : S ≤ B := by simpa using q0 1 (by omega)
  have hA1Bound := (p1 S hTwoLeS).trans (Nat.pow_le_pow_right (by omega) (show a₁ ≤ a₁ + c₁ + a₃ + 1 by omega))
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  haveI := hermitianDomain2 (exists_torsion_mul_eval_ne_zero overflow_le_bucket_capacity D)
  obtain ⟨𝓛, l1, o⟩ := h0 D ι X t s hn b E Γ Y B L
  generalize hT : B ^ (a₁ + c₁ + a₃ + 1) = T at hF
  have T1 : B ^ c₁ ≤ T := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hBLeT : B ≤ T := hT ▸ Nat.le_self_pow (by omega) B
  choose m φ m1 rho_inv_mul_rho using fun i l => show ∃ (m : ℕ) (φ : Vec2 D.n ℝ → Fin m → ℂ), m ≤ β ∧ (HasCompatibleGaloisLift D B (t i) l → _) from
    (em (HasCompatibleGaloisLift D B (t i) l)).elim (fun h => (hF.2 i l h).imp fun _ a => a.imp fun _ a => ⟨a.1, fun _ => a.2⟩)
      fun h => ⟨0, 0, by simpa using hSize, fun a => (h a).elim⟩
  let R := fun l => Classical.epsilon fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, queryKey γ * l * queryKey γ⁻¹ = l'
  have hConjMul : ∀ (γ δ : IntGL D.n) l, queryKey γ * (queryKey δ * l * queryKey δ⁻¹) * queryKey γ⁻¹ = queryKey (γ * δ) * l * queryKey (γ * δ)⁻¹ := fun γ δ l => by
    simp only [_root_.mul_inv_rev, intMatrixToRat_mul, mul_assoc]
  have hRConjInv : ∀ l, ∀ δ ∈ Γ, R (queryKey δ * l * queryKey δ⁻¹) = R l := fun l δ d => congrArg Classical.epsilon (_root_.funext fun l' => propext (and_congr_right'
    ⟨fun ⟨γ, g, e⟩ => ⟨_, mul_mem g d, hConjMul γ δ l ▸ e⟩, fun ⟨γ, g, e⟩ => ⟨_, mul_mem g (inv_mem d), by rwa [hConjMul, inv_mul_cancel_right]⟩⟩))
  choose! hVolumeBound g g1 g2 using fun i l (h : HasCompatibleGaloisLift D B (t i) l) => show R l ∈ 𝓛 ∧ ∃ γ ∈ Γ, queryKey γ * l * queryKey γ⁻¹ = R l from
    Classical.epsilon_spec (p := fun l' => l' ∈ 𝓛 ∧ ∃ γ ∈ Γ, queryKey γ * l * queryKey γ⁻¹ = l') ((o i l h).2.1.elim fun γ a => ⟨_, a.2, γ, a.1, rfl⟩)
  have hLiftR : ∀ i l, HasCompatibleGaloisLift D B (t i) l → HasCompatibleGaloisLift D B (t i) (R l) := fun i l h => g2 i l h ▸ (o i l h).2.2 _ (g1 i l h)
  have hActionMaps : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), act2 (g i l) y ∈ IsTrivialOn D (realSquareMatrix (R l)) := fun i l h y x =>
    g2 i l h ▸ arithmeticAction_mem_conj_locus (L.1 (g1 i l h)) x
  let κ := Σ p : Fin 2 × 𝓛, Fin (m p.1 p.2)
  let J := fun i l y => D.idx5 (domainActionMatrix D (g i l)⁻¹) (act2 (g i l) y) ^ k
  have hJMulPow : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ D.X, J i l y * D.idx5 (domainActionMatrix D (g i l)) y ^ k = 1 := fun i l h y x => by
    rw [← mul_pow, ← automorphyFactor_mul2 cn _ (L.1 (g1 i l h)) x, inv_mul_cancel, show domainActionMatrix D 1 = 1 from cast_integral_matrix_one, matrixPointMap_one cn x, one_pow]
  let a := fun i l y (q : κ) => if q.1.1 = i ∧ q.1.2 = R l then φ _ _ (act2 (g i l) y) q.2 * J i l y else 0
  have hDotEq : ∀ (x : κ → ℂ) i l h y (p : 𝓛), p = R l → a i l y ⬝ᵥ x = (fun j => x ⟨(i, p), j⟩) ⬝ᵥ φ i p (act2 (g i l) y) * J i l y :=
    fun x i l (h : HasCompatibleGaloisLift D B (t i) l) y p e => by
      rw [dotProduct, Fintype.sum_sigma, Finset.sum_eq_single (i, p) (fun q _ n => Finset.sum_eq_zero fun j _ => by
        simp only [a]; rw [if_neg fun z => n (Prod.ext z.1 (Subtype.ext (z.2.trans e.symm))), zero_mul]) (by simp), dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [a]; rw [if_pos ⟨trivial, e⟩]; ring
  have hEigenExists : ∀ i l y, HasCompatibleGaloisLift D B (t i) l → reindexRat l y = y → SubFamily D T y → ∃ σ : ℂ, σ ≠ 0 ∧ IsBoundedAlgebraic (β + β) (σ * F i l y) ∧
      ∀ q, IsBoundedAlgebraic (β + β) (σ * a i l y q) := fun i l y h e x => by
    obtain ⟨n, ⟨-, σ, s0, s1⟩, -⟩ := (rho_inv_mul_rho i _ (hLiftR i l h)).2 _ (hActionMaps i l h y ⟨x.1.1, e⟩).2 (congruence_preserves_subfamily (L.1 (g1 i l h)) x)
    obtain ⟨-, τ, t0, t1⟩ := ((rho_inv_mul_rho i l h).2 y e x).2.2 _ (g1 i l h)
    have j := hJMulPow i l h y x.1.1
    rw [g2 i l h] at t1
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero s0 t0) n) (right_ne_zero_of_mul_eq_one j), ?_, ?_⟩
    · convert PureShimura2.W.CramerKernelSpan.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert PureShimura2.W.CramerKernelSpan.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (act2 (g i' l) y) * φ i' (R l) (act2 (g i' l) y) q * j
    · rw [mul_zero]; exact PureShimura2.W.CramerKernelSpan.topPath
  choose σ s0 s1 using fun p : {p : (Fin 2 → SquareMatrix D.n ℚ) × Vec2 D.n ℝ // (∀ i, HasCompatibleGaloisLift D B (t i) (p.1 i)) ∧ nearTwistedFixedPoint D (reindexRat ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, IsBoundedAlgebraic (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => hEigenExists i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((rho_inv_mul_rho i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert isBoundedAlgebraic_sub (PureShimura2.W.CramerKernelSpan.mul (PureShimura2.W.CramerKernelSpan.mul (s2 0 q) (s1 1)) (t1 0)) (PureShimura2.W.CramerKernelSpan.mul (PureShimura2.W.CramerKernelSpan.mul (s2 1 q) (s1 0)) (t1 1)) using 1
      · ring
      · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hz := hSizeBound18 _ κ _ _ (Fintype.card κ) (by positivity) s1 ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  obtain ⟨_, d⟩ := weightSpace_finite_and_finrank_le L.1 fun j f => h2 D ι X Γ Y k j f s hn b L
  have key := fun shiftedCoordEval => exists_basis_common_multiplier (E := automorphicSpace D Γ) (fun _ _ _ _ _ => by simp) mul_mem_weightSpace (evalAtPoints D t B)
    (of fun p : RationalPeriodMap D t B => a p.1.1 p.1.2.1 p.1.2.2).mulVecLin (k := k) (Q := S ^ c₁) (fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := exists_mk_of_mem_weightSpace L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L ((Nat.pow_le_pow_left (by omega) _).trans
        ((Nat.le_add_right _ _).trans (hA1Bound.trans hB))) a (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2))
    shiftedCoordEval fun u hu => by
      obtain ⟨u, u1, rfl⟩ := exists_mk_of_mem_weightSpace L.1 hu
      choose! x hx using fun (p : Fin 2 × 𝓛) h => (rho_inv_mul_rho p.1 p.2 h).1.2 u ⟨asympMonotone_of_one u1.1 _, fun γ g _ y m => modular_transform_eq u1 g m.1⟩
      have e : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), a i l y ⬝ᵥ (fun q => x q.1 q.2) = u y := fun i l h y m => by
        rw [hDotEq _ i l h y ⟨_, hVolumeBound i l h⟩ rfl, ← hx (i, ⟨_, hVolumeBound i l h⟩) (hLiftR i l h) _ (hActionMaps i l h y m), modular_transform_eq u1 (g1 i l h) m.1]
        linear_combination u y * hJMulPow i l h y m.1
      exact ⟨_, hz _ fun p => by rw [smul_dotProduct, sub_dotProduct, e _ _ (p.2.1 0) _ ⟨p.2.2.1.1.1, p.2.2.2.1 0⟩,
        e _ _ (p.2.1 1) _ ⟨p.2.2.1.1.1, p.2.2.2.1 1⟩, sub_self, smul_zero], funext fun p => e _ _ p.2.1 _ p.2.2⟩
  refine (key fun x hx => ?_).elim fun bs ⟨w, hWidthBound, v, v1, v2, v3⟩ => ?_
  swap
  · obtain ⟨z, hTraceBounds, hTopGram, hzSpec⟩ := exists_spanning_forms_of_basis L.1 bs
    obtain ⟨v, hvSpec, rfl⟩ := exists_mk_of_mem_weightSpace L.1 v1
    refine ⟨_, z, w, v, hTopGram, hTraceBounds, hWidthBound.trans ((Nat.mul_le_mul_right _ (d.trans (Nat.mul_le_mul (by gcongr <;> omega)
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (dimension_le.trans hn)))))).trans
        ((Nat.le_add_left _ _).trans hA1Bound)), ⟨hvSpec, by_contra fun z => v2 (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩))⟩,
      fun l y h e x v0 => ?_⟩
    obtain ⟨τ, t0, t1, t2⟩ := hEigenExists 0 l y h e (mono27 x hBLeT)
    obtain ⟨W, hW⟩ : ∃ W, W = B + ⌊β⌋₊ + 2 := ⟨_, rfl⟩
    have hBetaLeW : β ≤ W := by rw [hW]; push_cast; linarith [Nat.lt_floor_add_one β, B.cast_nonneg (α := ℝ)]
    have hCardLe : Fintype.card κ ≤ W ^ a₂ := le_trans (by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ W fun p _ => by rw [Fintype.card_fin]; exact mod_cast (m1 _ _).trans hBetaLeW).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      gcongr
      exact l1.trans (Nat.pow_le_pow_left (by omega) _)) (p2 W (by omega))
    have hTotalLe2 : Fintype.card κ + (Fintype.card κ * (2 + 5 * β + Fintype.card κ) + (β + β)) ≤ (B + β + 2) ^ (a₁ + c₁ + a₃ + 1) := by
      have hCardLeReal : (Fintype.card κ : ℝ) ≤ W ^ a₂ := by exact mod_cast hCardLe
      have hPolyLe : ((W : ℝ) ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W)) ≤ W ^ (a₁ + c₁ + a₃ + 1) := by
        exact mod_cast (hPolyBound W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (hPolyLe.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le hSize]
    refine ⟨fun z => ((rho_inv_mul_rho 0 l h).2 y e (mono27 x hBLeT)).1 (congrFun z none), τ, t0, fun o => PureShimura2.W.CramerKernelSpan.mono ?_ hTotalLe2⟩
    rcases o with _ | i
    · exact PureShimura2.W.CramerKernelSpan.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, hLeMul3⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun hLeMul3 ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert isBoundedAlgebraic_sum2 fun q => PureShimura2.W.CramerKernelSpan.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(hzSpec i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 hEigenExists h0 h2 h3 p1 p2 hPolyBound hA1Bound hF hbMem hDim10 growthBound_scale shiftedCoordEval overflow_le_bucket_capacity height_bound_of_offdiag l1 d hT hBLeT m1 hB
  refine (h1 D ι X t s hn b E Γ Y B L k (fun i l y => a i l y ⬝ᵥ x) (hS ▸ q0 _ (by omega))
    (projTorusParam_antitone ⟨fun i l h y m => ⟨?_, fun δ d => ?_⟩, fun l y u v => ?_⟩ T1)).elim
    fun u ⟨w, v, u1, hWidthBound, ⟨v1, y, hy, y2⟩, hLeMul3⟩ => ⟨mk u1, mk_mem_automorphicSpace u1, w, hS ▸ hWidthBound, mk v1, mk_mem_automorphicSpace v1, fun z => y2 (congrArg (eval_comp_aeval ⟨y, hy⟩) z), funext fun p =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => sub_eq_zero.2 (hLeMul3 _ _ p.2.1 _ p.2.2 n))⟩
  · beta_reduce
    rw [funext fun y => hDotEq x i l h y ⟨_, hVolumeBound i l h⟩ rfl]
    obtain ⟨hFirstCond, C, j, hSum8⟩ := (relMatrix D).pow_mem (matrixPointMap_mem_polyGrowth cn (domainActionMatrix D (g i l)⁻¹)) k
    exact localGrowth_comp_arithmeticAction c (L.1 (g1 i l h)) ((congrArg (SubdataAndModularForms.AsympMonotone D · _) (g2 i l h)).mpr (asympMonotone_mul (dotProduct_mem_coefficientSpace (rho_inv_mul_rho i _ (hLiftR i l h)).1.1 _).1
      ⟨hFirstCond, C, j, fun y m => hSum8 y m.1⟩))
  · have h' := (o i l h).2.2 δ d
    have e := (dotProduct_mem_coefficientSpace (rho_inv_mul_rho i _ (hLiftR i l h)).1.1 fun j => x ⟨(i, ⟨_, hVolumeBound i l h⟩), j⟩).2 _ (mul_mem (mul_mem (g1 i _ h') d)
      (inv_mem (g1 i l h))) (by
        have := hConjMul (g i (queryKey δ * l * queryKey δ⁻¹) * δ * (g i l)⁻¹) (g i l) l
        rw [inv_mul_cancel_right, ← hConjMul _ δ, g2 i _ h', g2 i l h, hRConjInv l δ d] at this
        generalize g i _ * δ * (g i l)⁻¹ = ε at this ⊢
        rw [← congrArg (· * queryKey ε) this, mul_assoc _ (queryKey ε⁻¹), (mul_inv_cast2 ε).2, mul_one]) _ (hActionMaps i l h y m)
    have hFirstCond := automorphyFactor_mul2 cn (g i (queryKey δ * l * queryKey δ⁻¹) * δ * (g i l)⁻¹) (L.1 (g1 i l h)) m.1
    rw [inv_mul_cancel_right, automorphyFactor_mul2 cn _ (L.1 d) m.1] at hFirstCond
    have hSum8 := congrArg (· ^ k) hFirstCond
    simp only [mul_pow, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel_right] at hSum8 e
    beta_reduce
    rw [hDotEq x i l h y ⟨_, hVolumeBound i l h⟩ rfl, hDotEq x i _ h' _ ⟨_, hVolumeBound i l h⟩ (hRConjInv l δ d).symm, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, e]
    have hRelL := hJMulPow i l h y m.1
    have hRelR := hJMulPow i _ h' _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (L.1 d)) m.1)
    generalize J i l y = A, J i _ (act2 δ y) = A', _ ⬝ᵥ φ i _ (act2 (g i l) y) = G at hRelL hRelR ⊢
    linear_combination G * (D.idx5 (domainActionMatrix D δ) y ^ k * A * hRelR - A * A' * hSum8 -
      D.idx5 (domainActionMatrix D (g i (queryKey δ * l * queryKey δ⁻¹) * δ * (g i l)⁻¹)) (act2 (g i l) y) ^ k * A' * hRelL)
  · have := (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ _))).2 (fun _ h => h.1 ⟨(l, y), u, v⟩) hx
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, smul_dotProduct, sub_dotProduct] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (s0 _))
end PureShimura2.ModularFunctionBounds.GradedRelations
