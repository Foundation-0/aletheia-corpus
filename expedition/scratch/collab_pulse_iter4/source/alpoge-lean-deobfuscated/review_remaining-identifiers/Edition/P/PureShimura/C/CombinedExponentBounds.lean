/- Reading edition
Chooses exponents a1, a2, a3 bounded quadratically in the inputs so that several
polynomial expressions in W ≥ 2 are dominated, then derives bounded inverse polynomials.
-/

import P.PureShimura.B.BoundedAlgebraicSumsAndInversePolynomials
import P.SpecialPoints.C.CommutedLinearApproachInstances
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.G.GaloisLiftOrbitCounting
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations.H
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
open FurtherProperties.P (hSizeBound18)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {γ : IntGL D.n} {l : SquareMatrix D.n ℚ} {k : ℕ} {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ}
theorem exists_combined_exponents (c₀ c₁ c₂ c₃ n m : ℕ) (h : c₀ + c₁ + c₂ + c₃ + n = m) : ∃ a₁ a₂ a₃, a₁ + c₁ + a₃ + 1 ≤ (m + 9) * (m + 9) ∧
    (∀ W, 2 ≤ W → (W + 3 * W ^ c₁) ^ c₃ + W ^ c₂ * W * W ^ n * W ^ c₁ ≤ W ^ a₁) ∧ (∀ W, 2 ≤ W → 2 * (2 * W) ^ c₀ * W ≤ W ^ a₂) ∧
    ∀ W, 2 ≤ W → W ^ a₂ + (W ^ a₂ * (2 + 5 * W + W ^ a₂) + 2 * W) ≤ W ^ a₃ := by
  have ad : ∀ {W x y i j : ℕ}, 2 ≤ W → x ≤ W ^ i → y ≤ W ^ j → x + y ≤ W ^ (i + j + 1) := fun {W x y i j} w a b => by
    have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
    have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
    have := Nat.mul_le_mul_left (W ^ (i + j)) w
    rw [pow_succ]; omega
  have mu : ∀ {W x y i j : ℕ}, x ≤ W ^ i → y ≤ W ^ j → x * y ≤ W ^ (i + j) := fun a b => (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
  have hPowLePow : ∀ {W x i c : ℕ}, x ≤ W ^ i → x ^ c ≤ W ^ (i * c) := fun a => (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
  have co : ∀ {W c : ℕ}, 2 ≤ W → c ≤ W ^ c := fun w => (Nat.lt_pow_self w).le
  have o : ∀ W : ℕ, W ≤ W ^ 1 := fun W => (pow_one W).ge
  refine ⟨_, _, _, ?_, fun W w => ad w (hPowLePow (ad w (o W) (mu (co w) le_rfl))) (mu (mu (mu le_rfl (o W)) le_rfl) le_rfl),
    fun W w => mu (mu (co w) (hPowLePow (mu (co w) (o W)))) (o W),
    fun W w => ad w le_rfl (ad w (mu le_rfl (ad w (ad w (co w) (mu (co w) (o W))) le_rfl)) (mu (co w) (o W)))⟩
  nlinarith [Nat.mul_le_mul (show c₁ ≤ m by omega) (show c₃ ≤ m by omega)]
theorem bounded_inverse_polynomials_holds (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (hbMem : GaloisLiftOrbitCount) (hDim10 : InvariantFormDimensionBound) (growthBound_scale : GaloisPointVanishingCriterion) (shiftedCoordEval : vanishingCutoffAgreementExplicit) : PureShimura2.FurtherProperties.gradedFamilySpanningCoords := fun η hEtaPos D₀ y₀ t₀ C n => by
  classical
  obtain ⟨⟨c₀, _, -, h0⟩, c₂, h2⟩ := hbMem D₀ y₀ t₀ C n, hDim10 D₀ C.chartData2.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, c₁, _, -, h1⟩ := growthBound_scale D₀ y₀ t₀ C n, shiftedCoordEval η hEtaPos D₀ y₀ t₀ C n
  obtain ⟨a₁, a₂, a₃, p0, p1, p2, hCoeffEq⟩ := exists_combined_exponents c₀ c₁ c₂ c₃ n _ rfl
  have b₀ : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.transport2 D₀ y₀ t₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (PureShimuraBounds2.WeightedTensor.Lower η)))
    (PureShimuraBounds2.WeightedTensor.Condition ((c₀ + c₁ + c₂ + c₃ + n + 9) * (c₀ + c₁ + c₂ + c₃ + n + 9))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 80) := inferInstance
  refine .intro (a₁ + c₁ + a₃ + 1) (b := ⟨fun R s => Nat.le_trans p0 (b₀.le R s)⟩)
    ⟨(), trivial, fun D ι X t s hn b E Γ Y B k β F L hB hBoundE hF => ?_⟩
  clear p0 b₀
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
      fun h => ⟨0, 0, by simpa using hBoundE, fun a => (h a).elim⟩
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
    · convert FurtherProperties.P.mul (s1 none) (t1 1) using 1
      simp only [Option.elim, Matrix.cons_val]; ring
    rintro ⟨⟨i', l', v⟩, q⟩
    simp only [a]
    split_ifs with z
    · obtain ⟨rfl, rfl⟩ := z
      convert FurtherProperties.P.mul (s1 (some q)) (t1 0) using 1
      simp only [Option.elim, Matrix.cons_val]
      linear_combination σ * τ * F i' (R l) (act2 (g i' l) y) * φ i' (R l) (act2 (g i' l) y) q * j
    · rw [mul_zero]; exact FurtherProperties.P.topPath
  choose σ s0 s1 using fun p : {p : (Fin 2 → SquareMatrix D.n ℚ) × Vec2 D.n ℝ // (∀ i, HasCompatibleGaloisLift D B (t i) (p.1 i)) ∧ nearTwistedFixedPoint D (reindexRat ι y₀) t η T p.1 p.2} =>
    show ∃ σ : ℂ, σ ≠ 0 ∧ ∀ q, IsBoundedAlgebraic (2 + 5 * β) ((σ • (a 0 (p.1.1 0) p.1.2 - a 1 (p.1.1 1) p.1.2)) q) by
      obtain ⟨⟨l, x⟩, u, v⟩ := p
      choose σ s0 s1 s2 using fun i => hEigenExists i (l i) x (u i) (v.2.1 i) v.1
      obtain ⟨-, τ, t0, t1⟩ := hF.1 l x u v
      have n := fun i => mul_ne_zero (s0 i) ((rho_inv_mul_rho i _ (u i)).2 x (v.2.1 i) v.1).1
      refine ⟨_, mul_ne_zero (mul_ne_zero (n 0) (n 1)) t0, fun q => ?_⟩
      convert isBoundedAlgebraic_sub (FurtherProperties.P.mul (FurtherProperties.P.mul (s2 0 q) (s1 1)) (t1 0)) (FurtherProperties.P.mul (FurtherProperties.P.mul (s2 1 q) (s1 0)) (t1 1)) using 1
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
        exact mod_cast (hCoeffEq W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
      refine le_trans (by rw [← two_mul]; gcongr) (hPolyLe.trans (pow_le_pow_left₀ W.cast_nonneg ?_ _))
      rw [hW]; push_cast; linarith [Nat.floor_le hBoundE]
    refine ⟨fun z => ((rho_inv_mul_rho 0 l h).2 y e (mono27 x hBLeT)).1 (congrFun z none), τ, t0, fun o => FurtherProperties.P.mono ?_ hTotalLe2⟩
    rcases o with _ | i
    · exact FurtherProperties.P.mono t1 (by rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨u, u1, hLeMul3⟩ := v3 i
    have := sub_eq_zero.1 ((mul_eq_zero.1 (congrFun hLeMul3 ⟨(0, l, y), h, x.1.1, e⟩)).resolve_left v0)
    convert isBoundedAlgebraic_sum2 fun q => FurtherProperties.P.mul (u1.2 q) (t2 q) using 1
    change τ * z y i = _
    rw [(hzSpec i ⟨y, x.1.1⟩).trans this]
    exact (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun q _ => by simp only [of_apply]; ring)
  clear key hz s1 hEigenExists h0 h2 h3 p1 p2 hCoeffEq hA1Bound hF hbMem hDim10 growthBound_scale shiftedCoordEval overflow_le_bucket_capacity height_bound_of_offdiag l1 d hT hBLeT m1 hB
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
end PureShimura2.ModularFunctionBounds.GradedRelations.H
