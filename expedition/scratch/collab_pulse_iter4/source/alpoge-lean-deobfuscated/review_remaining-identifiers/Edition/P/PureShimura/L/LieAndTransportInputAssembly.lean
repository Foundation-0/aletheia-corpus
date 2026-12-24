/- Reading edition
Assembles arithmetic group facts, paired flag transfer, theta invariance, automorphic
closure and canonical height inputs into intermediate transport statements used later for
stabilizer arguments.
-/

import P.PureShimura.E.EquivariantEmbeddingPullbackOfForms
import P.PureShimura.R.RingHomMapsOfWeightSpaces
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.TransportAssembly
open Matrix

theorem eigenvalue_rigidity (ad : PadicLevelBounds.arithmeticGroupFacts) : CongruenceCommutesCommutant := fun D _ β m ω c =>
  ((PadicLevelBounds.CellAssignment.mem_G_iff.1 ((((ad D).2.1 3 _ (by norm_num)).2 dvd_rfl).1 ⟨β, m, rfl⟩).1.1).2 ω c).symm

theorem move (tr : SubdataAndModularForms.HasPairedFlagTransfer) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hProjInvariant : EntrywiseAnalyticAt.automorphicFormsClosure) (lv : F.CanonicalHeights2) : RebaseAutomorphyFactor := by
  intro D y₁ m
  have e := rebase_domain D y₁ m
  obtain ⟨-, -, -, h, j, -, hFirstCond, hSum, hLastCond⟩ := tr (rebase D y₁ m) D (1 : SquareMatrix D.n ℝ) ⟨rank_one.trans (Fintype.card_fin _), rfl,
    fun x : Vec2 D.n ℝ => show (1 : SquareMatrix D.n ℝ) * PureShimura2.ad D.L ℝ x = PureShimura2.ad D.L ℝ ((1 : SquareMatrix D.n ℝ) *ᵥ x) * (1 : SquareMatrix D.n ℝ) by simp, (congrArg (· ∈ D.X) (one_mulVec y₁)).mpr m⟩
  obtain ⟨𝓜, M⟩ := (hProjInvariant (rebase D y₁ m)).1
  have z (y) (p : y ∈ D.X) : j y ≠ 0 := fun z => by
    obtain ⟨C, c, g, -⟩ := (cn (rebase D y₁ m)).2.2.2.2
    exact (g y (e.ge p)).1.ne (by rw [← (hSum y (e.ge p)).1, z]; simp)
  refine ⟨fun y => (j y)⁻¹, fun y p => inv_ne_zero (z y p), fun Γ l k f a => ⟨(M _).1 (mul_mem (pow_mem ((M _).2 hFirstCond) k) ((M f).2
    ⟨(show (fun x => f ((1 : SquareMatrix D.n ℝ) *ᵥ x)) = f from funext fun x => congrArg f (one_mulVec x)) ▸ (h f).1 a.1.1, e.symm ▸ a.1.2⟩)),
    fun (γ : IntGL D.n) g (y : Vec2 D.n ℝ) p => ?_⟩⟩
  have r := (cn D).2.2.1 γ (((lv D 3).1 γ).1 (l g)).1
  have hComplexify (h : SquareMatrix D.n ℝ) (r : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D h) (G : SquareMatrix D.n ℂ) (s : h.map Complex.ofReal = G) :
      D.idx5 G y * j y = j (h *ᵥ y) * (rebase D y₁ m).idx5 G y := by
    subst s
    exact (congrArg (fun x => SubdataAndModularForms.realScaledPeriod D h x * j y) (one_mulVec y)).symm.trans
      ((hLastCond h h (show h * (1 : SquareMatrix D.n ℝ) = (1 : SquareMatrix D.n ℝ) * h by simp)).2.2 r y p)
  have q := (inv_mul_eq_iff_eq_mul₀ (z _ (r.2 y (e.le p)))).2 (((eq_mul_inv_iff_mul_eq₀ (z y (e.le p))).2
    (hComplexify _ r (γ.1.map (Int.cast : ℤ → ℂ)) (Matrix.ext fun _ _ => Complex.ofReal_intCast _))).trans (mul_assoc _ _ _))
  exact (congrArg ((j (act2 γ y))⁻¹ ^ k * ·) (a.2 γ g y (e.le p))).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f y)
    ((mul_pow _ _ k).symm.trans ((congrArg (· ^ k) q).trans (mul_pow _ _ k)))).trans (mul_assoc _ _ _)))

theorem residue_eq_zero_iff10 (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (ad : PadicLevelBounds.arithmeticGroupFacts) (tr : SubdataAndModularForms.HasPairedFlagTransfer) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hProjInvariant : EntrywiseAnalyticAt.automorphicFormsClosure) (lv : F.CanonicalHeights2) : ModularFormPullback :=
  modular_pullback_of_inputs hc co (move tr cn hProjInvariant lv) (embedding_factor_exponent hc co (eigenvalue_rigidity ad))
end PureShimura2.GeometricPointStabilizers.TransportAssembly
