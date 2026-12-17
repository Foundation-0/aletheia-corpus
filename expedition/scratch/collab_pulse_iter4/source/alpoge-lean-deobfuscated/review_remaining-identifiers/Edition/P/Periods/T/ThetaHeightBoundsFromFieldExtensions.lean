/- Reading edition
P.M11919 · How does a height bound for theta constants control period lattices?

Fix b. For each n consider the period lattices Λ of abelian varieties A over number fields K with
dim A ≤ b, [K : ℚ] ≤ b, [K : ℚ] ≤ n, |disc K| ≤ n and good reduction at the places above primes
p > n. This is ForBoundedPeriodLattices b n. UniformThetaHeightBound M C says for every g: M g is
not 0 and divisible by 8, and the following holds for every symmetric g × g matrix with positive
definite imaginary part. If its theta constants of level M g are given, up to one common nonzero
factor, by numbers y in a number field L that contains exp(πi/(M g)²), then
  logHeight y ≤ C(g, [L : ℚ]) · (1 + log |disc L|).
The last theorem (source lines 196–224) assumes this, that twiceFactorialPeriodBound g
divides M g for every g, and the statements ComputableLatticeNormalization (P.M80776) and
IsogenyHeightTransfer (P.M86088). It proves EffectivePeriodLatticeData: there is a computable H,
depending on b, such that every Λ as above has Ω, symmetric with positive definite imaginary
part, and an invertible complex matrix N, both of size g = dim A, with
  N z ∈ Λ implies z ∈ L(Ω),    and z ∈ L(Ω) implies (H n)! N z ∈ Λ,
and the theta constants of Ω of level 8 are given, up to a common factor, by a vector of height
at most H n in a number field of degree at most H n. L(Ω) is the lattice of all Ω m + m' with m,
m' integral.

1. Fields for a matrix W of size 8g (lines 51–79). P.M27885 builds W from eight copies, and Λ is
   a direct summand of L(W). If c ≥ b, c ≥ M, M ≠ 0 and 8 divides M, the theta constants of W of
   level M are given up to a common factor over a number field of degree at most
   torsionFieldDegreeBound c. The bound for
   log |disc| contains n, the bound for the degree does not.
2. Four copies of W (lines 80–115). Over a field L of degree at most levelThirtyTwoDegreeBound b,
   all 32-torsion of the abelian variety with the period matrix of these four copies is fixed by
   the Galois group. Then this abelian variety is defined over L (lines 17–47). The discriminant
   of L is bounded, and good reduction carries over from A at places above
   primes p > torsionLevelBound b n
   (lines 104–115). Up to an invertible complex linear map its lattice is again one of the
   lattices above, with levelThirtyTwoDegreeBound b for b and torsionLevelBound b n for n.
3. Other matrices (lines 121–136). With the same conditions on c and M, the field bounds of step
   1 hold for every symmetric matrix V with positive definite imaginary part for which L(V) is
   mapped onto Λ by an invertible complex linear map. This is applied to the lattice of step 2.
4. Heights and endomorphisms (lines 146–194). The sizes that occur are at most 32b, and the
   degrees are at most a number D that does not depend on n. So only finitely many values of M
   and C are needed, and lines 150–153 replace them by constants. This is why H is computable
   although M and C need not be. Now the matrices of step 3 have bounded heights. By P.M42683
   four copies of j have few principal polarizations, where j is the matrix for multiplication by
   i in (W 1). By P.M98207 End(j) then satisfies GeneratedBySmallTrace, as in step 2 of P.M85304.
5. Back to size g (lines 205–224). P.M80776 gives Ω and N such that (k n)! annihilates
   L(Ω)/N⁻¹Λ, and maps from the periods of Ω to those of W. Up to a common factor the level-8
   theta vector of Ω is defined over a field of bounded degree (line 214), so P.M86088 transfers
   the height bound from W to Ω. Since k n ≤ H n, the same quotient is killed by (H n)!.

EffectivePeriodLatticeData also names a computable list R n of integer polynomials such that each
quotient of theta constants of Ω is a root of a nonzero one. P.M14342 counts the lattices Λ with
these data, and P.M82562 supplies M and C.

Here good reduction means that inertia at a place above p fixes the prime-to-p torsion
(P.M77920 114–121).
-/

import P.Periods.I.IsogenyCorrespondenceStatements
import P.Periods.E.EffectiveEightfoldPeriodLatticeTransfer
import P.Periods.F.FourfoldPeriodFieldDegreeBounds
import P.Periods.T.ThetaHeightBoundsForPolarizationClasses
import P.Periods.I.IsogenyIndexAndLatticeFiniteness
import P.Periods.C.ComputableBoundsFromFourfoldBlocks

namespace PeriodLatticeRealization

theorem HasBoundedThetaHeight.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : HasBoundedThetaHeight H Ω) (le : H ≤ H') : HasBoundedThetaHeight H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber NumberField

theorem exists_lattice_of_torsion_fixity {K L : ComplexSubfield} [NumberField K] [NumberField L] {e ε g D n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : absoluteGaloisGroup L, FixesTorsion Y.Φ (AbelianVarietyArithmetic.upper_companion le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (hInertia : ∀ (w : FinitePlace6 L) (E : CoordinateRankEmbedding w) (γ : absoluteGaloisGroup L), n < E.p → ActsByResiduePower E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      FixesTorsion Y.Φ (AbelianVarietyArithmetic.upper_companion le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : ForBoundedPeriodLattices D n P) :
    ∃ Λ, P Λ ∧ ComplexLinearlyEquivalent Λ (periodLattice3 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := RowIndex.exists_abelian_variety_uniformization (Φ := Y.Φ.comp (AbelianVarietyArithmetic.upper_companion le)) Y.hFinMod fun γ a _ o => by
    obtain ⟨c, q⟩ := stepFiber.galois_coord_proportional_of_fixes Y (fix γ) o
    obtain ⟨s, -, hs⟩ := RowIndex.level_four_eq_smul_embedded_values Y.hFinMod a
    refine ⟨c, fun c0 => (RowIndex.tor Y.hFinMod).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : Hypotheses.dim B = g := (b₁.dim (RowIndex.tor Y.hFinMod)).trans (by simp)
  obtain ⟨a⟩ := exists_uniformization_coordinates L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L AlgNumbers))
  obtain ⟨T, hT⟩ := b₁.exp (RowIndex.tor Y.hFinMod) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : CoordinateRankEmbedding w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.place_divides_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.place_divides_iff_prime_dvd _).1 ((CoordinateRankEmbedding.place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (hInertia w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, Transcendence.K.remaining_condition]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, Transcendence.K.remaining_condition]; rfl) o⟩⟩

def torsionLevelBound (b n : ℕ) : ℕ := levelThirtyTwoDegreeBound b + n + 3 ^ (selfPowerBound (levelThirtyTwoDegreeBound b) * (n * n.factorial + n + 1))

theorem exists_period_data_with_field_bounds (b n : ℕ) : ForBoundedPeriodLattices b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, IsSiegelLatticeEmbedding Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c → ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ torsionFieldDegreeBound c ∧
        Real.log |(discr L : ℝ)| ≤ (selfPowerBound (torsionFieldDegreeBound c) * (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, ForBoundedPeriodLattices (levelThirtyTwoDegreeBound b) (torsionLevelBound b n) P →
      ∃ Λ', P Λ' ∧ ComplexLinearlyEquivalent Λ' (periodLattice3 (fourfoldBlockDiagonal Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, π, k⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim A) (model5 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hFactor1, hFactor2, hFactor3⟩ := exists_triangular_factorization (n := Fin (8 * AbelianVarietyGalois.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := uniformization_of_period_retraction k z.sg z₂ z₃ hFactor2 hFactor1 hFactor3 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (exponential_kernel_is_lattice K (model5 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have hKerCountable : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have hQNMul : Q * N = 1 := mul_eq_one_of_sub_mem_countable (Λ := u.ker) hKerCountable fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, hQNMul, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ hEight hc hM => ?_, fun P hP => ?_⟩
  · obtain ⟨S, out, size⟩ := exists_effective_form K n
    obtain ⟨L, _, y, e, deg, hDiscr⟩ := exists_bounded_field_of_residues (hb.trans hc) (hA.trans hc) M₀ hM hEight
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, hDiscr.trans (degree_bound_le_aux hK size).2⟩
  obtain ⟨φ', z', hasCompatibleGaloisLift⟩ := exists_refined_uniform_residues z
  have hEpsPow : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, hZetaAux, hK1Spec⟩ := exists_root_of_unity_field (K := K) (by norm_num) hEpsPow
  have hEight : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (model5 A) hEight
  obtain ⟨K₂, _, le₂, hK2Spec, hK2Bound⟩ := exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 (model5 A))).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin
    ((Torsion5.geometric_divisibility_and_torsion _ (model5 A) _ hEight).2.le.trans (Nat.pow_le_pow_right hEight.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  obtain ⟨Y, hPos22, hY⟩ := exists_model_of_compatible_data z' (le₁.trans le₂) fun γ =>
    hasCompatibleGaloisLift _ (z₁ _ ⟨(hK2Bound (AbelianVarietyArithmetic.upper_companion le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, hTorsionSub, hDegreeLe, hLSpec⟩ := exists_torsion_field_degree_bound Y.Φ (quotient_torsion_finite_and_card_le h32).1 ((quotient_torsion_finite_and_card_le h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.mollify.cont _ h32)
  have deg : finrank ℚ L ≤ levelThirtyTwoDegreeBound b := (hDegreeLe.trans (Nat.mul_le_mul_left _ (hK2Spec.trans
    (Nat.mul_le_mul_left _ (hZetaAux.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have hBLe : 32 * b + 2 ≤ levelThirtyTwoDegreeBound b := le_add_self
  have hBound {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (lt : n < E.p) {γ : absoluteGaloisGroup K} (h : ActsByResiduePower E.e 1 γ.1) (a : ℕ) (R : Hypotheses.GeometricPoint2 (model5 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 d))
  obtain ⟨S, s₁, s₂⟩ := exists_effective_form K n
  have hDiscr := log_discr_le_towerConst deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : CoordinateRankEmbedding w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.place_divides_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := hK1Spec γ (Inertia3.inertia_fixes_root_of_unity E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 d))) h hEpsPow)
    have h₂ := (hK2Bound ⟨γ.1, h₁⟩).2 fun R => hBound E (s₁ w hw F) h _ R (odd 3)
    exact (hLSpec ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (hBound E (s₁ w hw F) h) _ (odd 5))
  exact hPos22 ▸ exists_lattice_of_torsion_fixity Y hTorsionSub (fun γ => (hLSpec (AbelianVarietyArithmetic.upper_companion hTorsionSub γ)).1 γ.2) ⟨le_add_right (le_add_right deg),
    le_add_left (natAbs_le_three_pow_of_log_bound hK s₂ hDiscr)⟩ (le_trans (by omega) hBLe) deg (fun w E γ lt h =>
      hY (AbelianVarietyArithmetic.upper_companion hTorsionSub γ) _ E.prime.out (hBound (w := ArithmeticAuxiliaries.embeddingPrime (E.e.comp (algebraMap K AlgNumbers))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

theorem exists_bounded_theta_coordinate_field {a n b M : ℕ} (hM : M ≠ 0) (hEight : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    ForBoundedPeriodLattices a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      Transcendence.K.CellAssignment W → (∀ z, z ∈ periodLattice3 W ↔ T z ∈ Λ) → ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = W ∧
        finrank ℚ L ≤ torsionFieldDegreeBound b ∧
          Real.log |(discr L : ℝ)| ≤ (selfPowerBound (torsionFieldDegreeBound b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW hLattice
  obtain ⟨S, out, size⟩ := exists_effective_form K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((hLattice z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (hLattice _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, hDiscr⟩ := exists_bounded_field_of_residues (ha.trans hn) (hA.trans hn) hM hb hEight
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.toLevelStructure one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.hasCompatibleGaloisLift one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, hDiscr.trans (degree_bound_le_aux hK size).2⟩

theorem ThetaHeightBound2.logHeight_le_of_integral_bounded {g M c D Y : ℕ} {C : ℕ → ℕ} (h : ThetaHeightBound2 g M C) {L : ComplexSubfield} [NumberField L]
    (z : AlgebraicThetaPoint g M L) (hc : C (finrank ℚ L) ≤ c) (hDiscr : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

theorem exists_computable_theta_period_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : UniformThetaHeightBound M C) (level : ∀ g, twiceFactorialPeriodBound g ∣ M g) (b : ℕ) :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, ForBoundedPeriodLattices b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
      IsSiegelLatticeEmbedding Λ Ω ∧ HasBoundedThetaHeight (H n) Ω ∧ IsComplexStructure (periodMatrix Ω) j ∧ GeneratedBySmallTrace j (-J _ ℤ) (H n) := by
  obtain ⟨S, hS, s⟩ := generatedBySmallTrace_of_finite
  obtain ⟨m, hm⟩ := ((Set.finite_Iic (32 * b)).image M).bddAbove
  generalize hD : torsionFieldDegreeBound (levelThirtyTwoDegreeBound b + m) = D
  obtain ⟨c, hc⟩ := (((Set.finite_Iic (32 * b)).prod (Set.finite_Iic D)).image fun x => C x.1 x.2).bddAbove
  obtain ⟨e, he⟩ := ((Set.finite_Iic (32 * b)).image fun g => M g ^ g * M g ^ g * (M g ^ g * M g ^ g)).bddAbove
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map computable_height_coefficient_lists (AbelianVarietyArithmetic.tailComplementSum.list_length2 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      selfPowerBound D * (torsionLevelBound b n * (torsionLevelBound b n).factorial + torsionLevelBound b n + 1) := by
    have : Computable (torsionLevelBound b) := by
      unfold torsionLevelBound
      generalize selfPowerBound _ = τ
      generalize levelThirtyTwoDegreeBound b = d
      fun_prop
    generalize selfPowerBound D = τ, torsionLevelBound b = P at this ⊢
    exact ⟨fun n => τ * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c * (1 + Y n) + D)) + 1) ^ e + 16 * b) + 3 ^ (c * (1 + Y n) + D), by fun_prop,
    fun n K _ A σ U t u hb hA hK good x => ?_⟩
  have g₁ : 8 * AbelianVarietyGalois.dim A ≤ 32 * b := by omega
  have g₄ : 8 * AbelianVarietyGalois.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := exists_period_data_with_field_bounds b n K A σ U t u hb hA hK good x
  obtain ⟨j, remaining_condition, pr⟩ := exists_polarized_complex_structure factor.1
  refine ⟨Ω, j, factor, ?_, remaining_condition, ?_⟩
  · obtain ⟨M₀, hEight, θ⟩ := h (8 * AbelianVarietyGalois.dim A)
    obtain ⟨L, _, z, rfl, deg, hDiscr⟩ := own _ (levelThirtyTwoDegreeBound b + m) M₀ hEight
      (le_add_right (le_add_left (by omega))) (le_add_left (hm ⟨_, g₁, rfl⟩))
    rw [hD] at deg hDiscr
    have le : n ≤ torsionLevelBound b n := le_add_right le_add_self
    exact (z.bounded_theta_height_of_log_height M₀ hEight (le_add_left deg) (θ.logHeight_le_of_integral_bounded z (hc ⟨(_, _), ⟨g₁, deg⟩, rfl⟩)
      (hDiscr.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, hEight, θ⟩ := h (8 * AbelianVarietyGalois.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (exists_bounded_theta_coordinate_field (b := levelThirtyTwoDegreeBound b + m) M₀ hEight le_self_add
    (le_add_left (hm ⟨_, g₄, rfl⟩)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (remaining_condition.power2.polarization_bound_of_theta_heights
    (H := 3 ^ (c * (1 + Y n) + D)) M₀ hEight (level _) (le_add_right ?_) fun V ⟨hV, N, hN, hLattice⟩ => ?_)).mono le_self_add
  · rw [thetaHeightPigeonholeBound, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he ⟨_, g₄, rfl⟩))
  obtain ⟨L, _, z, rfl, deg, hDiscr⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [hLattice, ← mem_fourfold_period_lattice_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg hDiscr
  rw [← y] at hDiscr
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_three_pow_of_log_height (θ.logHeight_le_of_integral_bounded z (hc ⟨(_, _), ⟨g₄, deg⟩, rfl⟩) hDiscr)⟩

theorem period_bounds_of_theta_estimates (f : ComputableLatticeNormalization) (q : IsogenyHeightTransfer) {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : UniformThetaHeightBound M C)
    (level : ∀ g, twiceFactorialPeriodBound g ∣ M g) : EffectivePeriodLatticeData := fun b => by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := exists_computable_theta_period_bound h level b
  have := degree_discriminant_bound_computable
  obtain ⟨k, hk, e⟩ : ∃ k : ℕ → ℕ, Computable k ∧ ∀ n, F (S n + 16 * b) = k n := ⟨_, by fun_prop, fun _ => rfl⟩
  have hH : Computable fun n => Q (degreeDiscriminantBound (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) + k n := by
    fun_prop
  refine ⟨_, _, hH, computable_height_coefficient_lists.comp hH, fun n K _ A σ U t u hb hA hK good x => ?_⟩
  obtain ⟨W, j, factor, low, remaining_condition, span⟩ := s n K A σ U t u hb hA hK good x
  obtain ⟨Ω, N, hPos22, hN, ker, exp, inside⟩ := f _ _ (S n + 16 * b) _ W j (by omega) factor remaining_condition (span.mono le_self_add)
  rw [e] at exp inside
  have k₀ := (k n).factorial_ne_zero
  obtain ⟨T, out, -⟩ := exists_effective_form K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hPos22 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := exists_bounded_field_of_residues (n := b + 8 + (k n).factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.toLevelStructure k₀ r)
    (by omega) k₀ le_add_self fun _ => B.hasCompatibleGaloisLift k₀ r
  have low := (eq ▸ q _ _ _ (degreeDiscriminantBound (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) L z W
    (le_add_left (by omega)) k₀ (le_add_right (le_add_right (le_add_right deg))) factor.1
    (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside) : HasBoundedThetaHeight _ X.Ω).mono (le_self_add (b := k n))
  refine ⟨_, N, hPos22, hN, ker, fun v hvKer => ?_, low, low.hasThetaRatioPolynomials_of_bounded_height⟩
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (k n)
    (Q (degreeDiscriminantBound (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial))))
  rw [ha, mul_nsmul]
  exact nsmul_mem (exp v hvKer) a

end PeriodLatticeRealization
