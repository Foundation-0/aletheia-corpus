/- Reading edition
Proves a nested polynomial bound and combines it with group, generator, pigeonhole and
split-prime inputs to derive short commuting torsion elements.
-/

import P.PureShimura.L.LocalTorusElementsWithBoundedDenominators
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.S.SmallSplitPrimeForTorus
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Finset PureShimura2.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : LieLattice2 n} {h : Vec2 n ℚ_[q]} {E : ℤ → SquareMatrix n ℚ_[q]} {τ τ' κ κ' : SquareMatrix n ℚ_[q]}
variable (H : RankOneEigenDecomposition L c h E)
include H
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p N N' : ℕ} {a b g : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {𝔱 : RationalSubspace D.n} {π : SquareMatrix D.n ℚ}
theorem nested_power_bound2 (s c₁ c₂ : ℕ) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition s).conj2 ((PureShimuraBounds2.Y.Condition c₁).conj2 (PureShimuraBounds2.Y.Condition c₂))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (K : ℕ) => ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.hNormLeR s).add7 (Le.c a.1 1)).digitIndex ((((((Le.c a.1 3).digitIndex N).digitIndex p).hNormLeR c₁).add7
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
omit [Fact p.Prime] in
theorem short_torsion_commuting_proof (grp : GroupStructureAndHeckeTori) (inner_frame_apply_eq_matrix_sum : AuxiliaryGeneratorsAreAutomorphisms) (mem_ideal_of_weightedHomogeneous : PigeonholeIsogenyCollision) (rat : ExpansionTermSymmetries) (wr : TorusFixesAndRegularElement) (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound)
    (evalRight : PureShimuraBounds2.QuantitativeReduction.ProjectiveDescentBound) (ch : UniformDedekindZetaZeroFreeRegion → E.EffectiveChebotarevFrobenius) : ShortCommutingTorsionElement := fun hAux D C g hgSpec => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g hgSpec
  obtain ⟨c1, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g hgSpec
  obtain ⟨c2, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g hgSpec
  obtain ⟨finiteness_branch_of_auxiliary_results, -, rat⟩ := rat D C g hgSpec
  obtain ⟨c, c', exists_small_split_prime⟩ := exists_small_split_prime wr idealUnit f1 x_of_ground_relation_and_m evalRight (ch hAux) D
  obtain ⟨K₀, hK⟩ := nested_power_bound2 (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + finiteness_branch_of_auxiliary_results + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy hPremise
    ⟨haAux7, ⟨x, mt⟩, tg⟩ i f hPos13 preserves_of_rel down2 => ?_⟩
  obtain ⟨hGrpProp, G2, hGrpCond, -, hGrpSpec⟩ := grp p e he (by omega)
  obtain ⟨ratVal, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace inner_frame_apply_eq_matrix_sum := (inner_frame_apply_eq_matrix_sum p e he (by omega)).2
  replace mem_ideal_of_weightedHomogeneous := mem_ideal_of_weightedHomogeneous p e he (by omega) 3 N γ (auxWidth p θ)
  subst he
  have h3 : 3 < p := by omega
  have hGrpAux := liftCondition_of_denominator_bounds hGrpCond
  have I := (hGrpProp e.hImageMem4 (.inl (.inr rfl))).2
  obtain ⟨π, pj, exists_small_split_prime⟩ := exists_small_split_prime 𝔱 x δ N₀ j mt i f hPos13 preserves_of_rel down2
  have a0 := log_natCast_nonneg N₀
  have hpLeNP : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have hNLeNP : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have hKAddThreeLeP : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have hKNonneg := K₀.cast_nonneg (α := ℝ)
  generalize hDataZ : N * p + log N₀ = Z
  have hTwoLeZ : 2 ≤ Z := by linarith
  have hOneLeZPow := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := exists_small_primes_card (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 hOneLeZPow exists_small_split_prime (hK Z _ _ N p ⟨hTwoLeZ, a0, by linarith⟩
    ⟨hTwoLeZ, log_nonneg hOneLeZPow, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨hTwoLeZ, by linarith, by linarith⟩ ⟨hTwoLeZ, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, hQInj, hQ⟩ : ∃ Q : _ × _ → PrimesAwayFromP p, Function.Injective Q ∧ ∀ t, IteratedContraction D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta down2 lc using fun t => tau2 h3 G2 (fun g u => (inner_frame_apply_eq_matrix_sum g u).1) c0 (Q t) (hGrpSpec _) haAux7 pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, hBsSpec, -⟩ := id bs
  have hPValid : IntegralChangeOfBasis P (P.rightMulA (auxWidth p θ)) := cartan_embedding HeckeRelated.refl2 (HeckeRelated.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.one_mem_levelSet) (hRNonneg3.refl2 ok.1)
  have hConjOfComm : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.gen_inv_mul h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ hGenAt hBaseAt hFixAt hSecondFix hLevelAt using fun k => mem_ideal_of_weightedHomogeneous _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results h3⟩
    (by simp) (K.mem_gen_of_admissible hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨ratVal, hPValid, G2 (m _), by rw [hConjOfComm _ _ u.1]; exact denomBound_one_of_level3 h3 hBsSpec, by rw [hConjOfComm _ _ u.2]; exact denomBound_of_isogeny hθ⟩
  choose lift15 st using fun k => r2 _ (hBaseAt k) (rel_symm h3 (hLevelAt k))
  have w := fun k => (r1 _ _ (st k)).2 (hFixAt k)
  have hIOfMemG : ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) h
  obtain ⟨F, hF⟩ := e.weightLevelSet e.s.N
  obtain ⟨k₁, k₂, hkNe, hFEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (lift15 k)) (by simp)
  have hConjMem := fun k => denomBound_mul2 (denomBound_mul2 (down2 (k, i₁ k)) (denomBound_one_of_level3 h3 (hGenAt k))) (denomBound_inv2 (down2 (k, i₂ k)))
  have hEvConjEq : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (hQInj.ne (a₁ := (k₂, i₂ k₂)) fun u => hkNe (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.gen_mul_inv h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (hQInj.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.hNormLeR ⟨hTwoLeZ, Nat.cast_nonneg _, (hQ t).2⟩ _
  have hProdMem := denomBound_mul2 (denomBound_inv2 (hConjMem k₂)) (hConjMem k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → SquareMatrix D.n (HasBoundedProjectiveCoords p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at hBaseAt hFixAt hSecondFix hLevelAt st hEvConjEq hProdMem
  have hKProp := K.gen_inv_mul h3 (G2 (hBaseAt k₂))
  have ir := K.gen_mul_inv h3 (G2 (hBaseAt k₂))
  have g1 := (I _ (hBaseAt k₂)).2.1
  have g2 := (I _ g1).2.2 _ (hBaseAt k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← hKProp, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have hMulProp := rel_mul_right h3 hGrpAux (hLevelAt k₂) (G2 g2)
  rw [mulRight_mulRight, ← mul_assoc, ir, one_mul] at hMulProp
  obtain ⟨j', s'⟩ := r2 _ g2 (trans6 h3 (rel_symm h3 (hLevelAt k₁)) hMulProp)
  have e1 : lift15 k₂ * j' = lift15 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := inv_mem_and_mul_inv e.hH.1 (w k₂).1
  have hLocSMem := Loc.S.mul (hIOfMemG _ gi.1) (hF _ _ (hIOfMemG _ (w k₁).1) (hIOfMemG _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 hFEq)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at hLocSMem
  have t' := (tg _ g2).1.1 ⟨cm _ hFixAt, cm _ hSecondFix⟩
  refine ⟨_, j', _, _, ⟨s', cm _ hFixAt, fun i => ?_⟩, t', hProdMem, ?_, lc _ _ _ (K.levelSet_mul_mem (K.levelSet_inv_mem h3 (hGenAt k₂)) (hGenAt k₁)) hEvConjEq t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (hLocSMem.i.pow _) hLocSMem i
  · rw [mul_one, mul_one]
    exact (((L _).digitIndex (L _)).digitIndex ((L _).digitIndex (L _))).up (by omega)
end PureShimura2.LatticeModel.A
