/- Reading edition
Establishes algebraicity of modular functions from several inputs, builds local factor
networks for level-three points, and produces compatible Galois lifts from expansion data
at primes above two.
-/

import P.PureShimura.F.FrameTranslatesAndCongruenceOrbits
import P.PureShimura.C.CongruenceReductionSeparation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K PureShimura2.L Filter Topology
open Transfer4 (CoordDual digitIndex logT queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open EntrywiseAnalyticAt.P (relMatrix)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}

open MvPolynomial hiding funext in
theorem exists_separating_form (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (hyPolar : heightSubmodule.AuxiliaryPolynomialExistence4) (c2 : F.hTwoLeC) : ModularFunctionAlgebraicity := by
  intro D C k M κ f i _ w m h3 a y q n
  classical
  have b := (C.base M m h3).1
  obtain ⟨k', hkProp2, w'⟩ := b.full
  obtain ⟨T, t⟩ := (finite_coset_representatives D 1 M m).1
  have : ∀ z ∈ D.X, ¬ Siegel2.NonzeroScalarProportional (C.θ M z) (C.θ M y) → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous 1 ∧ eval (C.θ M z) P = 0 ∧
      eval (C.θ M y) P ≠ 0 := fun z c d => by
    obtain ⟨l, e⟩ := Function.ne_iff.1 (b.model.ne z c)
    obtain ⟨j, e'⟩ := Function.ne_iff.1 (show C.θ M y ≠ (C.θ M y l / C.θ M z l) • C.θ M z from fun u =>
      d ⟨_, left_ne_zero_of_smul (u ▸ b.model.ne y q), u⟩)
    exact ⟨.C (C.θ M z l) * X j - .C (C.θ M z j) * X l, ((isHomogeneous_X _ j).C_mul _).sub ((isHomogeneous_X _ l).C_mul _),
      by simp [mul_comm], fun u => e' (by
        simp only [map_sub, map_mul, eval_C, eval_X] at u
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff e]
        linear_combination u)⟩
  choose! P p1 p2 hStep16 using this
  obtain ⟨j, g, g1, g2, hVanishOutside⟩ : ∃ j g, D.IsAutomorphicForm M (k * j) g ∧ g y ≠ 0 ∧ ∀ γ ∈ D.level2 3, γ ∉ D.level2 M → g (act2 γ y) = 0 := by
    have u := homogeneousCoefficients_pow2 ((w' _ _).2 ⟨_, IsHomogeneous.prod (T.filter fun β => translateWitt β y ∈ D.X ∧
      ¬ Siegel2.NonzeroScalarProportional (C.θ M (translateWitt β y)) (C.θ M y)) (fun β => P (translateWitt β y)) (fun _ => 1) fun β c => (Finset.mem_filter.1 c).2.elim
        (p1 _), fun _ _ => rfl⟩) k
    refine ⟨_, _, mul_comm _ k ▸ u, pow_ne_zero _ ((map_prod _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun β c =>
      (Finset.mem_filter.1 c).2.elim (hStep16 _))), fun γ c d => ?_⟩
    obtain ⟨β, e, δ, e', r⟩ := t _ (height_of_mem_congruence c)
    have v : act2 γ y = act2 δ (translateWitt β y) := by rw [← mulVec_castInt_eq, r, rational_action_mul, mulVec_castInt_eq]
    have v' : translateWitt β y = act2 (δ⁻¹ * γ) y := by rw [EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, v, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply]
    have x := EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (mem_principalCongruence_iff.1 (mul_mem (inv_mem (roundedWeight_le_scaled h3 e')) c)).1 q
    have z : translateWitt β y ∈ D.X ∧ ¬ Siegel2.NonzeroScalarProportional (C.θ M (translateWitt β y)) (C.θ M y) := v' ▸ ⟨x, fun o => by
      obtain ⟨ε, o, o'⟩ := (b.sep _ x y q).1 o
      exact d ((mul_mem_cancel_left (inv_mem e')).1 ((mul_mem_cancel_left o).1 (PureShimura2.scaleFactor5.ChartAssembly.linear_combination_not_torsion c2 (mul_mem (roundedWeight_le_scaled h3 o)
        (mul_mem (inv_mem (roundedWeight_le_scaled h3 e')) c)) q ((EntrywiseAnalyticAt.P.arithmeticAction_mul_apply _ _ _).trans o'.symm) ▸ one_mem _)))⟩
    rw [v]
    exact ((u.2 δ e' _ z.1).trans (mul_eq_zero_of_right _ ((congrArg (· ^ k) ((map_prod _ _ _).trans
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨e, z⟩) (z.elim (p2 _))))).trans (zero_pow w.1.ne'))))
  have hWeightAux := homogeneous_of_dvd_level (homogeneousCoefficients_component w i) h3
  have a1 := mul_add k κ j ▸ homogeneousCoefficients_mul2 a (homogeneousCoefficients_pow2 hWeightAux j)
  have a2 := mul_add k κ j ▸ homogeneousCoefficients_mul2 (homogeneousCoefficients_pow2 hWeightAux κ) g1
  obtain ⟨S, s1, -⟩ := finite_slash_orbit cn sl m a1
  have n0 := mul_ne_zero (pow_ne_zero κ n) g2
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 (S.image fun F => (F ⟨y, q⟩ - f y * C.θ 3 y i ^ j) /
    (C.θ 3 y i ^ κ * g y)))
  have hSeparate : ∀ G, D.IsAutomorphicForm M (k * (κ + j)) G → (∀ γ ∈ D.level2 3, γ ∉ D.level2 M → exists_lattice_matrix_factorization (k * (κ + j)) (castMap2 γ) G y ≠ G y) →
      ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ), (∀ x ∈ D.X, C.θ 3 x i ≠ 0 →
        P.eval₂ (eval (Siegel2.F.embed2 (C.θ 3) i x)) (G x / C.θ 3 x i ^ (κ + j)) = 0) ∧
      P.derivative.eval₂ (eval (Siegel2.F.embed2 (C.θ 3) i y)) (G y / C.θ 3 y i ^ (κ + j)) ≠ 0 := fun G a h => by
    obtain ⟨S, s1, s2, hSProp⟩ := finite_slash_orbit cn sl m a
    obtain ⟨P, -, p1, p2, hStep16⟩ := hyPolar D 3 k _ _ _ S w hSProp
    have e : ∀ x : D.X, C.θ 3 x i ≠ 0 → P.map (eval (Siegel2.F.embed2 (C.θ 3) i x)) =
        ∏ F ∈ S, (.X - .C (F x / C.θ 3 x i ^ (κ + j))) := fun x u => Polynomial.funext fun Y => by
      refine mul_left_cancel₀ (pow_ne_zero S.card (pow_ne_zero (κ + j) u)) (Eq.trans ?_ ((hStep16 x (C.θ 3 x i ^ (κ + j) * Y)).trans ?_))
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← p1]
        refine Finset.sum_congr rfl fun l o => ?_
        rw [show eval (C.θ 3 x) (P.coeff l) = _ from (congrArg (eval · _) (funext fun c =>
          (mul_div_cancel₀ _ u).symm)).trans (isHomogeneous_eval_smul2 (p2 l) (C.θ 3 x i) (Siegel2.F.embed2 (C.θ 3) i x)),
          ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 o), pow_mul]
        ring
      · rw [Polynomial.eval_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun F _ => by simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero (κ + j) u)]
    refine ⟨P, fun x o u => by
      rw [← Polynomial.eval_map, e ⟨x, o⟩ u, Polynomial.eval_prod]; exact Finset.prod_eq_zero s2 (by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; exact sub_self _), ?_⟩
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e ⟨y, q⟩ n, ← Finset.mul_prod_erase S _ s2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    refine ((congrArg _ (mul_eq_zero_of_left (sub_self _) _)).trans (add_zero _)).trans_ne
      (Finset.prod_ne_zero_iff.2 fun F o u => ?_)
    obtain ⟨γ, c, rfl⟩ := (s1 F).1 (Finset.mem_of_mem_erase o)
    refine h γ c (fun d => Finset.ne_of_mem_erase o (funext fun x => ?_))
      ((div_left_inj' (pow_ne_zero _ n)).1 (sub_eq_zero.1 u).symm)
    show exists_lattice_matrix_factorization _ _ G x = G x
    rw [exists_lattice_matrix_factorization, mulVec_castInt_eq, a.2 γ d _ x.2, complexCast_castInt, mul_div_cancel_left₀ _ (pow_ne_zero _ (complexCast_castInt γ ▸ (factor_ne_zero_and_cocycle cn (height_of_mem_congruence d) x.2).1))]
  have a3 : ∀ d : ℂ, D.IsAutomorphicForm M (k * (κ + j)) fun x => d * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x) := fun d =>
    ⟨(relMatrix D).add_mem ((relMatrix D).smul_mem a1.1 d) ((relMatrix D).smul_mem a2.1 c), fun γ o x u => by
      linear_combination d * a1.2 γ o x u + c * a2.2 γ o x u⟩
  refine ⟨j, fun b x => cond b 1 0 * (f x * C.θ 3 x i ^ j) + c * (C.θ 3 x i ^ κ * g x), fun x _ => by simp, fun b =>
    ⟨a3 _, hSeparate _ (a3 _) fun γ o u z => hc ?_⟩⟩
  simp only [exists_lattice_matrix_factorization, mulVec_castInt_eq, hVanishOutside γ o u, mul_zero, add_zero] at z
  cases b
  · exact Finset.mem_insert.2 (.inl ((mul_eq_zero.1 (by simpa only [cond, zero_mul, zero_div, zero_add] using z.symm)).resolve_right n0))
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, (s1 _).2 ⟨γ, o, rfl⟩, (div_eq_iff n0).2 ?_⟩)
    simp only [cond, one_mul, ← mulVec_castInt_eq] at z
    exact sub_eq_of_eq_add' z

variable [Fact p.Prime] {e : Environment D C p} {P : CoordinateFamily e}
theorem local_factor_network_of_mem (h : P.a ∈ levelCongruenceSet D p 3) (M : ℕ) : HasLocalFactorNetwork M P.a P P.y P.E := ⟨h, 1, one_mem_levelSet, 1, Nat.coprime_one_left p, 1, absoluteHeight_self,
  (rational_action_one _).symm, by rw [adelic_map_one], by rw [K.rat_cast_single_one, Matrix.mul_one]⟩
theorem galois_lift_one_of_expansion {b γ} (h2 : 2 < p) (B : ExpansionTermIndex P b γ) : HasCompatibleGaloisLift P 1 := by
  obtain ⟨h, m, -, f, -, c, x, a, -⟩ := B.2.1
  obtain ⟨m', i, -⟩ := inv_mem_and_mul_inv e.hH.1 m
  have u : ∀ {g g' : SquareMatrix e.s.N e.w.V}, g.map e.w.V.subtype = g'.map e.w.V.subtype → g = g' :=
    fun h => map_injective e.w.V.subtype_injective h
  refine ⟨isUnit_one, c, _, of fun i j => ⟨_, FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero h2) m i j⟩, ⟨IsUnit.of_mul_eq_one (of fun i j =>
    ⟨_, FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero h2) m' i j⟩) (u (Matrix.map_mul.trans (((map_mul e.K.subtype.mapMatrix h h⁻¹).symm.trans (by
      rw [i, map_one])).trans (map_one e.w.V.subtype.mapMatrix).symm))), fun z => u ?_⟩, fun i j c => Subtype.ext
        ((congrArg e.K.subtype (f i j c)).trans (map_zero _)), (one_mul (h.map e.K.subtype)).symm ▸ a⟩
  rw [Matrix.map_mul, Matrix.map_mul, ← TriBits.ad_map_ringHom, ← TriBits.ad_map_ringHom, ← TriBits.map_mulVec_comp3]
  exact (TriBits.map_ringHom2 (Λ := ⊤) ⟨(exists_constant_bound e.hH.1 _).mem_lieAut_of_mem_G m, fun _ _ _ => trivial⟩ e.K.subtype).1.2 _
theorem valuation_bound_of_inverse_translates {j M E κ m : ℕ} {k k' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {α β f y} (l : logT p M) (a : α ∈ diagonalEqualizer D j M k) (b : β ∈ diagonalEqualizer D j M k')
    (u : k * k' = 1) (h : p ^ (j + j) ≤ E) (q : y ∈ D.X) (s : budget C e.v κ f (translateWitt α (translateWitt β y)) ≤ p ^ ((E * κ : ℝ) - m / E)) :
    ∃ (α : SquareMatrix D.n ℚ) (j : ℕ), D.Hom D α ∧ p ^ j ≤ E ∧ Transfer4.Lower2 (p ^ j) α ∧ Transfer4.Eqv p M α 1 ∧
      e.v.ν (f (Transfer4.realMatrix α *ᵥ y)) ≤ digitIndex C e.v (Transfer4.realMatrix α *ᵥ y) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E) :=
  have c := isogeny_trans a.1 b.1
  ⟨α * β, j + j, c.2.1, h, pow_add p j j ▸ denominatorBound_of_heightData c, eqv_of_congr l.1 (congruentMod_iff_entry_bounds.2 fun r => by
    rw [adelic_map_mul, adelic_map_one, ← u]
    exact (congruentMod_iff_entry_bounds.1 a.2 r).computable_nat_mul (congruentMod_iff_entry_bounds.1 b.2 r) (norm_nonneg _) (densityProperty_complexify_of_height fact_prime a.1) ((congruentMod_iff_entry_bounds.1 b.2 r).symm.entry_bound_one_of_close (norm_natCast_le_one5 r M)
      (densityProperty_complexify_of_height fact_prime b.1))), (div_le_iff₀' (pow_pos (pos_valuation e.v (c.2.1.2 y q)).1 κ)).1 (rational_action_mul α β y ▸ s :)⟩

theorem ord2 (alg : ThetaAlgebraicityFromTorsion) (algRoot : CharacterizationStatement) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) : MainPadicAssembly := fun red hRed4 _ _ hMono hQuotient hTransforms pr pos nb hConst8 ho hConstruction D C g hSelection => by
  obtain ⟨n₁, h, red⟩ := red D C g hSelection
  obtain ⟨n₂, -, hRed4⟩ := hRed4 D C g hSelection
  obtain ⟨n₃, -, pos⟩ := pos D C g hSelection
  obtain ⟨n₄, -, nb⟩ := nb D C g hSelection
  obtain ⟨orderWitness, -, hConst8⟩ := hConst8 D C g hSelection
  obtain ⟨n, -, ho⟩ := ho D C g hSelection
  refine ⟨4 * D.n ^ 2 + (2 + 2 * n) + (4 + n₁ + n₂ + n₃ + n₄ + orderWitness), by omega,
    fun p _ e o c c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a c0 c1 auxInput G A B w hExpansion hb => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  have h3 : 3 < p := by omega
  obtain ⟨h, m, -, -, mk⟩ := B.2.1
  obtain ⟨hTarget, d⟩ := hRed4 p e o (by omega) Λ P h b 1 mk ⟨_, (inv_mem_and_mul_inv e.hH.1 m).1, (inv_mem_and_mul_inv e.hH.1 m).2.1.symm⟩ (one_mem _) (by
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one])
  have hTargetAux := (nb P hTarget).1
  rw [d, show e.C 1 = 1 from map_one e.K.subtype.mapMatrix] at hTargetAux
  obtain ⟨v₁, u₁⟩ := hTargetAux (galois_lift_one_of_expansion (by omega) B)
  obtain ⟨V, V', v₂, v₃, g₃, hVAux, u₃, mv, hPairFinal⟩ := auxInput.main_of_components5 N P h b h₁ Q Λ hTarget Δ mk hExpansion.y.1 (d.symm ▸ (mem_full_and_reduction_of_factorization w).2) hExpansion.y.2
  obtain ⟨k, hkProp, g₄, u₄⟩ := hExpansion.on
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 fact_prime.one_lt
  have p0 := one_pos.trans p1'
  have hpPowPos := pow_pos fact_prime.pos (N + 1) (M₀ := ℕ) (a := p)
  obtain ⟨r, hrPos, r1, r2, hrMulEq⟩ : ∃ r, 0 < r ∧ c₀ * p ^ (N + 1) ≤ r ∧ c₁ ≤ r ∧ r * (a + 1) = c₀ * c₁ * (a + 1) * p ^ (N + 1) :=
    ⟨c₀ * p ^ (N + 1) * c₁, by positivity, Nat.le_mul_of_pos_right _ c1, Nat.le_mul_of_pos_left _ (by positivity), by ring⟩
  have le : ∀ s : ℝ, 0 < s → s ≤ r → (p : ℝ) ^ (-1 / s) ≤ p ^ (-1 / r : ℝ) := fun s a b => Real.rpow_le_rpow_of_exponent_le
    p1'.le (by rw [neg_div, neg_div, neg_le_neg_iff]; exact one_div_le_one_div_of_le a b)
  have on : ∀ {P : CoordinateFamily e} {Δ : IsUniformizerLike Λ P} {ρ U v g}, Δ.On2 ρ U v g → ρ ≤ p ^ (-1 / r : ℝ) → Δ.On2 (p ^ (-1 / r : ℝ)) U v g :=
    fun u l => ⟨u.1, u.2.1, fun i => (u.2.2.1 i).trans l, Real.rpow_lt_one_of_one_lt_of_neg p1' (div_neg_of_neg_of_pos
      neg_one_lt_zero (Nat.cast_pos.2 hrPos)), u.2.2.2.2⟩
  replace u₁ := on u₁ (by positivity)
  replace hVAux := on hVAux (le _ (by positivity) (by exact_mod_cast r1))
  replace u₃ := on u₃ (le _ (by positivity) (by exact_mod_cast r1))
  replace u₄ := on u₄ (le _ (by positivity) (by exact_mod_cast r2))
  have ρ := le 1 one_pos (Nat.one_le_cast.2 hrPos)
  rw [div_one, Real.rpow_neg_one] at ρ
  have a₁ := local_factor_network_of_mem (P := P) (B.1.symm ▸ one_mem_levelSet)
  rw [B.1] at a₁
  have a₄ := local_factor_network_of_mem k
  have hGAux := compatible_of_admissible G.1
  obtain ⟨x, x1, ω, β₀, hOmegaProp, hBetaProp, hConstructionAux, hLevelWitness⟩ := hConstruction D p U t P.y (2 * N) Z.y _ k h3 G fun M l => by
    have cl := fun U y o => (algRoot D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 _).1
      (alg D M _ _ _ l.1 l.2.1 (C.base M l.1 l.2.1).1 U y o).1.1
    have hSubsetOrbit : ∀ S : Set (Vec2 D.n ℝ), S ⊆ orbitSet (D.level2 M) S := fun S z a => ⟨1, one_mem _, z, a, (EntrywiseAnalyticAt.P.arithmeticAction_one_apply z).symm⟩
    obtain ⟨x, F, a₂⟩ := (p1 M _ P _ _ l (a₁ M)).2.1 V hVAux.1 hVAux.2.2.2.2.2.2.1
    obtain ⟨x', F', a₃⟩ := (p1 M _ Z _ _ l (a₄ M)).2.1 V' (((red _ _).2 ((red _ _).2 u₄.1).1).2.1 _ (.inl u₃.1))
      u₃.2.2.2.2.2.2.1
    obtain ⟨α, hAlphaProp, rfl, hAlphaAux⟩ := (p1 M _ V x F l a₂).2.2 _ V' _ x' F' mv a₃
    have s₂ := (p2 _ _ ((nb P hTarget).2 _ V v₂ 1 hVAux).1).1 M _ _ _ a₂
    have q := (hConst8 p e o (by omega) M _ Λ P hTarget _ P v₁ 1 _ _ V v₂ 1 x F l ρ u₁ (a₁ M) hVAux a₂).1 _ (cl U _ hGAux)
    simp only [inv_one, Matrix.one_mul, mul_one] at q s₂ hAlphaProp
    obtain ⟨δ, hDeltaProp, hDeltaAux⟩ := hMono D _ F x s₂ Λ M U _ hGAux (q fun Z w l d => d.2.mono fun z a =>
      hSubsetOrbit _ ((hTransforms D _ U t _ Λ _ (adaptedChart_of_weight_data B G A)).1 ⟨_, activeKeys_smul l z, a⟩))
    have s₃ := frame_isogeny_translate s₂ hAlphaProp.1 hAlphaAux
    obtain ⟨one_le_I_two, hTransport, -⟩ := map_arithmeticAction2 D D _ U _ (hom_of_projective_height (isogeny_trans hAlphaProp.1 (height_of_mem_congruence hDeltaProp))) hGAux
    obtain ⟨ε, hEpsProp, z, hzMem2, hzEq⟩ := ((hConst8 p e o (by omega) M _ Λ Q Δ _ V' v₃ g₃ _ F' Z hkProp g₄ _ _ l ρ u₃ a₃ u₄ (a₄ M)).1 _ (cl _ _ one_le_I_two)
      (fun W w l' t => (hQuotient D _ F' _ s₃ Λ _ (inv_mem_and_mul_inv e.hH.1 u₃.2.2.2.2.1).1 (automorphism_of_two_frames s₃ ((p2 _ _ ((nb Q Δ).2 _ V' v₃ g₃ u₃).1).1
        M _ _ _ a₃)).2 W w l' t).mono fun z ⟨W, c, d⟩ => hSubsetOrbit _ (hTransport.le ((hDeltaAux ⟨W, c, product_coeff_translate d (admissible_inv hAlphaProp.1) (by
          rw [← hAlphaAux, Matrix.mul_assoc, ← K.rat_cast_int_matrix_mulVec, admissible_mul_inv hAlphaProp.1, K.rat_cast_single_one, Matrix.mul_one])⟩).imp fun z a => ⟨a.1,
            (rational_action_mul _ _ z).trans (by rw [mulVec_castInt_eq, a.2, ← rational_action_mul, admissible_mul_inv hAlphaProp.1, rational_action_one])⟩))) 0 (fun _ => Z.y)
      (fun _ a => (a rfl).elim) ⟨by simp [ad_zero], .of_forall fun z => by
        rw [smul_zero]; exact (p2 _ _ ((nb Q Δ).2 _ Z hkProp g₄ u₄).1).1 M _ _ _ (a₄ M)⟩).self_of_nhds
    obtain ⟨z, hzMem, rfl⟩ := hTransport.ge hzMem2
    exact ⟨z, hzMem, _, mul_mem_diagonalEqualizer_of_congruence fact_prime hAlphaProp hEpsProp hDeltaProp, by rw [hzEq, mul_assoc, rational_action_mul, mulVec_castInt_eq]; rfl⟩
  have hkAux := gen_inv_mul h3 k.1
  refine ⟨x, x1, ω, _, Z.E * ratMatrixToComplex β₀, levelSet_mul_mem (levelSet_inv_mem h3 k) (padic_mem_levelSet_of_pPower hOmegaProp.1 (eqv_of_congr three_pos (congruentMod_iff_entry_bounds.2 fun q => by
    rw [adelic_map_one]; exact (congruentMod_iff_entry_bounds.1 hOmegaProp.2 q).trans (congruentMod_iff_entry_bounds.1 k.2.1 q)))), hConstructionAux, ⟨β₀, hOmegaProp.1, hBetaProp, by
      rw [inv_eq_right_inv (B := auxWidth p β₀⁻¹ * Z.a) (by rw [mul_assoc, ← mul_assoc (auxWidth p β₀), padic_mul_inv_of_admissible hOmegaProp.1, one_mul, hkAux]),
        ← mul_assoc, padic_mul_inv_of_admissible hOmegaProp.1, one_mul], rfl⟩, fun M l => ⟨(hLevelWitness M l).1, fun E hE => ?_⟩⟩
  obtain ⟨⟨hOmegaLevel, -⟩, β, hBetaLower, hBetaRelation⟩ := hLevelWitness M l
  have hActionProp := EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (mem_principalCongruence_iff.1 hOmegaLevel).1 x1.1
  generalize act2 (ω M) x = z at hBetaRelation hActionProp
  rw [← hrMulEq] at hE
  have t1 := Nat.le_mul_of_pos_right r a.succ_pos
  have t2 := (Nat.le_mul_of_pos_left _ c0).trans r1
  have hPowLePow : ∀ i j, i ≤ (N + 1) * j → p ^ i ≤ (r * (a + 1)) ^ j := fun i j h =>
    (Nat.pow_le_pow_right fact_prime.pos h).trans ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (t2.trans t1) j))
  have hPowLeE := fun i h => (Nat.pow_le_pow_right (i := i) (hrPos.trans_le t1) h).trans hE
  have e1 := (hPowLePow (2 * N + 2 * N) 4 (by omega)).trans (hPowLeE 4 (by omega))
  have e2 : (2 * (a + 1) : ℝ) ≤ E := by
    exact_mod_cast (Nat.mul_le_mul_right _ ((fact_prime.two_le.trans (Nat.le_self_pow N.succ_ne_zero p)).trans t2)).trans
      ((pow_one _).symm.trans_le (hPowLeE 1 (by omega)))
  have hScaledMulLe : ∀ i m : ℕ, i ≤ p ^ (2 * (2 * N) * D.n ^ 2) → (m / E * i : ℝ) ≤ m / (r ^ 2 * p ^ (n * (2 * N + 1))) := fun i m h => by
    rw [le_div_iff₀ (by positivity), mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_of_le_one_right m.cast_nonneg (div_le_one_of_le₀ ?_ E.cast_nonneg)
    exact_mod_cast (Nat.mul_le_mul (h.trans (hPowLePow _ (4 * D.n ^ 2) (by nlinarith))) (Nat.mul_le_mul (Nat.pow_le_pow_left t1 2)
      (hPowLePow _ (2 * n) (by nlinarith)))).trans (by rw [← pow_add, ← pow_add]; exact hPowLeE _ (by omega))
  have a0 := a.cast_nonneg (α := ℝ)
  refine ⟨fun κ m f F or => ?_, fun κ m f F or => ?_⟩
  · obtain ⟨α, a1, a2, a3, hAlphaFinal⟩ := mv
    obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ P Q hTarget Δ r _ a P V V' Z v₁ v₂ v₃ hkProp 1 1 g₃ g₄ _ _ _ _ l hrPos hb u₁ hVAux u₃ u₄
      ⟨α⁻¹, admissible_inv a1, by rw [a2, ← rational_action_mul, admissible_inv_mul a1, rational_action_one], by rw [a3, ← mul_assoc, padic_inv_mul_of_admissible a1, one_mul], by
        rw [← hAlphaFinal, Matrix.mul_assoc, ← K.rat_cast_int_matrix_mulVec, admissible_mul_inv a1, K.rat_cast_single_one, Matrix.mul_one]⟩
      (fun i j => by rw [inv_one, one_mul]; exact (hPairFinal i j).1) (a₁ M) (a₄ M) κ f m F or
    refine valuation_bound_of_inverse_translates l c1 hBetaLower (by rw [one_mul, hkAux]) e1 hActionProp ((hBetaRelation ▸ c2 :).trans (Real.rpow_le_rpow_of_exponent_le p1'.le ?_))
    have := hScaledMulLe 1 m (pow_pos fact_prime.pos _)
    rw [Nat.cast_one, mul_one] at this
    nlinarith [κ.cast_nonneg (α := ℝ)]
  have hBetaInvMem : β⁻¹ ∈ diagonalEqualizer D (2 * N) M Z.a⁻¹ := ⟨admissible_inv hBetaLower.1, congruentMod_iff_entry_bounds.2 fun q => entry_bound_inv_sub (congruentMod_iff_entry_bounds.1 hBetaLower.2 q) (norm_nonneg _)
    (padic_inv_mul_of_admissible hBetaLower.1) (gen_mul_inv h3 k.1) (densityProperty_complexify_of_height fact_prime (admissible_inv hBetaLower.1)) (K.entry_bound_one_of_mem_levelSet (levelSet_inv_mem h3 k))⟩
  obtain ⟨i, Ψ, i0, one_le_I_two, hPsiAux, hPsiFinal⟩ := pr D C p e.v _ a M κ f _ l hb F ⟨_, hBetaInvMem⟩
  obtain ⟨β', c1, c2⟩ := ho p e o (by omega) M _ _ Λ Q P Δ hTarget r _ a Z V' V P hkProp v₃ v₂ v₁ g₄ g₃ 1 1 _ _ _ _ l hrPos hb u₄ u₃ hVAux u₁ mv
    (fun i j => by rw [mul_one]; exact (hPairFinal i j).2) (a₄ M) (a₁ M) _ Ψ m hPsiAux (((hPsiFinal _ (hBetaRelation ▸ hBetaLower.1.2.1.2 z hActionProp)).1 _ hBetaInvMem).2 m (by
      rwa [hBetaRelation, ← rational_action_mul, admissible_inv_mul hBetaLower.1, rational_action_one]))
  obtain ⟨β'', d1, d2⟩ := (hPsiFinal (translateWitt β' P.y) (c1.1.2.1.2 _ hGAux.1)).2
  refine valuation_bound_of_inverse_translates l d1 c1 (by rw [inv_one, mul_one, hkAux]) e1 hGAux.1 (le_of_pow_le_pow_left₀ i0.ne' (by positivity)
    ((d2.trans (mul_le_mul_of_nonneg_left c2 (by positivity))).trans ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  push_cast
  nlinarith [hScaledMulLe i m one_le_I_two, mul_le_mul_of_nonneg_right e2 (mul_nonneg κ.cast_nonneg i.cast_nonneg)]

end PureShimura2.TangentSymplecticCorrespondence.Q
