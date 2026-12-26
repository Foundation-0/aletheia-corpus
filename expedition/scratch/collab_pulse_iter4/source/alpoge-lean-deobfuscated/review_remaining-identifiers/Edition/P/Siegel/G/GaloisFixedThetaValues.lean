/- Reading edition
Shows certain theta values are fixed by a field automorphism when valuations are close to
one, and assembles these local facts into the main Galois invariance statement.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas
import P.Siegel.V.ValuationBoundsForThetaSchemes
import P.Siegel.I.IntegralHullHeightBounds
import P.Siegel.T.ThetaTranslationOperatorBasics
set_option autoImplicit false

noncomputable section
namespace Siegel2.IsKeyConsistent
open Matrix Complex Siegel2.uniformHeightOrSubspace Siegel2.ValuationGaloisDescent Siegel2.FrobeniusProjectiveFiltration
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : AuxVar2 g → L}

theorem eq_of_valuation_close2 (l : ℕ) (hl : Odd l) (S : Scheme2 (2 * l) ζ u) (H : arithmeticSubgroup (2 * l) u) (hVOne4 : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : HasExactLevel l ζ)
    (G : Good v l u) {A : MatrixFamily g ℤ} (hA : CongruentMod 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : AuxVar2 g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using hVOne4 2 two_ne_zero
  have relativeMass : l ≠ 0 := hl.pos.ne'
  have c := congruent_of_theta_values_close v l hl S H h2 (hVOne4 l relativeMass) P G (CongruenceAndGaloisLifting.matrix_congr_refl 32 1) hA (valuation_eq_one_of_root_of_unity v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have hCoprime : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => hCoprime.mul_dvd (hA i j) (CongruenceAndGaloisLifting.matrix_congr_symm c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * toFamily2 (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, apply_add_four_mul_smul S, toFamily2, toFamily2, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := valuation_le_one_and_exists_unit v S H (Int.natCast_ne_zero.2 relativeMass) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, char_eq_of_congr S (b := 32 * l * toFamily2 (of B *ᵥ a) a)
    (2 * toFamily2 (of B *ᵥ a) m + 2 * toFamily2 (of B *ᵥ m) a + 4 * l * toFamily2 (of B *ᵥ m) m) (by
      simp only [toFamily2, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, root_of_unity_eq_one_of_valuation_sub_lt v (hVOne4 (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', char_pow_eq_one S, one_pow, one_mul]) x, one_mul]

theorem val_eq_one_of_mul_eq_one {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem galois_fixes_truncated_values (theta_values_galois_transform : GaloisConjugationStatement) (sys : AdaptedProfileScheme) {M l : ℕ} (lv : logT g M) (hl : Odd l) (hVOne4 : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : LayeredIndex g M} {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (h0 : thetaConstantAtLevel M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = intToComplex (2 * l) k)
    (hu : ∀ a, j (u a) = modular_uniform_below_budget l c₀ τ a) {x : LayeredIndex g M → L} (hx : ∀ c, j (x c) = valueRatio M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (LayeredIndex g M)} (q : IsCharacteristicCover T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : AuxVar2 g) : σ (u a) = u a := by
  have relativeMass := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 relativeMass.ne'
  have hMNe : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := theta_values_galois_transform g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have hPos : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ hPos (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine eq_of_valuation_close2 (ζ := ζ) v l hl (scheme_of_injective_map j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) hVOne4 (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (CongruenceAndGaloisLifting.matrix_congr_of_dvd (mul_dvd_mul_left 2 lv.1)
      (CongruenceAndGaloisLifting.matrix_congr_trans (CongruenceAndGaloisLifting.matrix_congr_symm (mk.action_entry_compatible _ _ hPos (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, modular_uniform_below_budget, div_eq_inv_mul] using scheme_const_mul S.1 (thetaConstantAtLevel M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := GaloisActionOnDomainPoints.exists_int_of_ex_eq_one ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, modular_uniform_below_budget, valueRatio, hShiftIndep2, thetaConstantAtLevel]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← GaloisActionOnDomainPoints.ex_int_mul2]
    exact (congrArg ex (by push_cast; field_simp)).trans (GaloisActionOnDomainPoints.ex_intCast k)
end

theorem galois_fixed_theta_assembly (theta_values_galois_transform : GaloisConjugationStatement) (sys : AdaptedProfileScheme) (hsu : BoundedGeneratorsOfTorsionField) (aut : F.domainAutomorphismProperties) : AuxiliaryVanishing := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O hOk hOrd hO ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, hsu⟩ := hsu g M m n lv.1 M0
  obtain ⟨hLoc, hTwo, -⟩ := hsu L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (baseKernel T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (baseKernel T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[baseKernel T] L, ∃ σ : L ≃ₐ[baseKernel T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have hTMem : ∀ i, T i ∈ baseKernel T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[baseKernel T] L, ∀ a ∈ baseKernel T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have hAutStable : ∀ σ : L ≃ₐ[baseKernel T] L, ∀ a ∈ integralClosureSubring T, σ a ∈ integralClosureSubring T := fun σ a => rational_hull_map (σ : L →+* L) fun i => fx σ _ (hTMem i)
  obtain ⟨v, hValComap⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[baseKernel T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ integralClosureSubring T, v a ≤ 1 := fun a h => (hValComap a).trans_le ((O.valuation_le_one_iff _).2 (mem_rational_hull_iff.1 (hAutStable σ₂ a h) O hOk hOrd))
  have hDivMem : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ integralHull T → a ∈ integralClosureSubring T := fun k a hK6 h => by
    have := mul_mem (rat_mem_rational_hull T (k : ℚ)⁻¹) (rational_hull_of_integral h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hK6)] at this
  have hVOne4 : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k hK6 => val_eq_one_of_mul_eq_one v (valuation_natCast_le_one18 v k) (le _ (rat_mem_rational_hull T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hK6), map_one])
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => hDivMem N _ D.mod.pos.ne' (D.mod.hs i).1
  have hK6 : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have hUMem : ∀ a, G.U a ∈ integralClosureSubring T ∧ G.U' a ∈ integralClosureSubring T := fun a =>
    ⟨hDivMem _ _ hK6 (by push_cast; exact (hTwo a).1), hDivMem _ _ hK6 (by push_cast; exact (hTwo a).2)⟩
  have w : v (T 0 * intPolyEval T J) = 1 := (hValComap _).trans ((congrArg _ (fx _ _ (mul_mem (hTMem 0) (aeval_mem (baseKernel T) hTMem J)))).trans hO)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ integralClosureSubring T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (hAutStable σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← hValComap]; exact e)
  have hXiFixed : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, hb2, k, hk2⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (hXiMem i)
    exact x.ne (val_eq_one_of_mul_eq_one v x.le (le b hb2) (by rw [hk2, map_pow, w, one_pow]))
  have hFieldCountable : Countable (baseKernel T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have hCountable : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (baseKernel T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, hUPrime⟩ : ∃ Q, IsCharacteristicCover Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : LayeredIndex g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        val_eq_one_of_mul_eq_one v (le _ (hXiMem _)) (le _ (mul_mem (hXiMem χ) (prod_mem (t := Q.erase c) fun c _ => hXiMem (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := val_eq_one_of_mul_eq_one v (le _ (hXiMem _)) (le _ (aeval_mem (integralClosureSubring T) hXiMem P))
        (hP ▸ val_eq_one_of_mul_eq_one v (le _ (var_mem_rational_hull T 0)) (le _ (aeval_mem (integralClosureSubring T) (var_mem_rational_hull T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact val_eq_one_of_mul_eq_one v (le _ (hXiMem _)) (le _ (hXiMem _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, hLocA, hLocB, hLocC⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact hXiFixed i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, intToComplex, ← zpow_natCast, ← GaloisActionOnDomainPoints.ex_int_mul2, ← GaloisActionOnDomainPoints.ex_intCast k]
      congr 1; push_cast; field_simp; ring)
    have r1 := valuation_eq_one_of_root_of_unity v n0 r
    have hZetaNe : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq hZetaNe).1 (root_of_unity_eq_one_of_valuation_sub_lt v (hVOne4 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one hZetaNe, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (rational_hull_of_integral (hLoc k))
  · exact galois_fixes_truncated_values v theta_values_galois_transform sys lv hl hVOne4 G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (hLocC c).1) hLocB hs (hXiFixed _) (fun _ => hXiFixed _)
      (fun a => le _ (hUMem a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (hUMem a).1) a
  · exact galois_fixes_truncated_values v theta_values_galois_transform sys lv hl hVOne4 G.j a2 hLocA ok.root (fun a => (ok.sys a).2) (fun c => (hLocC c).2) hLocB hs (hXiFixed _) (fun _ => hXiFixed _)
      (fun a => le _ (hUMem a).2) q hUPrime (fun a => lt _ (.inr ⟨a, rfl⟩) (hUMem a).2) a

end Siegel2.IsKeyConsistent
