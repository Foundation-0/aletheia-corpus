/- Reading edition
Shows the identity matrix meets the level condition, that a Galois automorphism close to
the identity on truncated theta values fixes them, and assembles these into a rigidity
statement.
-/

import P.MixedShimura.R.RankStructureAndGaloisThetaTwists
import P.Siegel.G.GaloisFixedThetaValues
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Siegel2 Siegel2.ValuationGaloisDescent Siegel2.FrobeniusProjectiveFiltration MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 intToComplex)
open Siegel2.IsKeyConsistent (val_eq_one_of_mul_eq_one)
variable {g r M : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
theorem exists_valuationSubring_extending (j : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ a, v a ≤ 1 → j a ∈ O ∧ (O.valuation (j a) = 1 ↔ v a = 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp v.valuationSubring.subtype)
  exact ⟨O, fun a b => ⟨h ⟨a, b⟩, (O.valuation_eq_one_iff ⟨_, h ⟨a, b⟩⟩).symm.trans
    ((isUnit_map_iff ((j.comp v.valuationSubring.subtype).codRestrict O.toSubring h) ⟨a, b⟩).trans
      ((v.valuationSubring.valuation_eq_one_iff ⟨a, b⟩).trans v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm))⟩⟩

theorem identity_satisfies_level (l : ℕ) : adjointProjector l (1 : MatrixFamily (g + r) ℤ) :=
  ⟨(submatrix_one _ indexEmbed_injective).symm.subst
    (motive := (CongruentMod 32 · 1)) (CongruenceAndGaloisLifting.matrix_congr_refl _ _), by rw [transpose_one, one_mul, mul_one]; exact CongruenceAndGaloisLifting.matrix_congr_refl _ _,
    fun j => ⟨funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], fun i =>
      ⟨0, one_apply_ne ((e3 g r).injective.ne (a₂ := .inr (.inr j)) (by simp))⟩⟩⟩

theorem galois_fixes_truncated_values (theta_values_galois_transform : GaloisThetaActionStatement) (theta_congruence_up_to_sign : ThetaCongruenceRigidityStatement) {l : ℕ} (lw : Lw g M) (M0 : 0 < M) (hl : Odd l) (hVOne4 : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (j : L →+* ℂ) {c₀ : LayeredIndex g M} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) {u : AuxVar2 (g + r) → L}
    (hu : ∀ a, j (u a) = hom_isSaturated_mono l c₀ T a) {x : PreservesUpper g r M → L} (hx : ∀ c, j (x c) = F.embed2 (MixedShimura2.co M) (none, c₀) T c) {σ : L → L}
    {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (s1 : s (Special2.seq2 M) = Special2.seq2 M) (s2 : s (intToComplex (2 * l) 1) = intToComplex (2 * l) 1)
    (f : ∀ c, σ (x c) = x c) (b : ∀ c, v (x c) ≤ 1) {Q : Finset (PreservesUpper g r M)} (q : isCoveringSet Q) (t : ∀ c ∈ Q, v (x c) = 1)
    (e : ∀ a, BoundedWittIndex l a → v (σ (u a) - u a) < 1) (a : AuxVar2 (g + r)) (ha : BoundedWittIndex l a) : σ (u a) = u a := by
  have hLPos := hl.pos
  obtain ⟨O, hO⟩ := exists_valuationSubring_extending v j
  obtain ⟨A, -, k, hk⟩ := theta_values_galois_transform g r M lw s c₀ T hT T hT h0 s1 fun c => by rw [← hx, hs, f]
  obtain ⟨p, hk⟩ := hk l _ (by positivity) dvd_rfl
  obtain ⟨d, hd⟩ := lw.1
  have z : (Special2.seq2 M ^ k) ^ (M * l) ^ 3 = 1 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← pow_mul, Special2.seq2, ex_pow, hd]
    exact (congrArg ex (by push_cast; field_simp; ring)).trans (GaloisActionOnDomainPoints.ex_intCast (8 * k * d * l ^ 3))
  have y := hVOne4 (M * l) (by positivity)
  have := (theta_congruence_up_to_sign g r M l c₀ lw.1 hl T hT _ O 1 _ (by simpa using (hO _ y.le).2.2 y) (valuation_eq_one_of_root_of_unity _ (by positivity) z)
    ⟨fun c => hx c ▸ (hO _ (b c)).1, Q, q, fun c h => hx c ▸ (hO _ (b c)).2.2 (t c h)⟩ (identity_satisfies_level l) (p s2) fun a h => by
      have := hO _ (e a h).le
      rw [one_mulVec, ← hk, ← hu, hs, Valuation.map_sub_swap, ← map_sub]
      exact ((O.valuation_le_one_iff _).2 this.1).lt_of_ne fun x => (e a h).ne (this.2.1 x)).2 ⟨3, z⟩ a ha
  rw [one_mulVec, ← hk, ← hu, hs] at this
  exact (j.injective this).symm
end

theorem galois_rigidity_of_inputs (theta_values_galois_transform : GaloisThetaActionStatement) (theta_congruence_up_to_sign : ThetaCongruenceRigidityStatement) (hsu : ThetaFieldIntegralityStatement) (aut : F.domainAutomorphismProperties) : ThetaFieldSeparationStatement := by
  intro g r M m n lw L _ _ _ I c₀ _ t S X Z T ξ ev N _ Y J 𝒮 Γ ρ G l D C hl ok O hOneLeIOne hThreeLePow hOneLeCo ι ι' ne
  have M0 : 0 < M := (lw.2.1 g (.inl rfl)).elim fun _ h => h.elim fun _ h => h.1.grading_rep.1
  obtain ⟨c, hsu⟩ := hsu g r M m n lw
  obtain ⟨hTraceBounds, topGram, -⟩ := hsu L I c₀ _ t S X Z T ξ ev N G l D hl ok
  have al : Algebra.IsAlgebraic (baseKernel T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (baseKernel T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K l T ξ →ₐ[baseKernel T] L, ∃ σ : L ≃ₐ[baseKernel T] L, ∀ b : G.K l T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have hTMem : ∀ i, T i ∈ baseKernel T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[baseKernel T] L, ∀ a ∈ baseKernel T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have hAutStable : ∀ σ : L ≃ₐ[baseKernel T] L, ∀ a ∈ integralClosureSubring T, σ a ∈ integralClosureSubring T := fun σ a => rational_hull_map (σ : L →+* L) fun i => fx σ _ (hTMem i)
  obtain ⟨v, hValComap⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[baseKernel T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ integralClosureSubring T, v a ≤ 1 := fun a h => (hValComap a).trans_le ((O.valuation_le_one_iff _).2 (mem_rational_hull_iff.1 (hAutStable σ₂ a h) O hOneLeIOne hThreeLePow))
  have hDivMem : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ integralHull T → a ∈ integralClosureSubring T := fun k a hK6 h => by
    have := mul_mem (rat_mem_rational_hull T (k : ℚ)⁻¹) (rational_hull_of_integral h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hK6)] at this
  have hVOne4 : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k hK6 => val_eq_one_of_mul_eq_one v (valuation_natCast_le_one18 v k) (le _ (rat_mem_rational_hull T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hK6), map_one])
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => hDivMem N _ D.mod.pos.ne' (D.mod.hs i).1
  have hK6 : (2 * N) ^ X ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero D.mod.pos.ne')
  have hScaledMem : ∀ a, BoundedWittIndex l a → T 0 ^ X ^ c * G.U l a ∈ integralClosureSubring T ∧ T 0 ^ X ^ c * G.U' l a ∈ integralClosureSubring T := fun a h =>
    ⟨hDivMem _ _ hK6 (by rw [← mul_assoc]; push_cast; exact (topGram a h _ (.inr le_rfl)).1),
      hDivMem _ _ hK6 (by rw [← mul_assoc]; push_cast; exact (topGram a h _ (.inr le_rfl)).2)⟩
  have w : v (T 0 * intPolyEval T J) = 1 := (hValComap _).trans ((congrArg _ (fx _ _ (mul_mem (hTMem 0) (aeval_mem (baseKernel T) hTMem J)))).trans hOneLeCo)
  have hValEqOne := val_eq_one_of_mul_eq_one v (le _ (var_mem_rational_hull T 0)) (le _ (aeval_mem (integralClosureSubring T) (var_mem_rational_hull T) J)) w
  by_contra! H
  have lt : ∀ e : ℕ, ∀ a ∈ Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | BoundedWittIndex l a} ∪ G.U' l '' {a | BoundedWittIndex l a},
      T 0 ^ e * a ∈ integralClosureSubring T → v (σ a - a) < 1 := fun e a h b => by
    have := (le _ (sub_mem (hAutStable σ _ b) b)).lt_of_ne fun x => H ⟨T 0 ^ e * a, mul_mem (pow_mem
      (IntermediateField.algebraMap_mem _ (⟨T 0, hTMem 0⟩ : baseKernel T)) e) (IntermediateField.subset_adjoin _ _ h)⟩ b (by
        rw [← h1, ← h2, ← hσ, ← map_sub, ← hValComap]; exact x)
    rwa [map_mul, map_pow, fx σ _ (hTMem 0), ← mul_sub, map_mul, map_pow, hValEqOne, one_pow, one_mul] at this
  have hXiFixed : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, hSepMem, k, hSepFinal⟩ := C.sep σ i e
    have x := lt 0 _ (.inl (.inl (.inl ⟨i, rfl⟩))) (mul_mem (pow_mem (var_mem_rational_hull T 0) 0) (hXiMem i))
    exact x.ne (val_eq_one_of_mul_eq_one v x.le (le b hSepMem) (by rw [hSepFinal, map_pow, w, one_pow]))
  have hFieldCountable : Countable (baseKernel T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have hCountable : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (baseKernel T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, hRightVal⟩ : ∃ Q, isCoveringSet Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : PreservesUpper g r M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        val_eq_one_of_mul_eq_one v (le _ (hXiMem _)) (le _ (mul_mem (hXiMem χ) (prod_mem (t := Q.erase c) fun c _ => hXiMem (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := val_eq_one_of_mul_eq_one v (le _ (hXiMem _)) (le _ (aeval_mem (integralClosureSubring T) hXiMem P)) (hP ▸ hValEqOne)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact val_eq_one_of_mul_eq_one v (le _ (hXiMem _)) (le _ (hXiMem _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨⟨a1, a2, a3, hOkBound, hOkSep, hOkVal⟩, ok⟩ := ok
  obtain ⟨hZetaSpec, hZetaRoot⟩ := ok l hl
  have hZetaFixed : ∀ k, σ (G.ζ l k) = G.ζ l k := fun k => by
    have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ l k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, hZetaSpec, map_one, intToComplex, ← zpow_natCast, ← GaloisActionOnDomainPoints.ex_int_mul2, ← GaloisActionOnDomainPoints.ex_intCast k]
      congr 1; push_cast; field_simp; ring)
    have r1 := valuation_eq_one_of_root_of_unity v n0 r
    have hZetaNe : G.ζ l k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq hZetaNe).1 (root_of_unity_eq_one_of_valuation_sub_lt v (hVOne4 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one hZetaNe, map_div₀, r1, div_one]
    exact lt 0 _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mul_mem (pow_mem (var_mem_rational_hull T 0) 0) (rational_hull_of_integral (hTraceBounds k)))
  have s1 : s (Special2.seq2 M) = Special2.seq2 M := hOkSep ▸ (hs _).trans (congrArg G.j (hXiFixed _))
  have s2 : s (intToComplex (2 * l) 1) = intToComplex (2 * l) 1 := hZetaSpec 1 ▸ (hs _).trans (congrArg G.j (hZetaFixed 1))
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  exacts [hXiFixed i, hZetaFixed k, galois_fixes_truncated_values v theta_values_galois_transform theta_congruence_up_to_sign lw M0 hl hVOne4 G.j a1 a3 (fun a => (hZetaRoot a).1) (fun c => (hOkVal c).1) hs s1 s2 (fun _ => hXiFixed _)
      (fun _ => le _ (hXiMem _)) q u1 (fun a h => lt _ _ (.inl (.inr ⟨a, h, rfl⟩)) (hScaledMem a h).1) a h,
    galois_fixes_truncated_values v theta_values_galois_transform theta_congruence_up_to_sign lw M0 hl hVOne4 G.j a2 hOkBound (fun a => (hZetaRoot a).2) (fun c => (hOkVal c).2) hs s1 s2 (fun _ => hXiFixed _)
      (fun _ => le _ (hXiMem _)) q hRightVal (fun a h => lt _ _ (.inr ⟨a, h, rfl⟩) (hScaledMem a h).2) a h]

end MixedShimura2.IsKeyConsistent
