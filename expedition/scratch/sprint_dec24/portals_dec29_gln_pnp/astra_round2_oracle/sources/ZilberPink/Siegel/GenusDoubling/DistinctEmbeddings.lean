import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.GaloisConjugation.Basic
import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.LargestNull
import ZilberPink.Siegel.AuxiliaryFunction.Basic
import ZilberPink.Siegel.GaloisAction.Basic
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelGenusDoubling
open Matrix Complex SiegelZilberPink.SiegelHeightBound SiegelZilberPink.ThetaNullArithmetic SiegelZilberPink.ScaleAuxiliaryFunction
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : SymplecticIntVec g → L}

theorem mul_apply_eq_of_valuation_sub_lt_one (l : ℕ) (hl : Odd l) (S : Sys (2 * l) ζ u) (H : NullNonzeroInEachClass (2 * l) u) (vn : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : Prim l ζ)
    (G : Good v l u) {A : Mat g ℤ} (hA : Cong 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : SymplecticIntVec g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using vn 2 two_ne_zero
  have l0 : l ≠ 0 := hl.pos.ne'
  have c := cong_of_valuation_sub_lt_one v l hl S H h2 (vn l l0) P G (P1.cong_refl 32 1) hA (v_root v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have cop : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => cop.mul_dvd (hA i j) (P1.cong_symm c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * sp (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, sys_add_even_period S, sp, sp, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := good_all v S H (Int.natCast_ne_zero.2 l0) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, zeta_congr_of_period S (b := 32 * l * sp (of B *ᵥ a) a)
    (2 * sp (of B *ᵥ a) m + 2 * sp (of B *ᵥ m) a + 4 * l * sp (of B *ᵥ m) m) (by
      simp only [sp, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, root_one v (vn (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', zpow_one S, one_pow, one_mul]) x, one_mul]

theorem v_left {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem map_eq_of_valuation_sub_lt_one (smk : MarkingOfThetaConjugate) (sys : SiegelNullsSystem) {M l : ℕ} (lv : IsGoodLevelWithMarking g M) (hl : Odd l) (vn : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : LevelCharacteristic g M} {τ : Pt g} (hτ : τ ∈ siegel g) (h0 : thetaNull₂ M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = zC (2 * l) k)
    (hu : ∀ a, j (u a) = un l c₀ τ a) {x : LevelCharacteristic g M → L} (hx : ∀ c, j (x c) = ratio M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (LevelCharacteristic g M)} (q : Qtr T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : SymplecticIntVec g) : σ (u a) = u a := by
  have l0 := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 l0.ne'
  have Mc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := smk g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have N0 : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ N0 (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine mul_apply_eq_of_valuation_sub_lt_one (ζ := ζ) v l hl (sys_comap j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) vn (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (P1.cong_dvd (mul_dvd_mul_left 2 lv.1)
      (P1.cong_trans (P1.cong_symm (mk.coh _ _ N0 (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, un, div_eq_inv_mul] using sys_smul S.1 (thetaNull₂ M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := ThetaGaloisAction.ex_eq_one ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, un, ratio, uC, thetaNull₂]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← ThetaGaloisAction.ex_zpow]
    exact (congrArg ex (by push_cast; field_simp)).trans (ThetaGaloisAction.ex_int k)
end

theorem autFixesOfCongruent_of (smk : MarkingOfThetaConjugate) (sys : SiegelNullsSystem) (hsu : ThetaSystemHouseBound) (aut : F.ComplexAutomorphismExtension₂) : AutFixesOfCongruent := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O o1 o2 o3 ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, hsu⟩ := hsu g M m n lv.1 M0
  obtain ⟨z1, z2, -⟩ := hsu L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (K0 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (K0 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[K0 T] L, ∃ σ : L ≃ₐ[K0 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have mT : ∀ i, T i ∈ K0 T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[K0 T] L, ∀ a ∈ K0 T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have mq : ∀ σ : L ≃ₐ[K0 T] L, ∀ a ∈ IntegralClosureRat T, σ a ∈ IntegralClosureRat T := fun σ a => map_mem_integralClosureRat (σ : L →+* L) fun i => fx σ _ (mT i)
  obtain ⟨v, hv⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[K0 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ IntegralClosureRat T, v a ≤ 1 := fun a h => (hv a).trans_le ((O.valuation_le_one_iff _).2 (mem_integralClosureRat.1 (mq σ₂ a h) O o1 o2))
  have dv : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ AZ T → a ∈ IntegralClosureRat T := fun k a k0 h => by
    have := mul_mem (ratCast_mem_integralClosureRat T (k : ℚ)⁻¹) (mem_AQ_of_mem_AZ h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k0)] at this
  have vn : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k k0 => v_left v (v_nat v k) (le _ (ratCast_mem_integralClosureRat T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 k0), map_one])
  have aξ : ∀ i, ξ i ∈ IntegralClosureRat T := fun i => dv N _ D.mod.pos.ne' (D.mod.hs i).1
  have k0 : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have aU : ∀ a, G.U a ∈ IntegralClosureRat T ∧ G.U' a ∈ IntegralClosureRat T := fun a =>
    ⟨dv _ _ k0 (by push_cast; exact (z2 a).1), dv _ _ k0 (by push_cast; exact (z2 a).2)⟩
  have w : v (T 0 * intPolyEval T J) = 1 := (hv _).trans ((congrArg _ (fx _ _ (mul_mem (mT 0) (aeval_mem (K0 T) mT J)))).trans o3)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ IntegralClosureRat T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (mq σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← hv]; exact e)
  have fξ : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, b1, k, b2⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (aξ i)
    exact x.ne (v_left v x.le (le b b1) (by rw [b2, map_pow, w, one_pow]))
  have cK : Countable (K0 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have cL : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (K0 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, u2⟩ : ∃ Q, Qtr Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : LevelCharacteristic g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        v_left v (le _ (aξ _)) (le _ (mul_mem (aξ χ) (prod_mem (t := Q.erase c) fun c _ => aξ (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := v_left v (le _ (aξ _)) (le _ (aeval_mem (IntegralClosureRat T) aξ P))
        (hP ▸ v_left v (le _ (apply_mem_integralClosureRat T 0)) (le _ (aeval_mem (IntegralClosureRat T) (apply_mem_integralClosureRat T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact v_left v (le _ (aξ _)) (le _ (aξ _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact fξ i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, zC, ← zpow_natCast, ← ThetaGaloisAction.ex_zpow, ← ThetaGaloisAction.ex_int k]
      congr 1; push_cast; field_simp; ring)
    have r1 := v_root v n0 r
    have r0 : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq r0).1 (root_one v (vn _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one r0, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mem_AQ_of_mem_AZ (z1 k))
  · exact map_eq_of_valuation_sub_lt_one v smk sys lv hl vn G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (a6 c).1) a5 hs (fξ _) (fun _ => fξ _)
      (fun a => le _ (aU a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (aU a).1) a
  · exact map_eq_of_valuation_sub_lt_one v smk sys lv hl vn G.j a2 a4 ok.root (fun a => (ok.sys a).2) (fun c => (a6 c).2) a5 hs (fξ _) (fun _ => fξ _)
      (fun a => le _ (aU a).2) q u2 (fun a => lt _ (.inr ⟨a, rfl⟩) (aU a).2) a

end SiegelZilberPink.SiegelGenusDoubling
