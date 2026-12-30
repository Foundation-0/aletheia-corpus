import ZilberPink.Siegel.HeightBound.ArithmeticStatements
import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.LargestNull
import ZilberPink.Siegel.GaloisAction.Action
import ZilberPink.Siegel.GaloisAction.ProjectorTransport

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MarkingGaloisAction
open Matrix Complex SiegelZilberPink.P1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelZilberPink.SiegelHeightBound SiegelZilberPink.ThetaNullArithmetic

theorem galoisTransport_of (l1 : L1) (l4 : L4) (l5 : L5) (l9 : L9) (l11 : SpecialDomainsAdmissible) (c0 : C0) (g2 : MumfordTateComplexityBound.G2) (g3 : MumfordTateComplexityBound.G3)
    (g7 : MumfordTateComplexityBound.G7) : MarkingFixesProjector :=
  fun _ _ _ _ _ _ _ mk h4 a p _ N0 _ _ h => cong_app_of_cong l1 l4 l5 l9 l11 c0 g2 g3 g7 mk h4 a p N0 h

theorem app_mul (y z : MatrixTensorSquare₂ g ℤ) (A : Mat g ℤ) : app (y * z) A = app y (app z A) := by
  ext i j
  exact congrFun (mulVec_mulVec (fun q : SymplecticIndex g × SymplecticIndex g => A q.1 q.2) y z).symm (i, j)
theorem app_AdT (γ : Sp g) (A : Mat g ℤ) : app (AdjointTensor γ) A = γ.1 * A * (γ⁻¹).1 := by
  ext i j
  simp only [app, AdjointTensor, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem app_single (y : MatrixTensorSquare₂ g ℤ) (a b : SymplecticIndex g × SymplecticIndex g) : app y (single b.1 b.2 1) a.1 a.2 = y a b := by
  simp only [app, of_apply]
  rw [Finset.sum_eq_single b (fun q _ h => ?_) (by simp)]
  · simp
  · rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]
theorem dv_sub_of_cong_app {l : ℕ} {y z : MatrixTensorSquare₂ g ℤ} (h : ∀ A, Cong l (app y A) (app z A)) : DvdEntries l (y - z) := fun a b => by
  have := h (single b.1 b.2 1) a.1 a.2
  rwa [Matrix.sub_apply, app_single, app_single] at this

theorem v_dvd (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) :
    O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact le_antisymm (v_nat _ a) (h.ge.trans (mul_le_of_le_one_right' (v_nat _ c)))
theorem sys_and_nz_un_of_nul_ne_zero (sys : SiegelNullsSystem) {M l : ℕ} (l0 : 0 < l) {c₀ : LevelCharacteristic g M} {τ : Pt g} (h : τ ∈ siegel g)
    (n0 : thetaNull₂ M τ c₀ ≠ 0) : Sys (2 * l) (zC (2 * l)) (un l c₀ τ) ∧ NullNonzeroInEachClass (2 * l) (un l c₀ τ) := by
  obtain ⟨S, H⟩ := sys g (2 * l) (by omega) τ h
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at S H
  refine ⟨?_, fun a => (H a).imp fun m hm => div_ne_zero hm n0⟩
  convert sys_smul S (thetaNull₂ M τ c₀)⁻¹ using 2
  rw [un, div_eq_inv_mul]
theorem prim_complexRootsOfUnity {l : ℕ} (l0 : 0 < l) : Prim l (zC (2 * l)) := fun n h => by
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
  refine ((ex_prim l0).zpow_eq_one_iff_dvd n).1 (Eq.trans ?_ h)
  rw [zC, ex, ex, ← exp_int_mul]
  congr 1; push_cast; field_simp; ring
theorem un_smul_eq_ratio {M l : ℕ} (M0 : 0 < M) (l0 : 0 < l) (c₀ c : LevelCharacteristic g M) (τ : Pt g) {e : SymplecticIntVec g}
    (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * e i) : un l c₀ τ ((l : ℤ) • e) = ratio M c₀ τ c := by
  rw [un, ratio, uC_two_mul_eq_th, nul_eq_th₂ M τ c]
  congr 2
  funext i
  have : (4 : ℚ) * ((c i : ℕ) : ℤ) = M * e i := by exact_mod_cast h i
  rw [div_eq_div_iff (by positivity) (by positivity), Pi.smul_apply, smul_eq_mul]
  push_cast at this ⊢
  linear_combination -l * this
theorem un_smul_eq_zC_mul_ratio {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (l0 : 0 < l) {c₀ : LevelCharacteristic g M} {τ : Pt g}
    (S : Sys (2 * l) (zC (2 * l)) (un l c₀ τ)) (e : SymplecticIntVec g) :
    ∃ n c, un l c₀ τ ((l : ℤ) • e) = zC (2 * l) n * ratio M c₀ τ c := by
  obtain ⟨q, rfl⟩ := d
  have lt : ∀ i, (e i % 4).toNat * q < 4 * q := fun i => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := S.per ((l : ℤ) • fun i => e i % 4) fun i => e i / 4
  rw [un_smul_eq_ratio M0 l0 c₀ (fun i => ⟨_, lt i⟩) τ fun i => by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring] at this
  refine ⟨_, _, Eq.trans (congrArg _ (funext fun i => ?_)) this⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(l : ℤ) * Int.emod_add_mul_ediv (e i) 4
theorem good_un_of_mul_prod_ratio_eq_one {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (l0 : 0 < l) {c₀ : LevelCharacteristic g M} {τ : Pt g}
    (S : Sys (2 * l) (zC (2 * l)) (un l c₀ τ)) (O : ValuationSubring ℂ) (h : ∀ c, ratio M c₀ τ c ∈ O)
    {T : Finset (LevelCharacteristic g M)} (q : Qtr T) {χ : ℂ} (hχ : χ ∈ O) (e : χ * ∏ c ∈ T, ratio M c₀ τ c = 1) :
    Good O.valuation l (un l c₀ τ) := fun a => by
  classical
  constructor
  · obtain ⟨n, c, e⟩ := un_smul_eq_zC_mul_ratio M0 d l0 S a
    rw [e, map_mul, v_zeta _ S (by omega), one_mul]
    exact (O.valuation_le_one_iff _).2 (h c)
  · obtain ⟨c, hc, k⟩ := q.2 a
    choose m hm using k
    refine ⟨m, ?_⟩
    rw [show (l : ℤ) • a + (2 * l : ℤ) • m = (l : ℤ) • (a + (2 : ℤ) • m) by module,
      un_smul_eq_ratio M0 l0 c₀ c τ fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hm i]
    rw [← Finset.mul_prod_erase T _ hc, mul_left_comm] at e
    have := congrArg O.valuation e
    rw [map_mul, map_one] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (h c)) (this.ge.trans (mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (mul_mem hχ (prod_mem fun c _ => h c)))))
theorem isAlgebraic_un {M l : ℕ} (M0 : 0 < M) (d : 4 ∣ M) (l0 : 0 < l) {c₀ : LevelCharacteristic g M} {τ : Pt g}
    (S : Sys (2 * l) (zC (2 * l)) (un l c₀ τ)) (h : ∀ c, IsAlgebraic ℚ (ratio M c₀ τ c)) (a : SymplecticIntVec g) :
    IsAlgebraic ℚ (un l c₀ τ a) := by
  have i1 : IsIntegral (integralClosure ℚ ℂ) (2 ^ g * un l c₀ τ a) :=
    integral S (by omega) (integralClosure ℚ ℂ).toSubring (fun m => by
      obtain ⟨n, c, e⟩ := un_smul_eq_zC_mul_ratio M0 d l0 S ((2 : ℤ) • m)
      rw [show (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m by module, e]
      refine IsIntegral.mul (IsIntegral.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (h c).isIntegral
      · have := Int.natAbs_pos.2 (show (2 * l : ℤ) ≠ 0 by omega); positivity
      · rw [zpow_one S]; exact isIntegral_one) a
  have := (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (2 ^ g)⁻¹)).mul (isIntegral_trans (R := ℚ) _ i1)
  rw [map_inv₀, map_pow, map_ofNat, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at this
  exact this.isAlgebraic
theorem apply_eq_self_of_ine_of_pow_eq_one {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : Ine O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1)
    {z : ℂ} (e : z ^ n = 1) : σ z = z := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have vz := v_root O.valuation n0 e
  have z0 : z ≠ 0 := by rintro rfl; simp at vz
  have := h z (IsIntegral.of_pow (R := ℚ) (Nat.pos_of_ne_zero n0) (e ▸ isIntegral_one)).isAlgebraic
    ((O.valuation_le_one_iff _).1 vz.le)
  refine (div_eq_one_iff_eq z0).1 (root_one O.valuation hn (by rw [div_pow, ← map_pow, e, map_one, div_one]) ?_)
  rwa [div_sub_one z0, map_div₀, vz, div_one]

theorem mk1_of (smk : MarkingOfThetaConjugate) (car : MarkingFixesProjector) (c0 : C0) (h4 : GaloisMarkingComposition) (sys : SiegelNullsSystem) : MarkingConjugateProjector := by
  rintro g M m lv I c₀ ⟨T, c₁⟩ τ τ' S X 𝔥 N₀ v l ⟨hτ, hτ', n0, n0', eζ, eu⟩ ⟨q, e1, e2, -⟩ alg a p lp lo
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have l0 := lp.pos
  obtain ⟨S1, H1⟩ := sys_and_nz_un_of_nul_ne_zero sys l0 hτ n0
  obtain ⟨S2, H2⟩ := sys_and_nz_un_of_nul_ne_zero sys l0 hτ' n0'
  simp only [fun c => (eu c).1] at e1
  simp only [fun c => (eu c).2] at e2
  have key : ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → Ine O σ →
      (∀ c, σ (S (I.u c)) = S (I.u' c)) → ∀ γ : Sp g, CongPlusMinusOne 32 γ.1 → Rel (S I.ζ) (un l c₀ τ) (un l c₀ τ') O γ.1 →
      ∃ u, Mark σ τ τ' u ∧ Cong 4 (u 4) 1 ∧ (rd l (u l) = rd l γ.1 ∨ rd l (u l) = -rd l γ.1) := by
    rintro O σ v1 hO ine hσ γ pm ⟨k', rel⟩
    rw [← Nat.cast_mul] at v1
    have vM := v_dvd O (Dvd.intro l rfl) v1
    have v2 : O.valuation 2 = 1 := v_dvd O (a := 2) (Dvd.dvd.trans (by norm_num) d) vM
    have p8 : 0 < 8 * M ^ 2 := by positivity
    have z1 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (ex_prim p8).pow_eq_one
    have vz := v_root O.valuation p8.ne' z1
    obtain ⟨u, mk, cu, k, hk⟩ := smk g M lv σ c₀ τ hτ τ' hτ' n0 (apply_eq_self_of_ine_of_pow_eq_one ine (by
      rw [show ((8 * M ^ 2 : ℕ) : ℂ) = 2 ^ 3 * M ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, vM]
      simp) z1) fun c => by rw [← (eu c).1, ← (eu c).2, hσ]
    have c32 : Cong 32 (u 32) 1 := by
      have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
      exact cong_trans (mk.coh _ _ (by omega) this) (P1.cong_dvd this cu)
    have pN : 0 < 32 * l ^ 2 := by positivity
    have G1 := good_un_of_mul_prod_ratio_eq_one M0 d l0 S1 O (fun c => (eu c).1 ▸ hO _) q (hO _) e1
    have G2 := good_un_of_mul_prod_ratio_eq_one M0 d l0 S2 O (fun c => (eu c).2 ▸ hO _) q (hO _) e2
    have fr := free O.valuation l lo S2 H2 v2 (v_dvd O (Dvd.intro_left M rfl) v1) (prim_complexRootsOfUnity l0) G2
      (.inl (cong_trans (cong_symm (mk.coh _ _ pN (Dvd.intro _ rfl))) c32)) pm
      (κ := ex (1 / (8 * M ^ 2)) ^ k' / ex (1 / (8 * M ^ 2)) ^ k) (by simp only [map_div₀, map_pow, vz]; simp)
      fun x => by
        have h1 := ine _ (isAlgebraic_un M0 d l0 S1 (fun c => (eu c).1 ▸ alg _) x)
          ((O.valuation_le_one_iff _).1 (good_all _ S1 H1 (by omega) v2 G1 x).1)
        have h2 := O.valuation.map_add_lt h1 (rel x)
        rw [hk l _ pN dvd_rfl, eζ, sub_add_sub_cancel] at h2
        have z0 := pow_ne_zero k (ex_ne (1 / (8 * M ^ 2)))
        rwa [← mul_div_cancel₀ (ex (1 / (8 * M ^ 2)) ^ k') z0, mul_assoc, ← mul_sub, map_mul, map_pow, vz,
          one_pow, one_mul] at h2
    have co := P1.cong_iff.1 (mk.coh l _ pN ⟨32 * l, by ring⟩)
    exact ⟨u, mk, cong_trans (mk.coh 4 32 (by norm_num) (by norm_num)) (P1.cong_dvd (by norm_num) c32),
      fr.imp (fun h => co.trans (P1.cong_iff.1 h)) fun h => co.trans ((P1.cong_iff.1 h).trans (map_neg _ _))⟩
  by_cases ex : ∃ σ₀ u₀, ∃ γ₀ : Sp g, Mark σ₀ τ τ' u₀ ∧ Cong 4 (u₀ 4) 1 ∧
      (rd l (u₀ l) = rd l γ₀.1 ∨ rd l (u₀ l) = -rd l γ₀.1)
  swap
  · exact ⟨0, fun O σ a b c d γ e f => let ⟨u, h⟩ := key O σ a b c d γ e f; (ex ⟨σ, u, γ, h⟩).elim⟩
  obtain ⟨σ₀, u₀, γ₀, mk₀, f₀, s₀⟩ := ex
  refine ⟨AdjointTensor γ₀ * v * AdjointTensor γ₀⁻¹, fun O σ v1 hO ine hσ γ pm rel => dv_sub_of_cong_app fun A => ?_⟩
  obtain ⟨u, mk, f, s⟩ := key O σ v1 hO ine hσ γ pm rel
  obtain ⟨u', mk', hu'⟩ := (c0 g σ₀ τ τ' u₀ mk₀).1
  have i0 := P1.cong_iff.1 (hu' l l0).1
  have i1 := congrArg (rd l) (symplectic_val_mul_inv₂ γ₀)
  have i2 := congrArg (rd l) (symplectic_val_mul_inv₂ γ)
  have i3 := congrArg (rd l) (symplectic_inv_mul_val γ)
  rw [map_mul, map_one] at i0 i1 i2 i3
  have s' : rd l (u' l) = rd l (γ₀⁻¹).1 ∨ rd l (u' l) = -rd l (γ₀⁻¹).1 :=
    s₀.imp (fun h => left_inv_eq_right_inv (h ▸ i0) i1) fun h =>
      left_inv_eq_right_inv (h ▸ i0) (by rw [neg_mul_neg, i1])
  have sw : ∀ Y Z : Mat g ℤ, Cong l (u' l * u l * Y) (Z * (u' l * u l)) ↔
      rd l (γ₀⁻¹).1 * rd l γ.1 * rd l Y = rd l Z * (rd l (γ₀⁻¹).1 * rd l γ.1) := fun Y Z => by
    rw [P1.cong_iff]
    rcases s with s | s <;> rcases s' with s' | s' <;>
      simp only [map_mul, s, s', mul_neg, neg_mul, neg_neg, neg_inj]
  have := (sw _ _).1 (car g _ τ _ 𝔥 N₀ v ((h4 g).1 _ _ _ _ _ _ _ mk mk')
    (.inl (cong_trans (cong_mul (cong_refl _ _) (cong_trans f (cong_symm f₀))) (hu' 4 (by norm_num)).1)) a p l l0 A
    ((γ₀⁻¹).1 * (γ.1 * A * (γ⁻¹).1) * γ₀.1) ((sw _ _).2 (by
      simp only [map_mul, mul_assoc]
      rw [← mul_assoc (rd l γ₀.1), i1, one_mul, i3, mul_one])))
  simp only [app_mul, app_AdT, inv_inv]
  rw [P1.cong_iff, map_mul, map_mul, map_mul, map_mul, ← one_mul (rd l γ.1), ← i1, mul_assoc (rd l γ₀.1),
    mul_assoc (rd l γ₀.1), this]
  simp only [mul_assoc, i2, mul_one]

end SiegelZilberPink.MarkingGaloisAction
