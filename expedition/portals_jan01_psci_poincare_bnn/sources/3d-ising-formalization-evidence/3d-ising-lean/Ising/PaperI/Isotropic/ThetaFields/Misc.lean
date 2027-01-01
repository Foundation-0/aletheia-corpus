import Ising.PaperI.Isotropic.ThetaFields.Basis

/-!
# The theta tower over `𝔽₂(x)`: splitting at `x = 0`, norms, integral bases, descent to `y`

For `K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`, coordinate `x`):

* `combR_thetaX_split_zero`: `K_d` has `d` embeddings over `F₂(x)` into `F₂((x))` (`K_d ⊆ F₂((x))`
  is Galois, so every conjugate lies in `F₂((x))`: complete splitting of `x = 0`);
* `combR_thetaX_norm_U`, `combR_thetaX_pole`: `N_{K_d/F₂(x)}(u_{n,r}) = x^{d(d²-1)/6}` (product of
  the conjugates `u_{n,ρ}`), hence `6 V(u_{n,r}) = (d² - 1) V(x)` for `V = -deg N`;
* `combR_thetaX_int_basis`: with `w = u_{n+1,1}/u_{n,1}`, the integral closure of `F₂[x, x⁻¹]`
  in `K_{2d}` is `O_d ⊕ O_d w` (the involution `ι : w ↦ w + 1` preserves integrality and
  `b = ι(t) - t`);
* `combR_thetaX_Ly_cyclic`: `Gal(L_d/F₂(y))` is cyclic of order `d` (conjugation by the
  substitution `Φ` is an isomorphism from `Gal(L_n^{(z)}/F₂(z))`);
* `combR_thetaX_inter_y`: `K_d ∩ F₂(y) = F₂(x)` for the embedding `x = b(y)`: transported by `Φ` and
  `Ψ`, a rational element of `Ψ(K_d)` comes from an element of `K_d` fixed by `Gal(K_d/F₂(x))`.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-! ## Complete splitting of `x = 0` -/

/-- **`x = 0` splits completely in `K_d`**: `d` embeddings of `K_d` into `F₂((x))`. -/
theorem combR_thetaX_split_zero (n : ℕ) :
    Nat.card (thetaTowerField combI2_q0 n →ₐ[𝔽] Ω) = 2 ^ n := by
  have hG := combR_thetaX_isGalois n
  rw [← Field.finSepDegree_eq_of_adjoin_splits 𝔽 (thetaTowerField combI2_q0 n) Ω
    (IntermediateField.adjoin_univ 𝔽 (thetaTowerField combI2_q0 n)),
    Field.finSepDegree_eq_finrank_of_isSeparable, combR_thetaX_finrank]
  intro s _
  refine ⟨Algebra.IsIntegral.isIntegral s, ?_⟩
  have hN : Normal 𝔽 (thetaTowerField combI2_q0 n) := hG.to_normal
  have h := (Normal.splits hN s).map (algebraMap (thetaTowerField combI2_q0 n) Ω)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h

/-! ## Norms and poles of the theta elements -/

/-- **`N_{K_d/F₂(x)}(u_{n,r}) = x^{e_n}`**, `6 e_n = d³ - d`. -/
theorem combR_thetaX_norm_U (n : ℕ) {r : ℤ} (hr : Odd r) :
    Algebra.norm 𝔽 (⟨thetaTowerU combI2_q0 n r, combI2_U_mem_K n hr⟩ :
      thetaTowerField combI2_q0 n) = RatFunc.X ^ artTowerC4_e n := by
  have h1 : Algebra.norm 𝔽 (⟨thetaTowerU combI2_q0 n 1, combI2_U_mem_K n odd_one⟩ :
      thetaTowerField combI2_q0 n) = RatFunc.X ^ artTowerC4_e n := by
    refine combG_norm_eq_of_prod n (combR_thetaX_finrank n) (thetaTowerOdd n)
      (artTowerC4_odd_card n) (fun ρ ↦ thetaTowerU combI2_q0 n (ρ : ℤ)) _ ?_ _ ?_
    · intro ρ hρ
      obtain ⟨σ, hσ, -⟩ := combR_thetaX_exists_aut (combR_thetaX_odd_of_mem hρ) n
      exact ⟨σ, by rw [hσ n le_rfl, mul_one]⟩
    · rw [artTowerC4_theta_prod combI2_q0 combI2_q0_spec.1 n, combI2_Delta_q0, combI2_x_eq_aux,
        map_pow]
  obtain ⟨σ, hσ, -⟩ := combR_thetaX_exists_aut hr n
  have e := combG_norm_ext σ (combI2_U_mem_K n odd_one)
  simp only [hσ n le_rfl, mul_one] at e
  rw [e, h1]

/-- **Pole of the theta elements at infinity** (`prop:theta`, `eq:thetaprod`): for the norm
valuation `V = -deg N_{K_d/F₂(x)}`, `6 V(u_{n,r}) = (4ⁿ - 1) V(x)`, i.e. `pole(u_{n,r}) = (d²-1)/6`
when the pole of `x` is normalised to one. -/
theorem combR_thetaX_pole (n : ℕ) {r : ℤ} (hr : Odd r) :
    6 * artTowerC3_V (thetaTowerField combI2_q0 n) (thetaTowerU combI2_q0 n r) =
      (4 ^ n - 1) * artTowerC3_V (thetaTowerField combI2_q0 n) (algebraMap 𝔽 Ω RatFunc.X) := by
  have hU : artTowerC3_V (thetaTowerField combI2_q0 n) (thetaTowerU combI2_q0 n r) =
      -(artTowerC4_e n : ℤ) := by
    rw [artTowerC3_V_def _ (combI2_U_mem_K n hr), combR_thetaX_norm_U n hr,
      artTowerC3_intDegree_pow, RatFunc.intDegree_X, mul_one]
  have hX : artTowerC3_V (thetaTowerField combI2_q0 n) (algebraMap 𝔽 Ω RatFunc.X) = -2 ^ n := by
    rw [artTowerC3_V_algebraMap, combR_thetaX_finrank, RatFunc.intDegree_X]
    push_cast
    ring
  rw [hU, hX]
  have h := artTowerC4_e_spec n
  have h' : (6 : ℤ) * artTowerC4_e n + 2 ^ n = 8 ^ n := by exact_mod_cast h
  have h8 : (8 : ℤ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  linear_combination (-1 : ℤ) * h' + (-1 : ℤ) * h8

/-! ## The integral closure of `F₂[x, x⁻¹]` along a quadratic step -/

/-- The involution `ι = σ_{1 + 2^{n+2}}` of `K_{2d}` fixes `K_d` and sends `w_n` to `w_n + 1`. -/
theorem combR_thetaX_invol (n : ℕ) :
    ∃ ι : thetaTowerField combI2_q0 (n + 1) ≃ₐ[𝔽] thetaTowerField combI2_q0 (n + 1),
      (∀ k ∈ thetaTowerField combI2_q0 n, artTower_ext ι k = k) ∧
        artTower_ext ι (combR_thetaX_w n) = combR_thetaX_w n + 1 := by
  obtain ⟨ι, hι⟩ := combR_thetaX_haut_x n
  have hle := thetaTower_mono combI2_q0 (Nat.le_succ n)
  have hfix : ∀ l ≤ n, ∀ r : ℤ,
      artTower_ext ι (thetaTowerU combI2_q0 l r) = thetaTowerU combI2_q0 l r := by
    intro l hl r
    rw [hι l (by omega) r]
    refine artTower_U_congr _ l (Or.inl ?_)
    rw [show (1 + 2 ^ (n + 2)) * r - r = 2 ^ (n + 2) * r by ring]
    exact (pow_dvd_pow 2 (by omega)).mul_right r
  refine ⟨ι, fun k hk ↦ ?_, ?_⟩
  · rw [thetaTowerField] at hk
    induction hk using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, hl, r, -, rfl⟩ := hx
      exact hfix l hl r
    | algebraMap r => exact artTower_ext_algebraMap ι r
    | add x y hx hy ihx ihy => rw [artTower_ext_add ι (hle hx) (hle hy), ihx, ihy]
    | mul x y hx hy ihx ihy => rw [artTower_ext_mul ι (hle hx) (hle hy), ihx, ihy]
    | inv x hx ih => rw [← one_div, artTower_ext_div ι (one_mem _) (hle hx), combG_ext_one, ih]
  · have h0 := (combI2_U_int n odd_one).2.1
    rw [combR_thetaX_w, artTower_ext_div ι (combI2_U_mem_K (n + 1) odd_one)
      (hle (combI2_U_mem_K n odd_one)), hfix n le_rfl, hι (n + 1) le_rfl,
      combR_thetaX_twist combI2_q0 combI2_q0_spec.1 n odd_one, add_div, div_self h0]

/-- Automorphisms of `K_d/F₂(x)` preserve the integral closure `R_x` of `F₂[x, x⁻¹]`. -/
theorem combR_thetaX_gal_Rx (n : ℕ)
    (σ : thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n)
    (x : thetaTowerField combI2_q0 n) (hx : (x : Ω) ∈ combI2_Rx) :
    ((σ x : thetaTowerField combI2_q0 n) : Ω) ∈ combI2_Rx := by
  obtain ⟨k, hk⟩ := hx
  set ι : thetaTowerField combI2_q0 n →ₐ[𝔸] Ω :=
    (IsScalarTower.toAlgHom 𝔽 (thetaTowerField combI2_q0 n) Ω).restrictScalars 𝔸
  have hι : ∀ y : thetaTowerField combI2_q0 n, ι y = (y : Ω) := fun y ↦ rfl
  have hinj : Function.Injective ι := fun a b h ↦ Subtype.ext h
  set πL : thetaTowerField combI2_q0 n := algebraMap 𝔽 (thetaTowerField combI2_q0 n) RatFunc.X
  have hπL : (πL : Ω) = combI2_x := combI2_x_eq_aux.symm
  have h1 : IsIntegral 𝔸 (πL ^ k * x) := by
    refine (isIntegral_algHom_iff ι hinj).mp ?_
    rw [hι]
    push_cast
    rw [hπL]
    exact hk
  have h2 := h1.map
    ((σ : thetaTowerField combI2_q0 n →ₐ[𝔽] thetaTowerField combI2_q0 n).restrictScalars 𝔸)
  have h3 := h2.map ι
  refine ⟨k, ?_⟩
  rw [hι] at h3
  have e : (((σ : thetaTowerField combI2_q0 n →ₐ[𝔽] thetaTowerField combI2_q0 n).restrictScalars
      𝔸 (πL ^ k * x) : thetaTowerField combI2_q0 n) : Ω) =
        combI2_x ^ k * ((σ x : thetaTowerField combI2_q0 n) : Ω) := by
    rw [AlgHom.restrictScalars_apply, map_mul, map_pow, AlgHom.commutes]
    push_cast
    rw [← combI2_x_eq_aux]
  rwa [e] at h3

/-- **Integral basis at the finite places away from `x = 0`** (`lem:diff`): `w = u_{n+1,1}/u_{n,1}`
is integral over `F₂[x, x⁻¹]` and the integral closure of `F₂[x, x⁻¹]` in `K_{2d}` is
`O_d ⊕ O_d w`. -/
theorem combR_thetaX_int_basis (n : ℕ) :
    thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1 ∈ combI2_Rx ∧
      ∀ t ∈ thetaTowerField combI2_q0 (n + 1), (t ∈ combI2_Rx ↔
        ∃ α ∈ thetaTowerField combI2_q0 n, α ∈ combI2_Rx ∧
          ∃ β ∈ thetaTowerField combI2_q0 n, β ∈ combI2_Rx ∧
            t = α + β * (thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1)) := by
  obtain ⟨-, hw, -, ha⟩ := combI2_AS_x n
  have hwR : thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1 ∈ combI2_Rx :=
    combI2_Rx_root (one_mem _) (neg_mem ha) (by linear_combination hw)
  refine ⟨hwR, fun t ht ↦ ⟨fun htR ↦ ?_, ?_⟩⟩
  · obtain ⟨a, ha', b, hb', rfl⟩ := combR_thetaX_repr n ht
    obtain ⟨ι, hfix, hιw⟩ := combR_thetaX_invol n
    have hle := thetaTower_mono combI2_q0 (Nat.le_succ n)
    have hwm := combR_thetaX_w_mem n
    have e : artTower_ext ι (a + b * combR_thetaX_w n) = a + b * combR_thetaX_w n + b := by
      rw [artTower_ext_add ι (hle ha') (mul_mem (hle hb') hwm), artTower_ext_mul ι (hle hb') hwm,
        hfix a ha', hfix b hb', hιw]
      ring
    have hιR : artTower_ext ι (a + b * combR_thetaX_w n) ∈ combI2_Rx := by
      rw [artTower_ext_apply _ ht]
      exact combR_thetaX_gal_Rx (n + 1) ι ⟨_, ht⟩ htR
    have hbR : b ∈ combI2_Rx := by
      have := sub_mem hιR htR
      rwa [e, add_sub_cancel_left] at this
    refine ⟨a, ha', ?_, b, hb', hbR, rfl⟩
    have := sub_mem htR (mul_mem hbR hwR)
    rwa [show combR_thetaX_w n = thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1
      from rfl, add_sub_cancel_right] at this
  · rintro ⟨a, -, ha, b, -, hb, rfl⟩
    exact add_mem ha (mul_mem hb hwR)

/-! ## The Galois group of `L_d/F₂(y)` -/

/-- Conjugation by `Φ` as a group homomorphism `Gal(L_n^{(z)}/F₂(z)) → Gal(L_d/F₂(y))`. -/
noncomputable def combR_thetaX_transHom (n : ℕ) :
    (thetaTowerField modTwoS n ≃ₐ[𝔽] thetaTowerField modTwoS n) →*
      (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) where
  toFun σ := combG_trans n σ
  map_one' := AlgEquiv.ext fun x ↦ Subtype.ext (by
    show artTower_PhiL (artTower_ext 1 (artTower_PhiL x)) = x
    rw [combG_ext_one_aut, artTower_PhiL_invol])
  map_mul' σ τ := AlgEquiv.ext fun x ↦ Subtype.ext (by
    show artTower_PhiL (artTower_ext (σ * τ) (artTower_PhiL x)) =
      artTower_PhiL (artTower_ext σ (artTower_PhiL
        (artTower_PhiL (artTower_ext τ (artTower_PhiL x)))))
    rw [artTower_PhiL_invol, combG_ext_mul _ _ ((artTowerC4I_mem_Ly n x).mp x.2)])

/-- Conjugation by `Φ` is injective. -/
theorem combR_thetaX_transHom_injective (n : ℕ) :
    Function.Injective (combR_thetaX_transHom n) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  have hx : artTower_PhiL y ∈ artTower_Ly n := artTowerC3_PhiL_mem_Ly n y.2
  have h := congrArg (fun φ : artTower_Ly n ≃ₐ[𝔽] artTower_Ly n ↦
    ((φ ⟨artTower_PhiL y, hx⟩ : artTower_Ly n) : Ω)) hσ
  change artTower_PhiL (artTower_ext σ (artTower_PhiL (artTower_PhiL y))) =
    artTower_PhiL y at h
  rw [artTower_PhiL_invol] at h
  have h2 := artTower_PhiL_injective h
  rw [artTower_ext_apply _ y.2] at h2
  exact h2

/-- **`Gal(L_d/F₂(y)) ≅ C_d`.** -/
theorem combR_thetaX_Ly_cyclic (n : ℕ) :
    IsCyclic (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) ∧
      Nat.card (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) = 2 ^ n := by
  obtain ⟨-, hcyc, hcard⟩ := combG_tower_galois_cyclic n
  have hbij : Function.Bijective (combR_thetaX_transHom n) := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨combR_thetaX_transHom_injective n, hcard.trans (artTowerC4I_card_gal n).symm⟩
  exact ⟨isCyclic_of_surjective (combR_thetaX_transHom n) hbij.2, artTowerC4I_card_gal n⟩

/-! ## `K_d ∩ F₂(y) = F₂(x)` -/

/-- A ring endomorphism of `Ω` fixes the image of `F₂`. -/
theorem combR_thetaX_zmod_fix (f : Ω →+* Ω) (a : ZMod 2) :
    f (algebraMap (ZMod 2) Ω a) = algebraMap (ZMod 2) Ω a := by
  have h := RingHom.ext_zmod (f.comp (algebraMap (ZMod 2) Ω)) (algebraMap (ZMod 2) Ω)
  exact congrArg (fun φ : ZMod 2 →+* Ω ↦ φ a) h

/-- A ring endomorphism of `Ω` maps `F₂(S)` into `F₂(T)` if it maps `S` into `F₂(T)`. -/
theorem combR_thetaX_adjoin_image (f : Ω →+* Ω) {S T : Set Ω}
    (hST : ∀ s ∈ S, f s ∈ IntermediateField.adjoin (ZMod 2) T) {t : Ω}
    (ht : t ∈ IntermediateField.adjoin (ZMod 2) S) :
    f t ∈ IntermediateField.adjoin (ZMod 2) T := by
  induction ht using IntermediateField.adjoin_induction with
  | mem x hx => exact hST x hx
  | algebraMap a =>
    rw [combR_thetaX_zmod_fix]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    exact inv_mem hx
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The field `F₂(β, u_{l,r}(s))` is contained in `Ψ(K_d)`. -/
theorem combR_thetaX_adjoin_z_sub (n : ℕ) {y : Ω}
    (hy : y ∈ IntermediateField.adjoin (ZMod 2)
      (insert (algebraMap 𝔽 Ω modTwoBeta) (thetaTowerGens modTwoS n))) :
    ∃ k ∈ thetaTowerField combI2_q0 n, y = combR_thetaX_Psi k := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨l, hl, r, hr, rfl⟩
    · exact ⟨combI2_x, combI2_x_mem n, combR_thetaX_Psi_x.symm⟩
    · exact ⟨_, IntermediateField.subset_adjoin _ _ ⟨l, hl, r, hr, rfl⟩,
        (combR_thetaX_Psi_U l r).symm⟩
  | algebraMap a =>
    refine ⟨algebraMap (ZMod 2) Ω a, ?_, (combR_thetaX_zmod_fix _ a).symm⟩
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · rw [map_zero]
      exact zero_mem _
    · rw [map_one]
      exact one_mem _
  | add x y _ _ hx hy =>
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨k', hk', rfl⟩ := hy
    exact ⟨k + k', add_mem hk hk', (map_add _ _ _).symm⟩
  | inv x _ hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k⁻¹, inv_mem hk, (map_inv₀ _ _).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨k', hk', rfl⟩ := hy
    exact ⟨k * k', mul_mem hk hk', (map_mul _ _ _).symm⟩

/-- **`K_d ∩ F₂(z) = F₂(x)` in the coordinate `z`**: an element of `Ψ(K_d)` that is a rational
function of `z` is the image of a rational function of `x`. -/
theorem combR_thetaX_fixed (n : ℕ) {k : Ω} (hk : k ∈ thetaTowerField combI2_q0 n)
    (hz : combR_thetaX_Psi k ∈ (⊥ : IntermediateField 𝔽 Ω)) :
    ∃ r : 𝔽, k = algebraMap 𝔽 Ω r := by
  have hG := combR_thetaX_isGalois n
  have hfix : ∀ τ : thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n,
      τ ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro τ
    obtain ⟨c, rfl⟩ := (combR_thetaX_galMap_bijective n).2 τ
    obtain ⟨σ, hσ⟩ := (combR_thetaX_galMap_spec n c).2
    have h := hσ k hk
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hz
    rw [← hr, artTower_ext_algebraMap, hr] at h
    have h2 := combR_thetaX_Psi_injective h
    rw [artTower_ext_apply _ hk] at h2
    exact Subtype.ext h2
  have hbot := (IsGalois.mem_bot_iff_fixed (F := 𝔽) (⟨k, hk⟩ : thetaTowerField combI2_q0 n)).mpr
    hfix
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

/-- **The remark `K_d ∩ F₂(y) = F₂(x)`** (embedding `x = b(y) = y(1+y)³`). -/
theorem combR_thetaX_inter_y (n : ℕ) (t : Ω)
    (ht : t ∈ IntermediateField.adjoin (ZMod 2)
      (insert artTowerC4I_b (thetaTowerGens artTowerC4_s n)))
    (hy : ∃ ρ : 𝔽, t = algebraMap 𝔽 Ω ρ) :
    t ∈ IntermediateField.adjoin (ZMod 2) {artTowerC4I_b} := by
  obtain ⟨ρ, rfl⟩ := hy
  have hb : artTower_PhiL artTowerC4I_b = algebraMap 𝔽 Ω modTwoBeta := by
    rw [← artTowerC4I_PhiL_beta, artTower_PhiL_invol]
  -- transport to `z`
  have h1 : artTower_PhiL (algebraMap 𝔽 Ω ρ) ∈ IntermediateField.adjoin (ZMod 2)
      (insert (algebraMap 𝔽 Ω modTwoBeta) (thetaTowerGens modTwoS n)) := by
    refine combR_thetaX_adjoin_image artTower_PhiL (fun s hs ↦ ?_) ht
    refine IntermediateField.subset_adjoin _ _ ?_
    rcases hs with rfl | ⟨l, hl, r, hr, rfl⟩
    · exact Or.inl hb
    · refine Or.inr ⟨l, hl, r, hr, ?_⟩
      rw [artTowerC4_U_eq, artTower_PhiL_invol]
  obtain ⟨k, hk, hke⟩ := combR_thetaX_adjoin_z_sub n h1
  obtain ⟨r, rfl⟩ := combR_thetaX_fixed n hk (by rw [← hke]; exact artTower_PhiL_bot ρ)
  have h2 : artTower_PhiL (algebraMap 𝔽 Ω ρ) ∈ IntermediateField.adjoin (ZMod 2)
      {algebraMap 𝔽 Ω modTwoBeta} := by
    rw [hke]
    exact combR_thetaX_Psi_alg_mem (IntermediateField.adjoin (ZMod 2)
      {algebraMap 𝔽 Ω modTwoBeta}).toSubfield
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) r
  -- back to `y`
  have h3 := combR_thetaX_adjoin_image artTower_PhiL (T := {artTowerC4I_b}) (fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs, artTowerC4I_PhiL_beta]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) h2
  rwa [artTower_PhiL_invol] at h3

end Ising3D
