import Ising.PaperI.Arithmetic.Ramification.RelXBridge

/-!
# The substitution `x ↦ b(y)` from `𝔽₂((x))` to `𝔽₂((y))`

`χ = Φ ∘ Ψ` (`combRD_rel_chi`) is the library's substitution `x ↦ β(z)` followed by
`z ↦ y/(1+y)`; on power series it is `f ↦ f(b(y))`, `b(y) = y(1+y)³`. It sends the formal
branch `y = combRD_yx` to the variable `y`, the theta elements `u_{l,r}(q₀)` to `u_{l,r}(s̃)`,
`𝔽₂(x)` into `𝔽₂(y)` through `β : r ↦ r(b)` (`combRD_rel_beta`), and induces isomorphisms
`𝔽₂(x)(y) ≅ 𝔽₂(y)` (`combRD_rel_eK`) and `L_d ≅ artTower_Ly n` (`combRD_rel_eL`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

open IsDedekindDomain PowerSeries

/-- The substitution `χ = Φ ∘ Ψ : 𝔽₂((x)) → 𝔽₂((y))`, `f(x) ↦ f(b(y))`. -/
def combRD_rel_chi : Ω →+* Ω := artTower_PhiL.comp combR_thetaX_Psi

/-- `b(y) = y(1+y)³` as a Laurent series is `artTowerC4I_b`. -/
theorem combRD_rel_b_coe :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (X * (1 + X) ^ 3) = artTowerC4I_b := by
  have e1 : HahnSeries.ofPowerSeries ℤ (ZMod 2) X = algebraMap 𝔽 Ω RatFunc.X := by
    rw [HahnSeries.ofPowerSeries_X, modTwo_algebraMap_X]
  rw [map_mul, map_pow, map_add, e1, map_one, artTowerC4I_b, map_mul, map_pow, map_add, map_one]

/-- `β ∘ φ = b` as power series. -/
theorem combRD_rel_beta_phi : modTwoComp combR_thetaX_beta artTower_Phi = X * (1 + X) ^ 3 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ZMod 2)
  rw [← artTower_PhiL_coe, combR_thetaX_beta_coe, artTowerC4I_PhiL_beta, combRD_rel_b_coe]

/-- `χ` on power series is the substitution `f ↦ f(b)`. -/
theorem combRD_rel_chi_coe (f : (ZMod 2)⟦X⟧) :
    combRD_rel_chi (HahnSeries.ofPowerSeries ℤ (ZMod 2) f) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f (X * (1 + X) ^ 3)) := by
  rw [combRD_rel_chi, RingHom.comp_apply, combR_thetaX_Psi_coe, artTower_PhiL_coe,
    artTowerC4_comp_assoc _ _ _ combR_thetaX_beta_cc artTower_Phi_constantCoeff,
    combRD_rel_beta_phi]

/-- **`χ(y) = y`**: the formal branch `combRD_yx` goes to the variable. -/
theorem combRD_rel_chi_yx : combRD_rel_chi combRD_yx = algebraMap 𝔽 Ω RatFunc.X := by
  have hc : constantCoeff (X * (1 + X) ^ 3 : PowerSeries (ZMod 2)) = 0 := by simp
  have hu : IsUnit (coeff 1 (X * (1 + X) ^ 3 : PowerSeries (ZMod 2))) := by
    rw [coeff_succ_X_mul]
    simp
  have hser : modTwoComp combRD_yser (X * (1 + X) ^ 3) = X := by
    unfold combRD_yser
    simp only [hu, ↓reduceDIte]
    exact subst_substInvOfIsUnit_left _ hc hu
  rw [combRD_yx, combRD_rel_chi_coe, hser, HahnSeries.ofPowerSeries_X, modTwo_algebraMap_X]

/-- `χ(u_{l,r}(q₀)) = u_{l,r}(s̃)`. -/
theorem combRD_rel_chi_U (l : ℕ) (r : ℤ) :
    combRD_rel_chi (thetaTowerU combI2_q0 l r) = thetaTowerU artTowerC4_s l r := by
  rw [combRD_rel_chi, RingHom.comp_apply, combR_thetaX_Psi_U, ← artTowerC4_U_eq]

/-- `χ` maps `𝔽₂(x)` into `𝔽₂(y)`. -/
theorem combRD_rel_chi_alg_mem (r : 𝔽) :
    combRD_rel_chi (algebraMap 𝔽 Ω r) ∈ (⊥ : IntermediateField 𝔽 Ω) := by
  obtain ⟨r', hr'⟩ := combR_thetaX_Psi_alg r
  rw [combRD_rel_chi, RingHom.comp_apply, hr']
  exact artTower_PhiL_bot r'

/-- `χ(x) = b(y)`. -/
theorem combRD_rel_chi_x :
    combRD_rel_chi (algebraMap 𝔽 Ω RatFunc.X) =
      algebraMap 𝔽 Ω (RatFunc.X * (1 + RatFunc.X) ^ 3) := by
  rw [← combI2_x_eq_aux, combRD_rel_chi, RingHom.comp_apply, combR_thetaX_Psi_x,
    artTowerC4I_PhiL_beta, artTowerC4I_b]

/-- The value in `𝔽` of an element of `⊥`. -/
theorem combRD_rel_botEquiv_spec (w : ↥(⊥ : IntermediateField 𝔽 Ω)) :
    algebraMap 𝔽 Ω (IntermediateField.botEquiv 𝔽 Ω w) = w := by
  have h := congrArg Subtype.val ((IntermediateField.botEquiv 𝔽 Ω).symm_apply_apply w)
  rw [IntermediateField.botEquiv_symm] at h
  exact h

/-- A ring homomorphism into `Ω` landing in `𝔽₂(x)`, read in `𝔽`. -/
def combRD_rel_toBot {R : Type*} [Ring R] (f : R →+* Ω)
    (hf : ∀ z, f z ∈ (⊥ : IntermediateField 𝔽 Ω)) : R →+* 𝔽 :=
  (IntermediateField.botEquiv 𝔽 Ω).toRingEquiv.toRingHom.comp
    (RingHom.codRestrict f (⊥ : IntermediateField 𝔽 Ω) hf)

/-- The value of `combRD_rel_toBot`. -/
theorem combRD_rel_toBot_spec {R : Type*} [Ring R] (f : R →+* Ω)
    (hf : ∀ z, f z ∈ (⊥ : IntermediateField 𝔽 Ω)) (z : R) :
    algebraMap 𝔽 Ω (combRD_rel_toBot f hf z) = f z :=
  combRD_rel_botEquiv_spec _

/-- The substitution `β : r(x) ↦ r(b(y))` on `𝔽₂(x)`. -/
def combRD_rel_beta : 𝔽 →+* 𝔽 :=
  combRD_rel_toBot (combRD_rel_chi.comp (algebraMap 𝔽 Ω)) combRD_rel_chi_alg_mem

/-- `β(r)` is `χ(r)`. -/
theorem combRD_rel_beta_spec (r : 𝔽) :
    algebraMap 𝔽 Ω (combRD_rel_beta r) = combRD_rel_chi (algebraMap 𝔽 Ω r) :=
  combRD_rel_toBot_spec _ _ r

/-- `β(x) = x(1+x)³`. -/
theorem combRD_rel_beta_X : combRD_rel_beta RatFunc.X = RatFunc.X * (1 + RatFunc.X) ^ 3 := by
  apply (algebraMap 𝔽 Ω).injective
  rw [combRD_rel_beta_spec, combRD_rel_chi_x]

/-- A ring endomorphism of `Ω` maps `𝔽₂(x)(S)` into an intermediate field `M` if it maps
`𝔽₂(x)` and `S` into `M`. -/
theorem combRD_rel_map_adjoin (f : Ω →+* Ω) (M : IntermediateField 𝔽 Ω)
    (hf : ∀ r : 𝔽, f (algebraMap 𝔽 Ω r) ∈ M) {S : Set Ω} (hS : ∀ s ∈ S, f s ∈ M) {t : Ω}
    (ht : t ∈ IntermediateField.adjoin 𝔽 S) : f t ∈ M := by
  induction ht using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap a => exact hf a
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    exact inv_mem hx
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- A subfield of `𝔽₂(x)` containing `x` is everything. -/
theorem combRD_rel_subfield_top (T : Subfield 𝔽) (hX : RatFunc.X ∈ T) (r : 𝔽) : r ∈ T := by
  have hpoly : ∀ p : 𝔸, algebraMap 𝔸 𝔽 p ∈ T := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
      exact natCast_mem T _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial k a h =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact mul_mem h hX
  induction r using RatFunc.induction_on with
  | f p q _ => exact div_mem (hpoly p) (hpoly q)

/-! ## `𝔽₂(x)(y) ≅ 𝔽₂(y)` -/

/-- `χ` maps `𝔽₂(x)(y)` into `𝔽₂(y)`. -/
theorem combRD_rel_chi_Fyx {t : Ω} (ht : t ∈ combRD_Fyx) :
    combRD_rel_chi t ∈ (⊥ : IntermediateField 𝔽 Ω) :=
  combRD_rel_map_adjoin combRD_rel_chi ⊥ combRD_rel_chi_alg_mem (fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs, combRD_rel_chi_yx]
    exact IntermediateField.algebraMap_mem _ _) ht

/-- `χ` on `𝔽₂(x)(y)`, with values in `𝔽 = 𝔽₂(y)`. -/
def combRD_rel_fK : ↥combRD_Fyx →+* 𝔽 :=
  combRD_rel_toBot (combRD_rel_chi.comp combRD_Fyx.val.toRingHom) fun z ↦ combRD_rel_chi_Fyx z.2

/-- The value of `combRD_rel_fK`. -/
theorem combRD_rel_fK_spec (z : ↥combRD_Fyx) :
    algebraMap 𝔽 Ω (combRD_rel_fK z) = combRD_rel_chi z :=
  combRD_rel_toBot_spec _ _ z

/-- `combRD_rel_fK` is onto: its image is a subfield containing `y`. -/
theorem combRD_rel_fK_surj : Function.Surjective combRD_rel_fK := by
  intro r
  have hX : RatFunc.X ∈ combRD_rel_fK.fieldRange :=
    ⟨⟨combRD_yx, IntermediateField.mem_adjoin_simple_self 𝔽 _⟩, by
      apply (algebraMap 𝔽 Ω).injective
      rw [combRD_rel_fK_spec]
      exact combRD_rel_chi_yx⟩
  exact combRD_rel_subfield_top _ hX r

/-- **`𝔽₂(x)(y) ≅ 𝔽₂(y)`** through `χ`. -/
def combRD_rel_eK : ↥combRD_Fyx ≃+* 𝔽 :=
  RingEquiv.ofBijective combRD_rel_fK ⟨combRD_rel_fK.injective, combRD_rel_fK_surj⟩

/-- The value of `combRD_rel_eK`. -/
theorem combRD_rel_eK_spec (z : ↥combRD_Fyx) :
    algebraMap 𝔽 Ω (combRD_rel_eK z) = combRD_rel_chi z :=
  combRD_rel_fK_spec z

/-- `combRD_rel_eK` on `𝔽₂(x)` is `β`. -/
theorem combRD_rel_eK_alg (r : 𝔽) :
    combRD_rel_eK (algebraMap 𝔽 ↥combRD_Fyx r) = combRD_rel_beta r := by
  apply (algebraMap 𝔽 Ω).injective
  rw [combRD_rel_eK_spec, combRD_rel_beta_spec]
  rfl

/-- **The ring at infinity of `𝔽₂(x)(y)` is `O_∞` of `𝔽₂(y)`**: `z ∈ B_∞ ↔ χ(z) ∈ O_∞`. -/
theorem combRD_rel_eK_binf (z : ↥combRD_Fyx) :
    z ∈ combRD_Binf ↥combRD_Fyx ↔ combRD_rel_eK z ∈ combRD_Oinf := by
  refine combRD_rel_binf_iff combRD_Fyx_infty combRD_rel_eK.toRingHom (fun o ho ↦ ?_) ?_ z
  · rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, combRD_rel_eK_alg]
    by_cases ho0 : o = 0
    · rw [ho0, map_zero]
      exact zero_mem _
    have hb0 : combRD_rel_beta o ≠ 0 := (map_ne_zero combRD_rel_beta).mpr ho0
    rw [combRD_relBase_mem_iff hb0, combRD_rel_intDegree_subst _ combRD_rel_beta_X]
    have := (combRD_relBase_mem_iff ho0).mp ho
    omega
  · rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, combRD_rel_eK_alg,
      combRD_rel_intDegree_subst _ combRD_rel_beta_X, RatFunc.intDegree_inv, RatFunc.intDegree_X]
    norm_num

/-! ## `L_d ≅ artTower_Ly n` -/

/-- `χ` maps `L_d` into `artTower_Ly n`. -/
theorem combRD_rel_chi_Ldx (n : ℕ) {t : Ω} (ht : t ∈ combRD_Ldx n) :
    combRD_rel_chi t ∈ artTower_Ly n := by
  refine combRD_rel_map_adjoin combRD_rel_chi (artTower_Ly n)
    (fun r ↦ (bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ artTower_Ly n)
      (combRD_rel_chi_alg_mem r)) (fun s hs ↦ ?_) ht
  rcases hs with rfl | ⟨l, hl, r, hr, rfl⟩
  · rw [combRD_rel_chi_yx]
    exact IntermediateField.algebraMap_mem _ _
  · rw [combRD_rel_chi_U]
    exact artTowerC4I_mono hl
      (artTowerC4_U_mem l ((Int.odd_natCast r).mpr (Finset.mem_filter.mp hr).2))

/-- `χ` on `L_d` (viewed over `𝔽₂(x)(y)`), with values in `artTower_Ly n`. -/
def combRD_rel_fL (n : ℕ) :
    ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) →+* ↥(artTower_Ly n) :=
  RingHom.codRestrict
    (combRD_rel_chi.comp (IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)).val.toRingHom)
    (artTower_Ly n) fun z ↦ combRD_rel_chi_Ldx n z.2

/-- `combRD_rel_fL` is onto: `artTower_Ly n` is generated by the theta elements at `s̃`, which
are the images of those at `q₀`. -/
theorem combRD_rel_fL_surj (n : ℕ) : Function.Surjective (combRD_rel_fL n) := by
  intro w
  let M : IntermediateField 𝔽 Ω :=
    ((combRD_Ldx n).toSubfield.map combRD_rel_chi).toIntermediateField fun r ↦
      ⟨(combRD_rel_eK.symm r : Ω), combRD_Fyx_le_Ldx n (combRD_rel_eK.symm r).2, by
        rw [← combRD_rel_eK_spec, RingEquiv.apply_symm_apply]⟩
  have hw : artTower_PhiL w ∈ thetaTowerField modTwoS n := (artTowerC4I_mem_Ly n w).mp w.2
  have h := combRD_rel_map_adjoin artTower_PhiL M
    (fun r ↦ (bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ M) (artTower_PhiL_bot r)) (fun s hs ↦ ?_) hw
  · rw [artTower_PhiL_invol] at h
    obtain ⟨z, hz, hzw⟩ := h
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  · obtain ⟨l, hl, r, hr, rfl⟩ := hs
    rw [← artTowerC4_U_eq, ← combRD_rel_chi_U]
    exact ⟨_, IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, hl, r, hr, rfl⟩), rfl⟩

/-- **`L_d ≅ artTower_Ly n`** through `χ`. -/
def combRD_rel_eL (n : ℕ) :
    ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) ≃+* ↥(artTower_Ly n) :=
  RingEquiv.ofBijective (combRD_rel_fL n) ⟨(combRD_rel_fL n).injective, combRD_rel_fL_surj n⟩

/-- The two isomorphisms are compatible. -/
theorem combRD_rel_eL_compat (n : ℕ) (z : ↥combRD_Fyx) :
    combRD_rel_eL n (algebraMap ↥combRD_Fyx
        ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) z) =
      algebraMap 𝔽 ↥(artTower_Ly n) (combRD_rel_eK z) :=
  Subtype.ext (combRD_rel_eK_spec z).symm

end

end Ising3D
