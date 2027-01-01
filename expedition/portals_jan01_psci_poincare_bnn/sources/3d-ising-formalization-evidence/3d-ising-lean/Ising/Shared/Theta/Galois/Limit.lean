import Ising.Shared.Theta.Galois.Cyclic

/-!
# The union of the theta fields: Galois group `ℤ₂`

The field `L_∞ = ⋃_n L_n` (`combG_Linf`) of all theta fields, and the algebraic part of the
identification `Gal(L_∞/F₂(z)) ≅ ℤ₂` of Proposition `prop:actual` (equation `eq:procyclic`).

* `combG_tauZ n y` (`y ∈ ℤ/2ⁿ`): the automorphism of `L_n` acting by `5^y`; `y ↦ combG_tauZ n y`
  is an injective homomorphism (`combG_tauZ_add`, `combG_tauZ_eq_one`), compatible with the
  restriction to lower levels (`combG_tauZ_restrict`).
* `combG_Phi a` (`a ∈ ℤ₂`): the automorphism of `L_∞` acting on `L_n` by `combG_tauZ n (a mod 2ⁿ)`,
  i.e. by `u_{l,r} ↦ u_{l,5^a r}`; `combG_PhiHom : ℤ₂ → Gal(L_∞/F₂(z))` is an injective group
  homomorphism (`combG_PhiHom_injective`).
* Surjectivity (`combG_PhiHom_surjective`): an automorphism `σ` of `L_∞` maps each `L_n` to itself
  (`L_n/F₂(z)` is normal, `AlgHom.fieldRange_of_normal`), so it restricts to `combG_tau n k_n`;
  the exponents are compatible and define `a ∈ ℤ₂` with `combG_Phi a = σ`
  (`PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub`).
-/

open PowerSeries

namespace Ising3D

/-! ## The union of the theta fields -/

/-- The union `L_∞ = ⋃_n L_n` of the theta fields (an increasing union). -/
noncomputable def combG_Linf : IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  ⨆ n, thetaTowerField modTwoS n

/-- `x ∈ L_∞` iff `x ∈ L_n` for some `n`. -/
theorem combG_mem_Linf {x : LaurentSeries (ZMod 2)} :
    x ∈ combG_Linf ↔ ∃ n, x ∈ thetaTowerField modTwoS n := by
  rw [combG_Linf, ← SetLike.mem_coe,
    IntermediateField.coe_iSup_of_directed (thetaTower_mono modTwoS).directed_le, Set.mem_iUnion]
  rfl

/-- `L_n ≤ L_∞`. -/
theorem combG_le_Linf (n : ℕ) : thetaTowerField modTwoS n ≤ combG_Linf :=
  le_iSup (thetaTowerField modTwoS) n

/-- Two elements of `L_∞` lie in a common `L_n`. -/
theorem combG_mem_Linf₂ {x y : LaurentSeries (ZMod 2)} (hx : x ∈ combG_Linf)
    (hy : y ∈ combG_Linf) :
    ∃ n, x ∈ thetaTowerField modTwoS n ∧ y ∈ thetaTowerField modTwoS n := by
  obtain ⟨m, hm⟩ := combG_mem_Linf.mp hx
  obtain ⟨k, hk⟩ := combG_mem_Linf.mp hy
  exact ⟨max m k, thetaTower_mono modTwoS (le_max_left m k) hm,
    thetaTower_mono modTwoS (le_max_right m k) hk⟩

/-! ## Restriction to lower levels -/

/-- If automorphisms `σ` of `L_m` and `τ` of `L_n`, `n ≤ m`, agree on the theta ratios of levels
`≤ n`, then `σ` restricts to `τ` on `L_n`. -/
theorem combG_ext_restrict {n m : ℕ} (h : n ≤ m)
    (σ : thetaTowerField modTwoS m ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS m)
    (τ : thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n)
    (hστ : ∀ l ≤ n, ∀ r ∈ thetaTowerOdd l,
      artTower_ext σ (thetaTowerU modTwoS l r) = artTower_ext τ (thetaTowerU modTwoS l r))
    {x : LaurentSeries (ZMod 2)} (hx : x ∈ thetaTowerField modTwoS n) :
    artTower_ext σ x = artTower_ext τ x := by
  have hle := thetaTower_mono modTwoS h
  let φ₁ : thetaTowerField modTwoS n →ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS m :=
    σ.toAlgHom.comp (IntermediateField.inclusion hle)
  let φ₂ : thetaTowerField modTwoS n →ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS m :=
    (IntermediateField.inclusion hle).comp τ.toAlgHom
  have heq : φ₁ = φ₂ := by
    refine IntermediateField.adjoin_algHom_ext (F := RatFunc (ZMod 2))
      (s := thetaTowerGens modTwoS n) ?_
    rintro _ ⟨l, hl, r, hr, rfl⟩
    have hx' : thetaTowerU modTwoS l r ∈ thetaTowerField modTwoS n :=
      IntermediateField.subset_adjoin _ _ ⟨l, hl, r, hr, rfl⟩
    have e := hστ l hl r hr
    rw [artTower_ext_apply _ (hle hx'), artTower_ext_apply _ hx'] at e
    exact Subtype.ext e
  have e := congrArg (fun φ ↦ ((φ ⟨x, hx⟩ : thetaTowerField modTwoS m) :
    LaurentSeries (ZMod 2))) heq
  rw [artTower_ext_apply _ (hle hx), artTower_ext_apply _ hx]
  exact e

/-- `combG_tau m k` restricts to `combG_tau n k` on `L_n`. -/
theorem combG_tau_restrict {n m : ℕ} (h : n ≤ m) (k : ℕ) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS n) :
    artTower_ext (combG_tau m k) x = artTower_ext (combG_tau n k) x :=
  combG_ext_restrict h _ _ (fun l hl r _ ↦ by
    rw [combG_tau_spec m k l (hl.trans h), combG_tau_spec n k l hl]) hx

/-! ## The automorphisms indexed by `ℤ/2ⁿ` -/

/-- `combG_tau n k` only depends on `k` modulo `2ⁿ`. -/
theorem combG_tau_eq_of_cast {n k k' : ℕ} (h : (k : ZMod (2 ^ n)) = k') :
    combG_tau n k = combG_tau n k' := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.mod_add_div k (2 ^ n), ← Nat.mod_add_div k' (2 ^ n), combG_tau_add_two_pow,
    combG_tau_add_two_pow, h]

/-- `combG_tau n k = combG_tau n k'` iff `k ≡ k'` modulo `2ⁿ`. -/
theorem combG_tau_eq_iff {n k k' : ℕ} :
    combG_tau n k = combG_tau n k' ↔ (k : ZMod (2 ^ n)) = k' := by
  refine ⟨fun h ↦ ?_, combG_tau_eq_of_cast⟩
  rw [← combG_tau_pow n k, ← combG_tau_pow n k', pow_eq_pow_iff_modEq, combG_tau_orderOf] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- The automorphism of `L_n` acting by `5^y`, `y ∈ ℤ/2ⁿ`. -/
noncomputable def combG_tauZ (n : ℕ) (y : ZMod (2 ^ n)) :
    thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n :=
  combG_tau n y.val

/-- `combG_tauZ n k = combG_tau n k`. -/
theorem combG_tauZ_natCast (n k : ℕ) : combG_tauZ n k = combG_tau n k :=
  combG_tau_eq_of_cast (ZMod.natCast_zmod_val _)

/-- `y ↦ combG_tauZ n y` is a homomorphism. -/
theorem combG_tauZ_add (n : ℕ) (y y' : ZMod (2 ^ n)) :
    combG_tauZ n (y + y') = combG_tauZ n y * combG_tauZ n y' := by
  rw [combG_tauZ, combG_tauZ, combG_tauZ, ← combG_tau_add]
  refine combG_tau_eq_of_cast ?_
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `combG_tauZ n 0 = 1`. -/
theorem combG_tauZ_zero (n : ℕ) : combG_tauZ n 0 = 1 := by
  rw [← Nat.cast_zero, combG_tauZ_natCast, combG_tau_zero]

/-- `y ↦ combG_tauZ n y` is injective. -/
theorem combG_tauZ_eq_one {n : ℕ} {y : ZMod (2 ^ n)} (h : combG_tauZ n y = 1) : y = 0 := by
  rw [combG_tauZ, ← combG_tau_zero n, combG_tau_eq_iff, ZMod.natCast_zmod_val,
    Nat.cast_zero] at h
  exact h

/-- `combG_tauZ m y` restricts to `combG_tauZ n (y mod 2ⁿ)` on `L_n`. -/
theorem combG_tauZ_restrict {n m : ℕ} (h : n ≤ m) (y : ZMod (2 ^ m))
    {x : LaurentSeries (ZMod 2)} (hx : x ∈ thetaTowerField modTwoS n) :
    artTower_ext (combG_tauZ m y) x = artTower_ext (combG_tauZ n (ZMod.cast y)) x := by
  rw [combG_tauZ, combG_tau_restrict h _ hx, combG_tauZ,
    combG_tau_eq_of_cast (k := y.val) (k' := (ZMod.cast y : ZMod (2 ^ n)).val) ?_]
  rw [ZMod.natCast_zmod_val, ZMod.cast_eq_val]

/-! ## The action of `ℤ₂` on `L_∞` -/

/-- The level-`n` automorphism attached to `a ∈ ℤ₂`: `combG_tauZ n (a mod 2ⁿ)`. -/
noncomputable def combG_lev (a : ℤ_[2]) (n : ℕ) :
    thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n :=
  combG_tauZ n (PadicInt.toZModPow n a)

/-- The level automorphisms are compatible with restriction. -/
theorem combG_lev_restrict (a : ℤ_[2]) {n m : ℕ} (h : n ≤ m) {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS n) :
    artTower_ext (combG_lev a m) x = artTower_ext (combG_lev a n) x := by
  rw [combG_lev, combG_tauZ_restrict h _ hx, PadicInt.cast_toZModPow n m h, combG_lev]

open Classical in
/-- The action of `a ∈ ℤ₂` on `F₂((z))`: on `L_n` it is `combG_lev a n` (identity off `L_∞`). -/
noncomputable def combG_act (a : ℤ_[2]) (x : LaurentSeries (ZMod 2)) : LaurentSeries (ZMod 2) :=
  if h : ∃ n, x ∈ thetaTowerField modTwoS n then artTower_ext (combG_lev a (Nat.find h)) x else x

/-- On `L_n`, the action of `a` is `combG_lev a n`. -/
theorem combG_act_eq (a : ℤ_[2]) {n : ℕ} {x : LaurentSeries (ZMod 2)}
    (hx : x ∈ thetaTowerField modTwoS n) : combG_act a x = artTower_ext (combG_lev a n) x := by
  classical
  have h : ∃ n, x ∈ thetaTowerField modTwoS n := ⟨n, hx⟩
  simp only [combG_act, h, ↓reduceDIte]
  exact (combG_lev_restrict a (Nat.find_min' h hx) (Nat.find_spec h)).symm

/-- The action maps `L_∞` to itself. -/
theorem combG_act_mem (a : ℤ_[2]) {x : LaurentSeries (ZMod 2)} (hx : x ∈ combG_Linf) :
    combG_act a x ∈ combG_Linf := by
  obtain ⟨n, hn⟩ := combG_mem_Linf.mp hx
  rw [combG_act_eq a hn]
  exact combG_le_Linf n (artTower_ext_mem _ hn)

/-- The action is a homomorphism: `(a + b) · x = a · (b · x)`. -/
theorem combG_act_add_left (a b : ℤ_[2]) {x : LaurentSeries (ZMod 2)} (hx : x ∈ combG_Linf) :
    combG_act (a + b) x = combG_act a (combG_act b x) := by
  obtain ⟨n, hn⟩ := combG_mem_Linf.mp hx
  rw [combG_act_eq b hn, combG_act_eq a (artTower_ext_mem _ hn), combG_act_eq (a + b) hn,
    ← combG_ext_mul _ _ hn, combG_lev, combG_lev, combG_lev, map_add, combG_tauZ_add]

/-- `0` acts trivially. -/
theorem combG_act_zero {x : LaurentSeries (ZMod 2)} (hx : x ∈ combG_Linf) :
    combG_act 0 x = x := by
  obtain ⟨n, hn⟩ := combG_mem_Linf.mp hx
  rw [combG_act_eq 0 hn, combG_lev, map_zero, combG_tauZ_zero, combG_ext_one_aut]

/-- The action is multiplicative on `L_∞`. -/
theorem combG_act_mul (a : ℤ_[2]) {x y : LaurentSeries (ZMod 2)} (hx : x ∈ combG_Linf)
    (hy : y ∈ combG_Linf) : combG_act a (x * y) = combG_act a x * combG_act a y := by
  obtain ⟨n, hxn, hyn⟩ := combG_mem_Linf₂ hx hy
  rw [combG_act_eq a hxn, combG_act_eq a hyn, combG_act_eq a (mul_mem hxn hyn),
    artTower_ext_mul _ hxn hyn]

/-- The action is additive on `L_∞`. -/
theorem combG_act_add (a : ℤ_[2]) {x y : LaurentSeries (ZMod 2)} (hx : x ∈ combG_Linf)
    (hy : y ∈ combG_Linf) : combG_act a (x + y) = combG_act a x + combG_act a y := by
  obtain ⟨n, hxn, hyn⟩ := combG_mem_Linf₂ hx hy
  rw [combG_act_eq a hxn, combG_act_eq a hyn, combG_act_eq a (add_mem hxn hyn),
    artTower_ext_add _ hxn hyn]

/-- The action fixes `F₂(z)`. -/
theorem combG_act_algebraMap (a : ℤ_[2]) (r : RatFunc (ZMod 2)) :
    combG_act a (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r) =
      algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) r := by
  rw [combG_act_eq a (IntermediateField.algebraMap_mem (thetaTowerField modTwoS 0) r),
    artTower_ext_algebraMap]

/-- **The automorphism of `L_∞` attached to `a ∈ ℤ₂`**: it acts on every `L_n` by
`u_{l,r} ↦ u_{l,5^a r}`. -/
noncomputable def combG_Phi (a : ℤ_[2]) : combG_Linf ≃ₐ[RatFunc (ZMod 2)] combG_Linf where
  toFun x := ⟨combG_act a x, combG_act_mem a x.2⟩
  invFun x := ⟨combG_act (-a) x, combG_act_mem (-a) x.2⟩
  left_inv x := Subtype.ext (by
    show combG_act (-a) (combG_act a x) = x
    rw [← combG_act_add_left _ _ x.2, neg_add_cancel, combG_act_zero x.2])
  right_inv x := Subtype.ext (by
    show combG_act a (combG_act (-a) x) = x
    rw [← combG_act_add_left _ _ x.2, add_neg_cancel, combG_act_zero x.2])
  map_mul' x y := Subtype.ext (combG_act_mul a x.2 y.2)
  map_add' x y := Subtype.ext (combG_act_add a x.2 y.2)
  map_smul' r x := Subtype.ext (by
    show combG_act a (r • (x : LaurentSeries (ZMod 2))) = r • combG_act a x
    rw [Algebra.smul_def, Algebra.smul_def, combG_act_mul a (IntermediateField.algebraMap_mem _ r)
      x.2, combG_act_algebraMap])

/-- `combG_Phi a` acts on `L_∞` by `combG_act a`. -/
theorem combG_Phi_apply (a : ℤ_[2]) (x : combG_Linf) :
    (combG_Phi a x : LaurentSeries (ZMod 2)) = combG_act a x := rfl

/-- **The homomorphism `ℤ₂ → Gal(L_∞/F₂(z))`**, `a ↦ combG_Phi a`. -/
noncomputable def combG_PhiHom :
    Multiplicative ℤ_[2] →* (combG_Linf ≃ₐ[RatFunc (ZMod 2)] combG_Linf) where
  toFun a := combG_Phi (Multiplicative.toAdd a)
  map_one' := AlgEquiv.ext fun x ↦ Subtype.ext (by
    show combG_act 0 x = x
    exact combG_act_zero x.2)
  map_mul' a b := AlgEquiv.ext fun x ↦ Subtype.ext (by
    show combG_act (Multiplicative.toAdd a + Multiplicative.toAdd b) x =
      combG_act (Multiplicative.toAdd a) (combG_act (Multiplicative.toAdd b) x)
    exact combG_act_add_left _ _ x.2)

/-- `combG_PhiHom` acts on `L_n` by `combG_lev a n`. -/
theorem combG_PhiHom_apply (a : Multiplicative ℤ_[2]) {x : LaurentSeries (ZMod 2)}
    (n : ℕ) (hx : x ∈ thetaTowerField modTwoS n) :
    (combG_PhiHom a ⟨x, combG_le_Linf n hx⟩ : LaurentSeries (ZMod 2)) =
      artTower_ext (combG_lev (Multiplicative.toAdd a) n) x :=
  combG_act_eq _ hx

/-! ## Injectivity and surjectivity -/

/-- **Injectivity**: only `a = 0` acts trivially on `L_∞`. -/
theorem combG_PhiHom_injective : Function.Injective combG_PhiHom := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have hlev : ∀ n, combG_lev (Multiplicative.toAdd a) n = 1 := by
    intro n
    refine combG_aut_ext n fun l hl r hr ↦ ?_
    have hm : thetaTowerU modTwoS l r ∈ thetaTowerField modTwoS n :=
      thetaTower_mono modTwoS hl (combG_U_mem l r)
    rw [← combG_PhiHom_apply a n hm, ha, combG_ext_one_aut]
    rfl
  have h0 : ∀ n, PadicInt.toZModPow n (Multiplicative.toAdd a) = PadicInt.toZModPow n 0 := by
    intro n
    rw [map_zero]
    exact combG_tauZ_eq_one (hlev n)
  exact PadicInt.ext_of_toZModPow.mp h0

section Res

variable (σ : combG_Linf ≃ₐ[RatFunc (ZMod 2)] combG_Linf)

/-- An automorphism of `L_∞` maps `L_n` into itself (`L_n/F₂(z)` is normal). -/
theorem combG_res_mem (n : ℕ) {x : LaurentSeries (ZMod 2)} (hx : x ∈ thetaTowerField modTwoS n) :
    (σ ⟨x, combG_le_Linf n hx⟩ : LaurentSeries (ZMod 2)) ∈ thetaTowerField modTwoS n := by
  have := (combG_tower_galois_cyclic n).1
  have hN : Normal (RatFunc (ZMod 2)) (thetaTowerField modTwoS n) := IsGalois.to_normal
  let f : thetaTowerField modTwoS n →ₐ[RatFunc (ZMod 2)] LaurentSeries (ZMod 2) :=
    combG_Linf.val.comp (σ.toAlgHom.comp (IntermediateField.inclusion (combG_le_Linf n)))
  have hf := AlgHom.fieldRange_of_normal f
  rw [← hf]
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The restriction of an automorphism of `L_∞` to `L_n`, as an algebra endomorphism. -/
noncomputable def combG_resHom (n : ℕ) :
    thetaTowerField modTwoS n →ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n where
  toFun x := ⟨σ ⟨x, combG_le_Linf n x.2⟩, combG_res_mem σ n x.2⟩
  map_one' := Subtype.ext (by
    show ((σ 1 : combG_Linf) : LaurentSeries (ZMod 2)) = 1
    rw [map_one]
    rfl)
  map_mul' x y := Subtype.ext (by
    have e : (⟨((x * y : thetaTowerField modTwoS n) : LaurentSeries (ZMod 2)),
        combG_le_Linf n (x * y).2⟩ : combG_Linf) =
          ⟨x, combG_le_Linf n x.2⟩ * ⟨y, combG_le_Linf n y.2⟩ := rfl
    show ((σ ⟨((x * y : thetaTowerField modTwoS n) : LaurentSeries (ZMod 2)),
        combG_le_Linf n (x * y).2⟩ : combG_Linf) : LaurentSeries (ZMod 2)) =
      ((σ ⟨x, combG_le_Linf n x.2⟩ : combG_Linf) : LaurentSeries (ZMod 2)) *
        ((σ ⟨y, combG_le_Linf n y.2⟩ : combG_Linf) : LaurentSeries (ZMod 2))
    rw [e, map_mul]
    rfl)
  map_zero' := Subtype.ext (by
    show ((σ 0 : combG_Linf) : LaurentSeries (ZMod 2)) = 0
    rw [map_zero]
    rfl)
  map_add' x y := Subtype.ext (by
    have e : (⟨((x + y : thetaTowerField modTwoS n) : LaurentSeries (ZMod 2)),
        combG_le_Linf n (x + y).2⟩ : combG_Linf) =
          ⟨x, combG_le_Linf n x.2⟩ + ⟨y, combG_le_Linf n y.2⟩ := rfl
    show ((σ ⟨((x + y : thetaTowerField modTwoS n) : LaurentSeries (ZMod 2)),
        combG_le_Linf n (x + y).2⟩ : combG_Linf) : LaurentSeries (ZMod 2)) =
      ((σ ⟨x, combG_le_Linf n x.2⟩ : combG_Linf) : LaurentSeries (ZMod 2)) +
        ((σ ⟨y, combG_le_Linf n y.2⟩ : combG_Linf) : LaurentSeries (ZMod 2))
    rw [e, map_add]
    rfl)
  commutes' r := Subtype.ext (by
    show ((σ (algebraMap (RatFunc (ZMod 2)) combG_Linf r) : combG_Linf) :
      LaurentSeries (ZMod 2)) = _
    rw [AlgEquiv.commutes]
    rfl)

/-- The restriction of an automorphism of `L_∞` to `L_n`. -/
noncomputable def combG_res (n : ℕ) :
    thetaTowerField modTwoS n ≃ₐ[RatFunc (ZMod 2)] thetaTowerField modTwoS n :=
  have := thetaTower_finiteDimensional n
  AlgEquiv.ofBijective (combG_resHom σ n) (AlgHom.bijective _)

/-- The restriction acts as `σ`. -/
theorem combG_res_ext (n : ℕ) {x : LaurentSeries (ZMod 2)} (hx : x ∈ thetaTowerField modTwoS n) :
    artTower_ext (combG_res σ n) x = (σ ⟨x, combG_le_Linf n hx⟩ : LaurentSeries (ZMod 2)) := by
  rw [artTower_ext_apply _ hx]
  rfl

/-- The exponent `k_n < 2ⁿ` with `σ|_{L_n} = combG_tau n k_n`. -/
noncomputable def combG_resK (n : ℕ) : ℕ := Classical.choose (combG_eq_tau n (combG_res σ n))

/-- `σ|_{L_n} = combG_tau n k_n`. -/
theorem combG_resK_spec (n : ℕ) : combG_res σ n = combG_tau n (combG_resK σ n) :=
  (Classical.choose_spec (combG_eq_tau n (combG_res σ n))).2

/-- The exponents are compatible: `k_{n+1} ≡ k_n` modulo `2ⁿ`. -/
theorem combG_resK_compat (n : ℕ) :
    ((combG_resK σ (n + 1) : ℕ) : ZMod (2 ^ n)) = combG_resK σ n := by
  rw [← combG_tau_eq_iff, ← combG_resK_spec]
  refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
  have hx' := thetaTower_mono modTwoS (Nat.le_succ n) x.2
  rw [← artTower_ext_apply _ x.2, ← artTower_ext_apply _ x.2,
    ← combG_tau_restrict (Nat.le_succ n) _ x.2, ← combG_resK_spec, combG_res_ext σ _ hx',
    combG_res_ext σ _ x.2]

end Res

/-- **Surjectivity**: every automorphism of `L_∞` is `combG_Phi a` for some `a ∈ ℤ₂`. -/
theorem combG_PhiHom_surjective : Function.Surjective combG_PhiHom := by
  intro σ
  let f : ℕ → ℤ := fun n ↦ (combG_resK σ n : ℤ)
  have hf : ∀ i, (2 : ℤ) ^ i ∣ f (i + 1) - f i := by
    intro i
    have h := combG_resK_compat σ i
    rw [ZMod.natCast_eq_natCast_iff'] at h
    have h' : ((2 ^ i : ℕ) : ℤ) ∣ (combG_resK σ (i + 1) : ℤ) - (combG_resK σ i : ℤ) :=
      Nat.modEq_iff_dvd.mp h.symm
    simp only [f]
    exact_mod_cast h'
  let a : ℤ_[2] := PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hf)
  have ha : ∀ n, PadicInt.toZModPow n a = (combG_resK σ n : ZMod (2 ^ n)) := by
    intro n
    have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 2 hf n
    rw [show ((f n : ℤ) : ZMod (2 ^ n)) = (combG_resK σ n : ZMod (2 ^ n)) by
      simp only [f, Int.cast_natCast]] at h
    exact h
  refine ⟨Multiplicative.ofAdd a, AlgEquiv.ext fun x ↦ Subtype.ext ?_⟩
  obtain ⟨n, hn⟩ := combG_mem_Linf.mp x.2
  rw [show x = ⟨(x : LaurentSeries (ZMod 2)), combG_le_Linf n hn⟩ from rfl,
    combG_PhiHom_apply _ n hn, ← combG_res_ext σ n hn, combG_resK_spec, combG_lev,
    toAdd_ofAdd, ha, combG_tauZ_natCast]

end Ising3D
