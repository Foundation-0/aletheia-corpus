import Ising.PaperII.Arithmetic.TraceFormula.Kummer

set_option autoImplicit false

/-!
# Stage P2A: the Galois group of the Kummer extension (Theorem `thm:kummer`, first clause)

For a field `k` with a primitive `q`-th root of unity `ζ` and a finite vertex type `Λ`
(the paper: `k = k₀ = ℚ(ζ₇)(t, y)`, `q = 7`), with `L_G = k(z_v)` and `E_G^* = k(z_v^q)`:

* the automorphisms `σ_j`, `j ∈ (ℤ/q)^Λ`, of (eq:kummer-action), their group law, and the fact
  that every `E_G^*`-automorphism of `L_G` is one of them;
* `L_G/E_G^*` is a Galois extension of degree `q^V` with group `≅ (C_q)^V` (a Kummer
  extension);
* every `E_G^*`-automorphism is differential, so the differential Galois group
  `p2PV_dGal` is the whole Galois group, `≅ (C_q)^V`;
* the argument before the theorem: a differential automorphism multiplies each `z_v` by a
  constant, which is a `q`-th root of unity.
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

variable {k : Type*} [Field k] {Λ : Type*} {q : ℕ} [NeZero q] {ζ : k}

/-! ### The automorphisms `σ_j` (eq:kummer-action) -/

/-- (eq:kummer-action) `σ_j(z_v) = ζ^{j_v} z_v`. -/
theorem p2A_sigma_z (hζ : IsPrimitiveRoot ζ q) (j : Λ → ZMod q) (v : Λ) :
    p2A_sigma k hζ j (p2A_z k v) = algebraMap k (p2A_L k Λ) (ζ ^ (j v).val) * p2A_z k v := by
  change p2A_tau k (fun v => (hζ.isUnit (NeZero.ne q)).unit ^ (j v).val) (p2A_z k v) = _
  rw [p2A_tau_z, Units.val_pow_eq_pow_val, IsUnit.unit_spec]

/-- (eq:kummer-action) `σ_j` restricts to the identity on `k`. -/
theorem p2A_sigma_algebraMap (hζ : IsPrimitiveRoot ζ q) (j : Λ → ZMod q) (c : k) :
    p2A_sigma k hζ j (algebraMap k (p2A_L k Λ) c) = algebraMap k (p2A_L k Λ) c := by
  change p2A_tau k (fun v => (hζ.isUnit (NeZero.ne q)).unit ^ (j v).val)
    (algebraMap k (p2A_L k Λ) c) = _
  exact (p2A_tau k _).commutes c

/-- (tex 257) `σ_j` fixes `E_G^*`. -/
theorem p2A_sigma_fix (hζ : IsPrimitiveRoot ζ q) (j : Λ → ZMod q) (x : p2A_L k Λ)
    (hx : x ∈ p2A_Estar k Λ q) : p2A_sigma k hζ j x = x :=
  (p2A_sigma k hζ j).commutes ⟨x, hx⟩

/-- The action of `σ_j` on a Laurent monomial: `σ_j(z^r) = (∏_v ζ^{j_v r_v}) z^r`. -/
theorem p2A_sigma_zmon [Fintype Λ] (hζ : IsPrimitiveRoot ζ q) (j : Λ → ZMod q) (r : Λ → ℤ) :
    p2A_sigma k hζ j (p2A_zmon k r) =
      algebraMap k (p2A_L k Λ) (∏ v, (ζ ^ (j v).val) ^ r v) * p2A_zmon k r := by
  rw [p2A_zmon, map_prod, map_prod]
  simp only [map_zpow₀, p2A_sigma_z, mul_zpow]
  rw [Finset.prod_mul_distrib]

omit [NeZero q] in
/-- Two `E_G^*`-automorphisms of `L_G` that agree on every `z_v` are equal. -/
theorem p2A_aut_ext (σ τ : p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ)
    (h : ∀ v, σ (p2A_z k v) = τ (p2A_z k v)) : σ = τ := by
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range (p2A_z k (Λ := Λ))) := by
    rw [p2A_adjoin_z]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact h v
  | algebraMap c =>
    have h1 := σ.commutes (algebraMap k (p2A_Estar k Λ q) c)
    have h2 := τ.commutes (algebraMap k (p2A_Estar k Λ q) c)
    rw [← IsScalarTower.algebraMap_apply] at h1 h2
    rw [h1, h2]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- `ζ^{(a + b) mod q} = ζ^a ζ^b` for residues `a, b` modulo `q`. -/
theorem p2A_pow_val_add (hζ : IsPrimitiveRoot ζ q) (a b : ZMod q) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) q, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
    mul_one]

/-- (tex 260) "Composition corresponds to addition of the exponent vectors":
`σ_{j + j'} = σ_j σ_{j'}`. -/
theorem p2A_sigma_add (hζ : IsPrimitiveRoot ζ q) (j j' : Λ → ZMod q) :
    p2A_sigma k hζ (j + j') = p2A_sigma k hζ j * p2A_sigma k hζ j' := by
  apply p2A_aut_ext
  intro v
  rw [AlgEquiv.mul_apply, p2A_sigma_z, p2A_sigma_z, map_mul, p2A_sigma_algebraMap, p2A_sigma_z,
    Pi.add_apply, p2A_pow_val_add hζ, map_mul]
  ring

/-- `σ_0` is the identity. -/
theorem p2A_sigma_zero (hζ : IsPrimitiveRoot ζ q) :
    p2A_sigma k hζ (0 : Λ → ZMod q) = 1 := by
  apply p2A_aut_ext
  intro v
  rw [p2A_sigma_z, AlgEquiv.one_apply, Pi.zero_apply, ZMod.val_zero, pow_zero, map_one, one_mul]

/-- (tex 257) `σ_j` "has inverse `σ_{-j}`". -/
theorem p2A_sigma_neg (hζ : IsPrimitiveRoot ζ q) (j : Λ → ZMod q) :
    p2A_sigma k hζ (-j) = (p2A_sigma k hζ j)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← p2A_sigma_add, neg_add_cancel, p2A_sigma_zero]

/-- Distinct exponent vectors give distinct automorphisms. -/
theorem p2A_sigma_injective (hζ : IsPrimitiveRoot ζ q) :
    Function.Injective (p2A_sigma k hζ (Λ := Λ)) := by
  intro j j' h
  funext v
  have h1 := congrArg (fun σ : p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ => σ (p2A_z k v)) h
  simp only [p2A_sigma_z] at h1
  have h2 := (algebraMap k (p2A_L k Λ)).injective (mul_right_cancel₀ (p2A_z_ne_zero k v) h1)
  exact ZMod.val_injective q (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2)

/-! ### Degree and Galois group -/

/-- (tex 249) The `q` roots of `X^q - u_v` in `L_G` are the `ζ^j z_v`: an element `x` of `L_G`
has `x^q = u_v = z_v^q` iff `x = ζ^j z_v` for some `j ∈ ℤ/q` ("the other six roots are then
already in `L_G`"). -/
theorem p2A_kummer_roots (hζ : IsPrimitiveRoot ζ q) (v : Λ) (x : p2A_L k Λ) :
    x ^ q = p2A_z k v ^ q ↔
      ∃ j : ZMod q, x = algebraMap k (p2A_L k Λ) (ζ ^ j.val) * p2A_z k v := by
  have hz := p2A_z_ne_zero k v
  constructor
  · intro h
    have hζL : IsPrimitiveRoot (algebraMap k (p2A_L k Λ) ζ) q :=
      hζ.map_of_injective (algebraMap k (p2A_L k Λ)).injective
    have h1 : (x / p2A_z k v) ^ q = 1 := by
      rw [div_pow, h, div_self (pow_ne_zero q hz)]
    obtain ⟨i, hi, hi2⟩ := hζL.eq_pow_of_pow_eq_one h1
    refine ⟨(i : ZMod q), ?_⟩
    rw [ZMod.val_cast_of_lt hi, map_pow, hi2, div_mul_cancel₀ _ hz]
  · rintro ⟨j, rfl⟩
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j.val q, pow_mul, hζ.pow_eq_one, one_pow,
      map_one, one_mul]

/-- Each `z_v` is integral over `E_G^*`: it is a root of `X^q - u_v`. -/
theorem p2A_z_isIntegral (k : Type*) [Field k] {Λ : Type*} (q : ℕ) [NeZero q] (v : Λ) :
    IsIntegral (p2A_Estar k Λ q) (p2A_z k v) := by
  refine ⟨Polynomial.X ^ q - Polynomial.C (⟨p2A_z k v ^ q, p2A_u_mem_Estar k q v⟩ :
    p2A_Estar k Λ q), Polynomial.monic_X_pow_sub_C _ (NeZero.ne q), ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow]

/-- The `z_v` generate `L_G` over `E_G^*`. -/
theorem p2A_adjoin_z_Estar (k : Type*) [Field k] (Λ : Type*) (q : ℕ) :
    IntermediateField.adjoin (p2A_Estar k Λ q) (Set.range (p2A_z k (Λ := Λ))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin k (Set.range (p2A_z k (Λ := Λ))) := by
    rw [p2A_adjoin_z]
    trivial
  have hle : IntermediateField.adjoin k (Set.range (p2A_z k (Λ := Λ))) ≤
      (IntermediateField.adjoin (p2A_Estar k Λ q)
        (Set.range (p2A_z k (Λ := Λ)))).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨v, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩
  exact hle hx

/-- `L_G` is finite over `E_G^*`. -/
theorem p2A_finiteDimensional (k : Type*) [Field k] (Λ : Type*) [Finite Λ] (q : ℕ) [NeZero q] :
    FiniteDimensional (p2A_Estar k Λ q) (p2A_L k Λ) := by
  have h : FiniteDimensional (p2A_Estar k Λ q)
      (IntermediateField.adjoin (p2A_Estar k Λ q) (Set.range (p2A_z k (Λ := Λ)))) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨v, rfl⟩
      exact p2A_z_isIntegral k q v)
  rw [p2A_adjoin_z_Estar] at h
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := p2A_Estar k Λ q)
    (E := p2A_L k Λ)).toLinearEquiv

/-- (tex 258) "Every `E_G^*`-automorphism must send each `z_v` to a root of `X^q - u_v`, and
hence has the form (eq:kummer-action)". -/
theorem p2A_sigma_surjective (hζ : IsPrimitiveRoot ζ q) :
    Function.Surjective (p2A_sigma k hζ (Λ := Λ)) := by
  intro τ
  have h : ∀ v, ∃ j : ZMod q,
      τ (p2A_z k v) = algebraMap k (p2A_L k Λ) (ζ ^ j.val) * p2A_z k v := by
    intro v
    rw [← p2A_kummer_roots hζ, ← map_pow]
    exact τ.commutes ⟨_, p2A_u_mem_Estar k q v⟩
  choose j hj using h
  refine ⟨j, ?_⟩
  apply p2A_aut_ext
  intro v
  rw [p2A_sigma_z, hj]

/-- The number of `E_G^*`-automorphisms of `L_G` is `q^V`. -/
theorem p2A_gal_natCard [Finite Λ] (hζ : IsPrimitiveRoot ζ q) :
    Nat.card (p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ) = q ^ Nat.card Λ := by
  rw [← Nat.card_congr (Equiv.ofBijective (p2A_sigma k hζ (Λ := Λ))
    ⟨p2A_sigma_injective hζ, p2A_sigma_surjective hζ⟩), Nat.card_fun, Nat.card_zmod]

/-- The degree of `E_G^*(z_v : v ∈ s)` over `E_G^*` is at most `q^{|s|}`. -/
theorem p2A_finrank_adjoin_le (k : Type*) [Field k] {Λ : Type*} [DecidableEq Λ] (q : ℕ)
    [NeZero q] (s : Finset Λ) :
    Module.finrank (p2A_Estar k Λ q)
      (IntermediateField.adjoin (p2A_Estar k Λ q) (p2A_z k '' (s : Set Λ))) ≤ q ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem ha, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (p2A_z_isIntegral k q a)]
    have hroot : Polynomial.aeval (p2A_z k a) (Polynomial.X ^ q - Polynomial.C
        (⟨p2A_z k a ^ q, p2A_u_mem_Estar k q a⟩ : p2A_Estar k Λ q)) = 0 := by
      simp
    have h1 := Polynomial.natDegree_le_natDegree
      (minpoly.min (p2A_Estar k Λ q) (p2A_z k a)
        (Polynomial.monic_X_pow_sub_C _ (NeZero.ne q)) hroot)
    rwa [Polynomial.natDegree_X_pow_sub_C] at h1

/-- (Theorem `thm:kummer`), degree: `[L_G : E_G^*] = q^V` (the paper: `7^V`). -/
theorem p2A_finrank [Fintype Λ] (hζ : IsPrimitiveRoot ζ q) :
    Module.finrank (p2A_Estar k Λ q) (p2A_L k Λ) = q ^ Fintype.card Λ := by
  classical
  have := p2A_finiteDimensional k Λ q
  apply le_antisymm
  · have h := p2A_finrank_adjoin_le k q (Finset.univ : Finset Λ)
    rw [Finset.coe_univ, Set.image_univ, p2A_adjoin_z_Estar, IntermediateField.finrank_top',
      Finset.card_univ] at h
    exact h
  · have h := AlgEquiv.card_le (F := p2A_Estar k Λ q) (K := p2A_L k Λ)
    rw [← Nat.card_eq_fintype_card, p2A_gal_natCard hζ, Nat.card_eq_fintype_card] at h
    exact h

/-- (Theorem `thm:kummer`): `L_G/E_G^*` is a Galois extension. -/
theorem p2A_isGalois [Finite Λ] (hζ : IsPrimitiveRoot ζ q) :
    IsGalois (p2A_Estar k Λ q) (p2A_L k Λ) := by
  cases nonempty_fintype Λ
  have := p2A_finiteDimensional k Λ q
  apply IsGalois.of_card_aut_eq_finrank
  rw [p2A_gal_natCard hζ, p2A_finrank hζ, Nat.card_eq_fintype_card]

/-- The homomorphism `j ↦ σ_j` from `(C_q)^V`, written as the multiplicative form of the
additive group `(ℤ/q)^Λ`, to the automorphism group of `L_G/E_G^*`. -/
def p2A_sigmaHom (hζ : IsPrimitiveRoot ζ q) :
    Multiplicative (Λ → ZMod q) →* (p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ) where
  toFun := fun j => p2A_sigma k hζ (Multiplicative.toAdd j)
  map_one' := p2A_sigma_zero hζ
  map_mul' := fun _ _ => p2A_sigma_add hζ _ _

/-- (Theorem `thm:kummer`): the isomorphism `(C_q)^V ≅ Gal(L_G/E_G^*)`, `j ↦ σ_j`, with
`(C_q)^V` written as the multiplicative form of the additive group `(ℤ/q)^Λ`. -/
def p2A_galEquiv (hζ : IsPrimitiveRoot ζ q) :
    Multiplicative (Λ → ZMod q) ≃* (p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ) :=
  MulEquiv.ofBijective (p2A_sigmaHom hζ)
    ⟨fun _ _ h => Multiplicative.toAdd.injective (p2A_sigma_injective hζ h),
      fun σ => by
        obtain ⟨j, hj⟩ := p2A_sigma_surjective hζ σ
        exact ⟨Multiplicative.ofAdd j, hj⟩⟩

/-- The isomorphism `(C_q)^V ≅ Gal(L_G/E_G^*)` is `j ↦ σ_j`, the action (eq:kummer-action). -/
theorem p2A_galEquiv_apply (hζ : IsPrimitiveRoot ζ q)
    (j : Multiplicative (Λ → ZMod q)) :
    p2A_galEquiv hζ j = p2A_sigma k hζ (Multiplicative.toAdd j) := rfl

/-- (Theorem `thm:kummer`): the Galois group has `q^V` elements. -/
theorem p2A_gal_card [Fintype Λ] (hζ : IsPrimitiveRoot ζ q) :
    Nat.card (p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ) = q ^ Fintype.card Λ := by
  rw [p2A_gal_natCard hζ, Nat.card_eq_fintype_card]

/-- (eq:kummer-fields) `L_G/E_G^*` is a Kummer extension: it is Galois, its group is abelian of
exponent dividing `q`, and the base field contains the `q`-th roots of unity (`ζ ∈ k ⊆ E_G^*`).
-/
theorem p2A_kummer_extension [Finite Λ] (hζ : IsPrimitiveRoot ζ q) :
    IsGalois (p2A_Estar k Λ q) (p2A_L k Λ) ∧
      (∀ σ τ : p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ, σ * τ = τ * σ) ∧
      (∀ σ : p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ, σ ^ q = 1) ∧
      IsPrimitiveRoot (algebraMap k (p2A_Estar k Λ q) ζ) q := by
  refine ⟨p2A_isGalois hζ, ?_, ?_, hζ.map_of_injective (algebraMap k (p2A_Estar k Λ q)).injective⟩
  · intro σ τ
    obtain ⟨j, rfl⟩ := p2A_sigma_surjective hζ σ
    obtain ⟨j', rfl⟩ := p2A_sigma_surjective hζ τ
    rw [← p2A_sigma_add, ← p2A_sigma_add, add_comm]
  · intro σ
    obtain ⟨j, rfl⟩ := p2A_sigma_surjective hζ σ
    have h1 : p2A_sigma k hζ j ^ q = p2A_sigmaHom hζ (Multiplicative.ofAdd j ^ q) := by
      rw [map_pow]
      rfl
    have h2 : Multiplicative.ofAdd j ^ q = (1 : Multiplicative (Λ → ZMod q)) := by
      rw [← ofAdd_nsmul, ← ofAdd_zero]
      congr 1
      funext v
      simp
    rw [h1, h2, map_one]

/-! ### The differential Galois group -/

/-- (tex 263–269) Every `σ_j` commutes with every `δ_w`. -/
theorem p2A_sigma_delta (hζ : IsPrimitiveRoot ζ q) (j : Λ → ZMod q) (w : Λ)
    (x : p2A_L k Λ) :
    p2A_sigma k hζ j (p2A_delta k w x) = p2A_delta k w (p2A_sigma k hζ j x) := by
  classical
  simp only [p2A_delta_apply]
  have hx : x ∈ IntermediateField.adjoin k (Set.range (p2A_z k (Λ := Λ))) := by
    rw [p2A_adjoin_z]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [p2A_sigma_z, Derivation.leibniz, p2A_deltaK_z, Derivation.map_algebraMap, smul_zero,
      add_zero, smul_eq_mul]
    by_cases h : w = v
    · simp only [h, ↓reduceIte]
      rw [p2A_sigma_z]
    · simp only [h, ↓reduceIte, map_zero, mul_zero]
  | algebraMap c =>
    rw [p2A_sigma_algebraMap, Derivation.map_algebraMap, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | inv x _ hx =>
    rw [Derivation.leibniz_inv, map_inv₀, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul,
      map_mul, map_neg, map_pow, map_inv₀, hx]
  | mul x y _ _ hx hy =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hx, hy]

/-- (tex 269) "Every automorphism is differential": the differential Galois group of
`L_G/E_G^*` is the whole Galois group. -/
theorem p2A_dGal_eq_top (hζ : IsPrimitiveRoot ζ q) :
    p2PV_dGal (p2A_Estar k Λ q) (fun v : Λ => p2A_delta k v) = ⊤ := by
  rw [eq_top_iff]
  intro τ _
  obtain ⟨j, rfl⟩ := p2A_sigma_surjective hζ τ
  rw [p2PV_mem_dGal]
  intro w x
  exact p2A_sigma_delta hζ j w x

/-- (Theorem `thm:kummer`), first clause: the differential Galois group of the Picard–Vessiot
extension `L_G/E_G^*` is `≅ (C_q)^V`; the isomorphism is `j ↦ σ_j`. -/
def p2A_dGalEquiv (hζ : IsPrimitiveRoot ζ q) :
    Multiplicative (Λ → ZMod q) ≃*
      p2PV_dGal (p2A_Estar k Λ q) (fun v : Λ => p2A_delta k v) :=
  (p2A_galEquiv hζ).trans
    ((Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr (p2A_dGal_eq_top hζ).symm))

/-- The isomorphism of the differential Galois group with `(C_q)^V` is `j ↦ σ_j`. -/
theorem p2A_dGalEquiv_apply (hζ : IsPrimitiveRoot ζ q)
    (j : Multiplicative (Λ → ZMod q)) :
    ((p2A_dGalEquiv hζ j : p2PV_dGal (p2A_Estar k Λ q) (fun v : Λ => p2A_delta k v)) :
      p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ) = p2A_sigma k hζ (Multiplicative.toAdd j) :=
  rfl

/-- (tex 270) "On the fundamental matrix the action is `Y ↦ Y diag(ζ^{j_v})`." -/
theorem p2A_sigma_Y [Fintype Λ] [DecidableEq Λ] (hζ : IsPrimitiveRoot ζ q)
    (j : Λ → ZMod q) :
    (p2A_Y k Λ).map (fun x => p2A_sigma k hζ j x) =
      p2A_Y k Λ * Matrix.diagonal fun v => algebraMap k (p2A_L k Λ) (ζ ^ (j v).val) := by
  rw [p2A_Y, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  rw [p2A_sigma_z, mul_comm]

omit [NeZero q] in
/-- (tex 146–152) If `τ` is a differential automorphism of `L_G/E_G^*`, every `δ_w` annihilates
the ratio `τ(z_v)/z_v` (quotient rule). -/
theorem p2A_dGal_ratio (τ : p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ)
    (hτ : τ ∈ p2PV_dGal (p2A_Estar k Λ q) (fun v : Λ => p2A_delta k v)) (v w : Λ) :
    p2A_delta k w (τ (p2A_z k v) / p2A_z k v) = 0 := by
  classical
  have h1 : p2A_deltaK k w (τ (p2A_z k v)) = τ (p2A_deltaK k w (p2A_z k v)) :=
    ((p2PV_mem_dGal _ _ τ).mp hτ w (p2A_z k v)).symm
  rw [p2A_delta_apply, Derivation.leibniz_div, h1, p2A_deltaK_z]
  by_cases h : w = v
  · simp only [h, ↓reduceIte, smul_eq_mul]
    rw [mul_comm (p2A_z k v), sub_self, mul_zero]
  · simp only [h, ↓reduceIte, map_zero, smul_zero, sub_self]

omit [NeZero q] in
/-- (tex 152–154) A differential automorphism of `L_G/E_G^*` multiplies each `z_v` by a
constant, and this constant is a `q`-th root of unity (characteristic zero; the argument
before Theorem `thm:kummer`). -/
theorem p2A_dGal_root_of_unity [CharZero k]
    (τ : p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ)
    (hτ : τ ∈ p2PV_dGal (p2A_Estar k Λ q) (fun v : Λ => p2A_delta k v)) (v : Λ) :
    ∃ c : k, c ^ q = 1 ∧ τ (p2A_z k v) = algebraMap k (p2A_L k Λ) c * p2A_z k v := by
  obtain ⟨c, hc⟩ := p2A_const_mem k (τ (p2A_z k v) / p2A_z k v)
    (fun w => p2A_dGal_ratio τ hτ v w)
  have hz := p2A_z_ne_zero k v
  have h1 : τ (p2A_z k v) = algebraMap k (p2A_L k Λ) c * p2A_z k v := by
    rw [hc, div_mul_cancel₀ _ hz]
  refine ⟨c, ?_, h1⟩
  have h2 : τ (p2A_z k v) ^ q = p2A_z k v ^ q := by
    rw [← map_pow]
    exact τ.commutes ⟨_, p2A_u_mem_Estar k q v⟩
  rw [h1, mul_pow, ← map_pow] at h2
  have h3 : algebraMap k (p2A_L k Λ) (c ^ q) * p2A_z k v ^ q = 1 * p2A_z k v ^ q := by
    rw [h2, one_mul]
  have h4 := mul_right_cancel₀ (pow_ne_zero q hz) h3
  rw [← map_one (algebraMap k (p2A_L k Λ))] at h4
  exact (algebraMap k (p2A_L k Λ)).injective h4

end

end Ising3D
